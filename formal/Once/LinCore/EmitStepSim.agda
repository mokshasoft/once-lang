-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.EmitStepSim — plan 0.159 R4 (g) (D582): ★ THE STEP,
-- ASSEMBLED. Every VCode step is related (`EmitAssemble`, D576–D581); here
-- one step of any related state: a stopped pair stays (both halted), a
-- running one steps by its code's form through its case. What each case
-- assumes is one type over the running state (`Hyp`), so the obligations
-- are a single field (`∀ L → Hyp L`), discharged later from the layout and
-- the checker (R3b) and from the run's invariants.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _<_; z≤n; s≤s; _<ᵇ_; _⊔_; _∸_)
import Data.Bool
import Once.LinCore.VEmit
import Once.LinCore.VAlloc
import Once.LinCore.VCheck
import Once.LinCore.VPlaced
import Once.LinCore.VCheckSound
import Once.LinCore.EmitImage
import Once.LinCore.LabelCount
import Data.List.Properties
import Once.LinCore.EmitOp
import Once.LinCore.EmitVop
import Once.LinCore.EmitJump
import Once.LinCore.EmitFlat
import Once.LinCore.EmitJoint
open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.List using (List; []; _∷_; _++_; length)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Data.Empty using (⊥)
open import Data.Maybe using (Maybe; just; nothing)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary using (¬_)
import Relation.Nullary
import Once.CCC.Label
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Flat using (Base; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Locations using (AtDynamic)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open import Once.Adequacy.FlatEvents using (module FlatEventTrace)
open import Once.CCC.Label using (e-fn; e-thunk; _≟ᴱ_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Once.Memory.HeapAddress using (offsetHL)
import Data.Nat
import Data.Nat.Properties

module Once.LinCore.EmitStepSim (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open Once.LinCore.VPlaced fmt using (Suffix; here; there; BlockIn; bhere; bthere; Pos)

open import Once.LinCore.VCode fmt using (module VFun; VFun; VIns; VCode; VBlock; module VBlock; module Step; module Machine; _⨾_; jmp; brt; ret; leave;
                                          vmov; vld; vaddr; valloc; vfree; vfreec; vlit; vtag; vcode; vnz; vst; vop; vcall; vcallc)
open import Once.LinCore.LayerSim fmt ans bw using (vctrl; vctrls; ctrlC; Obs; locOf)
open import Once.LinCore.EmitLit fmt using (module Rel)
open import Once.LinCore.EmitStep fmt ans bw using (StepSim; one; Seg; module Seg)
open import Once.LinCore.Core fmt using (Sig; module Sig)
open import Once.SigOp.Info using (module SigOpInfo)
import Once.LinCore.EmitRegEx
open import Once.LinCore.EmitAssemble fmt using (gets-total; module Assemble; module AssembleSt; module AssembleOp; module AssembleJmp;
                                                 module AssembleBrt; module AssembleRet; module AssembleCall; module RunFrames)
open import Once.LinCore.EmitCall fmt using (module Calls)
open import Once.LinCore.EmitStop fmt using (module Stopped)
open import Once.LinCore.EmitRSig fmt using (module RegAns)

module Steps {FS : FrameSemantics} (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (VP : List (VFun ℕ))
             (k : ℕ) (ro : RegOps) (image : AbstractTrace)
             -- (D656) the instantiation: what the emission inlines and where it reads, the arch computes and reads
             (I : Once.LinCore.EmitRegEx.Inst fmt {FS} ro) where
  open FlatMachine {FS} using (FlatState; module FlatState)
  open FlatStepsAPI {FS} using (FlatSteps; [])
  open FlatEventTrace {FS} using (chain-ctrls)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; module Mem; Env; gets; kind)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; stepsS; blockAt; Susp; module Susp)
  open Calls {FS} ldConst fr VP k ro image using (FunP; module FunP; module Top; chain-inv)
  open Stopped {FS} ldConst using (Stop; module Stop)
  open Rel {FS} ldConst using (module MemRel)
  open Assemble {FS} ldConst fr VP k ro image
  open AssembleSt {FS} ldConst fr VP k ro image using (step-vst)
  open AssembleOp {FS} ldConst fr VP k ro image using (step-vop; step-vopR; step-fused; regX; module CVS; module CFz; module CL; module CRX)
  open AssembleJmp {FS} ldConst fr VP k ro image using (step-jmp; module CJm)
  open AssembleBrt {FS} ldConst fr VP k ro image using (step-brt; step-leave; module CB)
  open AssembleRet {FS} ldConst fr VP k ro image using (step-ret)
  open AssembleCall {FS} ldConst fr VP k ro image using (step-vcall; step-vcallc; Cross; module CC)

  -- what a step from a related state gives
  Out : VState → FlatState → Set
  Out σ fs = Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps image M fs fs′) λ ch
             → Rel (stepS VP σ) fs′ × vctrl {FS} ldConst fr σ ≤ chain-ctrls ch

  ----------------------------------------------------------------------
  -- ★ what each case assumes, over the running state
  ----------------------------------------------------------------------

  HypI : FunP → VIns ℕ → VCode ℕ → Env → Mem → FlatState → Set
  HypI P (vop s as rs)      c e m fs = (∀ {ws} → gets e as ≡ just ws → CVS.AnsEx P s ws m)
                                       × (Once.LinCore.VEmit.Emit.regSig fmt ldConst k ro s ≡ true → ∀ {ws} → gets e as ≡ just ws → CRX.RegIn P s ws)
  HypI P (vcall fn as rs)   c e m fs = ∀ {ws} → gets e as ≡ just ws → CC.Callee P (e-fn fn) ws rs
  -- (D652) a load the emission fuses into the register SigOp after it: the pair's residue
  HypI P (vld h p j)        c e m fs = CFu.fusedAt P h p j c ≡ true → CFz.FzEx P e m h p j c
  HypI P (vcallc x w as rs) c e m fs =
    Σ _ λ hl → Σ _ λ ℓ → e x ≡ just (SV-Ptr (AtDynamic hl)) × 1 ≤ w
    × LocState.heapMem (FlatState.floc fs) (offsetHL hl w) ≡ just (SV-Code ℓ)
    × ExecFinal.in-block? {FS} (AllocState.block-size (FlatState.falloc fs)) (AtDynamic (offsetHL hl (w Data.Nat.∸ 1))) ≡ true
    × (∀ {ws} → gets e as ≡ just ws → CC.Callee P (e-thunk ℓ) ws rs)
  {-# CATCHALL #-}
  HypI P i                  c e m fs = ⊤

  -- ★ (D649) a segment: from a state to a related state
  ArmSeg : VState → FlatState → Set
  ArmSeg σ fs = Seg {FS} ldConst fr VP image Rel σ fs

  Hyp : ∀ {σ fs} → Live σ fs → Set
  Hyp {vstate frm bl (i ⨾ c) e m st} {fs} L = HypI (Live.P L) i c e m fs
  Hyp {vstate frm bl (jmp l as) e m st} L = ⊤
  Hyp {vstate frm bl (brt t l₀ a₀ l₁ a₁) e m st} L = ⊤

  Hyp {vstate frm bl (ret xs) e m []} L = ⊤
  Hyp {vstate frm bl (ret xs) e m (sp ∷ st)} L = ⊤
  Hyp {vstate frm bl leave e m st} L = ⊤

  ----------------------------------------------------------------------
  -- ★ the step, by the code's form
  ----------------------------------------------------------------------

  private
    vm : ∀ {σ fs} (L : Live σ fs) → LocState.halted (Mem.loc (VState.vmem σ)) ≡ false
    vm L = CJ.vm-runs (Live.P L) (Live.run L)

    vc-le : ∀ {σ} n → LocState.halted (Mem.loc (VState.vmem σ)) ≡ false → ctrlC {FS} ldConst fr (VState.code σ) ≤ n
          → vctrl {FS} ldConst fr σ ≤ n
    vc-le {σ} n h le = subst (λ b → (if b then 0 else ctrlC {FS} ldConst fr (VState.code σ)) ≤ n) (sym h) le

    ite : ∀ {b} {x y : VState} → b ≡ true → (if b then x else y) ≡ x
    ite refl = refl

  -- a straight step's end; a control step's
  wrap0 : ∀ {σ fs fs′ M} (L : Live σ fs) → ctrlC {FS} ldConst fr (VState.code σ) ≡ 0 → (ch : FlatSteps image M fs fs′)
        → Rel (stepS VP σ) fs′ → Out σ fs
  wrap0 {σ} L z ch r = _ , _ , ch , r , vc-le {σ} _ (vm {σ} L) (subst (_≤ _) (sym z) z≤n)

  wrap1 : ∀ {σ fs} (L : Live σ fs) → ctrlC {FS} ldConst fr (VState.code σ) ≡ 1
        → (Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps image M fs fs′) λ ch → Rel (stepS VP σ) fs′ × 1 ≤ chain-ctrls ch) → Out σ fs
  wrap1 {σ} L o (M , fs′ , ch , r , le) = M , fs′ , ch , r , vc-le {σ} _ (vm {σ} L) (subst (_≤ _) (sym o) le)

  -- (D587) the buffer's needs, from the placed code (its function's buffer within the reserved one)
  open Once.LinCore.VPlaced.Sizes fmt ldConst k ro using (buf-suffix; buf-head; entry-buf; block-buf; buf-pos; code-buf; ins-buf)
  open Once.LinCore.VEmit.Emit fmt ldConst k ro using (sizeC; bufI)

  codeB : ∀ {σ fs} (L : Live σ fs) → proj₂ (sizeC (VState.code σ)) Data.Nat.≤ FunP.B (Live.P L)
  codeB L = Data.Nat.Properties.≤-trans (code-buf (FunP.fn (Live.P L)) (proj₂ (Live.place L))) (FunP.fnbuf (Live.P L))

  -- (D600) a branch's arm, from the function's checks: its block found and placed (FunP.tgts, FunP.blk), its arguments
  -- defined (the run's definedness), within the buffer
  -- a jump's target block, from the function's checks
  tgtB : ∀ {σ fs} (L : Live σ fs) l as → Once.LinCore.VCheckSound.tgtOK fmt (VFun.blocks (FunP.fn (Live.P L))) l as ≡ true → VBlock ℕ
  tgtB L l as tq = proj₁ (Once.LinCore.VCheckSound.tgt-at fmt (VFun.blocks (FunP.fn (Live.P L))) l as tq)

  tgtQ : ∀ {frm bl c e m st fs} (L : Live (vstate frm bl c e m st) fs) l as tq → blockAt bl l ≡ just (tgtB L l as tq)
  tgtQ L l as tq =
    trans (cong (λ bs → blockAt bs l) (proj₁ (Live.place L)))
      (trans (Once.LinCore.VCheckSound.blockAt-eq fmt {FS} Data.Nat._≟_ ldConst fr (VFun.blocks (FunP.fn (Live.P L))) l)
        (proj₁ (proj₂ (Once.LinCore.VCheckSound.tgt-at fmt (VFun.blocks (FunP.fn (Live.P L))) l as tq))))

  armOf : ∀ {t l₀ a₀ l₁ a₁ frm bl e m st fs} (L : Live (vstate frm bl (brt t l₀ a₀ l₁ a₁) e m st) fs) l as
        → (tq : Once.LinCore.VCheckSound.tgtOK fmt (VFun.blocks (FunP.fn (Live.P L))) l as ≡ true)
        → Once.LinCore.VCheck.Defd.jumpD fmt (FunP.LI (Live.P L)) (FunP.Pm (Live.P L)) (CJ.Run.D {Live.P L} (Live.run L)) l as ≡ true
        → length as Data.Nat.≤ FunP.B (Live.P L) → CB.Arm (Live.P L) bl e l as
  armOf {bl = bl} {e = e} L l as tq jq lb =
    let P  = Live.P L
        Rn = Live.run L
        bF = proj₁ (Live.place L)
        t  = Once.LinCore.VCheckSound.tgt-at fmt (VFun.blocks (FunP.fn P)) l as tq
        b  = proj₁ t
        bq : blockAt bl l ≡ just b
        bq = tgtQ L l as tq
        G  = gets-total e as (λ n mn → CJ.Run.dfn {P} Rn n
               (Once.LinCore.EmitJump.subN-mem fmt {FS} n as (CJ.Run.D {P} Rn)
                 (Once.LinCore.VCheckSound.∧-l fmt {Once.LinCore.VCheck.subN fmt as (CJ.Run.D {P} Rn)} jq) mn))
    in record { blk = b ; wds = proj₁ G ; bq = bq ; g = proj₂ G
              ; BA = FunP.blk P l (subst (λ bs → blockAt bs l ≡ just b) bF bq) ; lp = proj₂ (proj₂ t) ; lb = lb }

  private
    fetch-++ : ∀ (xs ys : AbstractTrace) j → FlatMachine.fetch {FS} (xs ++ ys) (length xs + j) ≡ FlatMachine.fetch {FS} ys j
    fetch-++ []       ys j = refl
    fetch-++ (x ∷ xs) ys j = fetch-++ xs ys j

  -- (D602) the branch's own stub: the scan for its label lands where the label stands (the label once in the image: FunP.labU)
  brtLab : ∀ {σ fs} (L : Live σ fs) → ∀ p
         → FlatMachine.fetch {FS} image p ≡ just (instr-ctrl (c-label (CE.lab (Live.P L) (CJ.Run.lab {Live.P L} (Live.run L)))))
         → FlatMachine.find-label {FS} image (CE.lab (Live.P L) (CJ.Run.lab {Live.P L} (Live.run L))) ≡ just p
  brtLab L p fq =
    Once.LinCore.LabelCount.cnt-find {FS} (CE.lab (Live.P L) (CJ.Run.lab {Live.P L} (Live.run L))) image 0 p
      (FunP.labU (Live.P L) (CJ.Run.lab {Live.P L} (Live.run L))) fq

  insB : ∀ {i c frm bl e m st fs} (L : Live (vstate frm bl (i ⨾ c) e m st) fs) → bufI i Data.Nat.≤ FunP.B (Live.P L)
  insB {i} {c} L = Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m⊔n (bufI i) (proj₂ (sizeC c))) (codeB L)

  posB : ∀ {σ fs} (L : Live σ fs) → 0 < FunP.B (Live.P L)
  posB L = Data.Nat.Properties.≤-trans (buf-pos (FunP.fn (Live.P L))) (FunP.fnbuf (Live.P L))

  callB : ∀ {i c frm bl e m st fs} (L : Live (vstate frm bl (i ⨾ c) e m st) fs) → ∀ (as rs : List ℕ) → bufI i ≡ length as ⊔ length rs
        → length as Data.Nat.≤ FunP.B (Live.P L)
  callB L as rs q = Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m⊔n (length as) (length rs)) (subst (Data.Nat._≤ _) q (insB L))

  -- ★ (D650) a vop's code: through the buffer, or the register SigOp's
  regSig : Sig → Bool
  regSig = Once.LinCore.VEmit.Emit.regSig fmt ldConst k ro

  data VopK (P : FunP) (s : Sig) (as : List ℕ) : List ℕ → Set where
    kb : ∀ {rs} → CE.insC P (vop s as rs) ≡ CE.vopBuf P s as rs → VopK P s as rs
    kr : ∀ {r c₀ ars} → regSig s ≡ true → CE.opRegs P (CE.noMem P) (CE.spillRegs P) as ≡ just (c₀ , ars) → VopK P s as (r ∷ [])

  private
    insReg : ∀ P s as rs → regSig s ≡ true → CE.insC P (vop s as rs) ≡ CE.vopReg P s as rs (CE.opRegs P (CE.noMem P) (CE.spillRegs P) as)
    insReg P s as rs rg = cong (λ b → if b then CE.vopReg P s as rs (CE.opRegs P (CE.noMem P) (CE.spillRegs P) as) else CE.vopBuf P s as rs) rg

    vopKR : ∀ P s as rs M → regSig s ≡ true → CE.opRegs P (CE.noMem P) (CE.spillRegs P) as ≡ M → VopK P s as rs
    vopKR P s as []            M                 rg eq = kb (insReg P s as [] rg)
    vopKR P s as (r ∷ [])      (just (c₀ , ars)) rg eq = kr rg eq
    vopKR P s as (r ∷ [])      nothing           rg eq = kb (trans (insReg P s as (r ∷ []) rg) (cong (CE.vopReg P s as (r ∷ [])) eq))
    vopKR P s as (r ∷ r′ ∷ rs) M                 rg eq = kb (insReg P s as (r ∷ r′ ∷ rs) rg)

  vopK : ∀ P s as rs → VopK P s as rs
  vopK P s as rs = go (regSig s) refl
    where
      go : ∀ b → regSig s ≡ b → VopK P s as rs
      go false rg = kb (CJ.ins-vop P s as rs rg)
      go true  rg = vopKR P s as rs _ rg refl

  vopGo : ∀ {s as rs c frm bl e m st fs} (L : Live (vstate frm bl (vop s as rs ⨾ c) e m st) fs) → VopK (Live.P L) s as rs
        → HypI (Live.P L) (vop s as rs) c e m fs → Out (vstate frm bl (vop s as rs ⨾ c) e m st) fs
  vopGo {s} {as} {rs} L (kb bv) (ex , _) =
    let P   = Live.P L
        ok  = Once.LinCore.VCheckSound.allI-at fmt (Once.LinCore.EmitVop.VopShape.vopI fmt {FS} ldConst) (FunP.fn P) (proj₂ (Live.place L)) (FunP.vopT P)
        kA  = kind (SigOpInfo.baseA (Sig.info s))
        kB  = kind (SigOpInfo.conB (Sig.info s))
        aok = CVS.argOK-of P (Sig.sA s) kA as
                (Once.LinCore.VCheckSound.∧-l fmt {Once.LinCore.EmitVop.VopShape.argOKb fmt {FS} ldConst (Sig.sA s) kA as} ok)
        nok = CVS.ansOK-of P (Sig.sB s) kB as rs
                (Once.LinCore.VCheckSound.∧-r fmt {Once.LinCore.EmitVop.VopShape.argOKb fmt {FS} ldConst (Sig.sA s) kA as} ok) (insB L)
        r   = step-vop L bv (insB L) aok nok ex
    in wrap0 L refl (proj₁ (proj₂ r)) (proj₂ (proj₂ (proj₂ r)))
  vopGo {s} {as} {_} {c} {frm} {bl} {e} {m} L (kr rg oe) (_ , rx) =
    let la = Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m+n (length as) 1) (insB L)
        -- (D655) the residue `RegEx`, of the VCode run
        r  = step-vopR L rg oe (λ {ws} g → regX I L s as ws e m rg g (rx rg g) (CJ.vm-runs (Live.P L) (Live.run L)) refl la)
    in wrap0 L refl (proj₁ (proj₂ r)) (proj₂ (proj₂ (proj₂ r)))

  module _ (lc : LitC) where
    private
      syn : ∀ {i c frm bl e m st fs} (L : Live (vstate frm bl (i ⨾ c) e m st) fs) → CF.SynI (Live.P L) i
          → (∀ d s → ¬ i ≡ vnz d s) → CFu.seqI (Live.P L) i c ≡ true → ctrlC {FS} ldConst fr (i ⨾ c) ≡ 0 → Out (vstate frm bl (i ⨾ c) e m st) fs
      syn L sy nnz sq z = let r = step-syn lc L sy nnz sq in wrap0 L z (proj₁ (proj₂ r)) (proj₂ (proj₂ (proj₂ r)))

    -- (D652) an instruction whose code is its own
    stepIns : ∀ i {c frm bl e m st fs} (L : Live (vstate frm bl (i ⨾ c) e m st) fs) → HypI (Live.P L) i c e m fs
            → CFu.seqI (Live.P L) i c ≡ true → Out (vstate frm bl (i ⨾ c) e m st) fs
    stepIns (vmov d s)    L _ q = syn L (CF.s-mov {Live.P L} d s) (λ _ _ ()) q refl
    stepIns (vld d p j)   L _ q = syn L (CF.s-ld {Live.P L} d p j) (λ _ _ ()) q refl
    stepIns (vaddr d p j) L _ q = syn L (CF.s-addr {Live.P L} d p j) (λ _ _ ()) q refl
    stepIns (valloc d j)  L _ q = syn L (CF.s-alloc {Live.P L} d j) (λ _ _ ()) q refl
    stepIns (vfree p j)   L _ q = syn L (CF.s-free {Live.P L} p j) (λ _ _ ()) q refl
    stepIns (vlit d v)    L _ q = syn L (CF.s-lit {Live.P L} d v) (λ _ _ ()) q refl
    stepIns (vtag d t)    L _ q = syn L (CF.s-tag {Live.P L} d t) (λ _ _ ()) q refl
    stepIns (vcode d ℓ)   L _ q = syn L (CF.s-code {Live.P L} d ℓ) (λ _ _ ()) q refl
    stepIns (vnz d s)     L _ q = let r = step-vnz lc L in wrap0 L refl (proj₁ (proj₂ r)) (proj₂ (proj₂ (proj₂ r)))
    stepIns (vst p j s)   L _ q = let r = step-vst lc L in wrap0 L refl (proj₁ (proj₂ r)) (proj₂ (proj₂ (proj₂ r)))
    stepIns (vop s as rs) L h q = vopGo L (vopK (Live.P L) s as rs) h
    stepIns (vfreec f l j) L _ q = let r = step-vfreec L in wrap0 L refl (proj₁ (proj₂ r)) (proj₂ (proj₂ (proj₂ r)))
    stepIns (vcall fn as rs) L ce q = wrap1 L refl (step-vcall L (callB L as rs refl) (FunP.crossC (Live.P L) (proj₂ (Live.place L))) ce)
    stepIns (vcallc x w as rs) L (hl , ℓ , ex , w1 , cw , ib , ce) q =
      wrap1 L refl (step-vcallc L ex w1 cw ib (callB L as rs refl) (FunP.crossCc (Live.P L) (proj₂ (Live.place L))) ce)

    private
      not-f : ∀ {b} → Data.Bool.not b ≡ false → b ≡ true
      not-f {true} _ = refl

      isJ-eq : ∀ P {A : Set} (M : Maybe A) → CFu.isJ P M ≡ true → Σ A λ a → M ≡ just a
      isJ-eq P (just a) _ = a , refl
      isJ-eq P nothing  ()

      ite0 : ∀ b → (if b then 0 else 0) ≡ 0
      ite0 true  = refl
      ite0 false = refl

      -- ★ (D652) the fused pair's segment: two VCode steps (K = 1) over one flat stretch; the loaded state's
      -- observation the SigOp's (the residue keeps it)
      fzSeg : ∀ {h p j s as r c′ c₀ ars frm bl e m st fs} (L : Live (vstate frm bl (vld h p j ⨾ vop s as (r ∷ []) ⨾ c′) e m st) fs)
            → CE.fuse? (Live.P L) h p s as ≡ true
            → CE.opRegs (Live.P L) (CE.atH (Live.P L) h (CE.gp (Live.P L) p , j)) (CE.spillRegs (Live.P L)) as ≡ just (c₀ , ars)
            → CFu.fusedAt (Live.P L) h p j (vop s as (r ∷ []) ⨾ c′) ≡ true
            → CFz.FzEx (Live.P L) e m h p j (vop s as (r ∷ []) ⨾ c′)
            → ArmSeg (vstate frm bl (vld h p j ⨾ vop s as (r ∷ []) ⨾ c′) e m st) fs
      fzSeg {h} {p} {j} {s} {as} {r} {c′} {c₀} {ars} {frm} {bl} {e} {m} {st} {fs} L fq oe fa Z =
        record { K = 1 ; M = M ; fs′ = fs′ ; ch = ch
               ; rel = subst (λ σ′ → Rel σ′ fs′) (sym (trans (cong (stepS VP) s₁) s₂)) R
               ; ctl = subst (_≤ chain-ctrls ch) (sym ctl0) z≤n
               ; qt = qt }
        where
          σ  = vstate frm bl (vld h p j ⨾ vop s as (r ∷ []) ⨾ c′) e m st
          P₀ = Live.P L
          -- (D653) the program's check: the loaded name dead after the SigOp
          dead = Once.LinCore.EmitJoint.FuseCheck.fz-dead fmt {FS} ldConst k ro (FunP.owner P₀) (FunP.B P₀) (FunP.fb P₀) (FunP.col P₀) (FunP.us P₀)
                   (FunP.LI P₀) (FunP.Pm P₀) h p j s as (r ∷ []) c′
                   (Once.LinCore.VCheckSound.allS-at fmt (Once.LinCore.EmitJoint.FuseCheck.fzDeadI fmt {FS} ldConst k ro (FunP.owner P₀) (FunP.B P₀) (FunP.fb P₀) (FunP.col P₀) (FunP.us P₀) (FunP.LI P₀) (FunP.Pm P₀))
                      (FunP.fn P₀) (proj₂ (Live.place L)) (FunP.fzT P₀)) fa
          -- the SigOp's operands in the buffer (its `bufI`, within the code's)
          la = Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m+n (length as) 1)
                 (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m⊔n (length as + 1) (proj₂ (sizeC c′))) (codeB L))
          F  = step-fused I L fq oe dead Z la
          x  = proj₁ F
          w  = proj₁ (proj₂ F)
          ws = proj₁ (proj₂ (proj₂ F))
          F′ = proj₂ (proj₂ (proj₂ F))
          X  = proj₁ F′
          s₁ = proj₁ (proj₂ F′)
          s₂ = proj₁ (proj₂ (proj₂ F′))
          G  = proj₂ (proj₂ (proj₂ F′))
          M  = proj₁ G
          fs′ = proj₁ (proj₂ G)
          ch = proj₁ (proj₂ (proj₂ G))
          R  = proj₂ (proj₂ (proj₂ (proj₂ G)))
          m₁ = CL.vldM (Live.P L) x j m
          ctl0 : vctrls {FS} ldConst fr VP 2 σ ≡ 0
          ctl0 = cong₂ _+_ (ite0 (LocState.halted (Mem.loc m)))
                   (trans (cong (λ z → vctrl {FS} ldConst fr z + 0) s₁) (cong (_+ 0) (ite0 (LocState.halted (Mem.loc m₁)))))
          obs : Obs {FS} ldConst fr (Mem.loc m₁)
                ≡ Obs {FS} ldConst fr (Mem.loc (proj₂ (Step.opRun {FS} {ℕ} Data.Nat._≟_ ldConst s ws 1 m₁)))
          obs = sym (cong₂ _,_ (RegAns.RegEx.r-hlt X) (cong₂ _,_ (cong₂ _,_ (RegAns.RegEx.r-lft X) (RegAns.RegEx.r-flt X)) (RegAns.RegEx.r-log X)))
          qt : ∀ i → i < 1 → Obs {FS} ldConst fr (locOf {FS} ldConst fr (stepsS VP (suc i) σ))
                             ≡ Obs {FS} ldConst fr (locOf {FS} ldConst fr (stepsS VP 2 σ))
          qt zero    _ = trans (cong (λ z → Obs {FS} ldConst fr (locOf {FS} ldConst fr z)) s₁)
                           (trans obs (cong (λ z → Obs {FS} ldConst fr (locOf {FS} ldConst fr z)) (sym (trans (cong (stepS VP) s₁) s₂))))
          qt (suc i) (s≤s ())

      -- the emission's decision taken apart: the SigOp after the load, one answer, its operands placed
      fzRs : ∀ {h p j s as c′ frm bl e m st fs} rs (L : Live (vstate frm bl (vld h p j ⨾ vop s as rs ⨾ c′) e m st) fs)
           → CFu.fz (Live.P L) rs (CE.fuse? (Live.P L) h p s as) (CE.opRegs (Live.P L) (CE.atH (Live.P L) h (CE.gp (Live.P L) p , j)) (CE.spillRegs (Live.P L)) as) ≡ true
           → CFz.FzEx (Live.P L) e m h p j (vop s as rs ⨾ c′)
           → ArmSeg (vstate frm bl (vld h p j ⨾ vop s as rs ⨾ c′) e m st) fs
      fzRs {h} {p} {j} {s} {as} [] L () Z
      fzRs {h} {p} {j} {s} {as} (r ∷ []) L q Z =
        let P = Live.P L
            M = CE.opRegs P (CE.atH P h (CE.gp P p , j)) (CE.spillRegs P) as
            J = isJ-eq P M (Once.LinCore.VCheckSound.∧-r fmt {CE.fuse? P h p s as} q)
        in fzSeg L (Once.LinCore.VCheckSound.∧-l fmt {CE.fuse? P h p s as} q) (proj₂ J) q Z
      fzRs (r ∷ r′ ∷ rs) L () Z

      fusedSeg : ∀ {h p j c frm bl e m st fs} (L : Live (vstate frm bl (vld h p j ⨾ c) e m st) fs)
               → CFu.fusedAt (Live.P L) h p j c ≡ true → CFz.FzEx (Live.P L) e m h p j c
               → ArmSeg (vstate frm bl (vld h p j ⨾ c) e m st) fs
      fusedSeg {c = vop s as rs ⨾ c′} L q Z = fzRs rs L q Z
      fusedSeg {c = vmov d s ⨾ c′} L () Z
      fusedSeg {c = vld d p′ j′ ⨾ c′} L () Z
      fusedSeg {c = vst p′ j′ s ⨾ c′} L () Z
      fusedSeg {c = vaddr d p′ j′ ⨾ c′} L () Z
      fusedSeg {c = valloc d j′ ⨾ c′} L () Z
      fusedSeg {c = vfree p′ j′ ⨾ c′} L () Z
      fusedSeg {c = vfreec f l j′ ⨾ c′} L () Z
      fusedSeg {c = vlit d v ⨾ c′} L () Z
      fusedSeg {c = vtag d t ⨾ c′} L () Z
      fusedSeg {c = vcode d ℓ ⨾ c′} L () Z
      fusedSeg {c = vnz d s ⨾ c′} L () Z
      fusedSeg {c = vcall g as rs ⨾ c′} L () Z
      fusedSeg {c = vcallc x w as rs ⨾ c′} L () Z
      fusedSeg {c = jmp l as} L () Z
      fusedSeg {c = brt t l₀ a₀ l₁ a₁} L () Z
      fusedSeg {c = ret xs} L () Z
      fusedSeg {c = leave} L () Z

      -- (D652) an instruction whose code is not its own: a load fused into the SigOp after it
      unseq : ∀ i {c frm bl e m st fs} (L : Live (vstate frm bl (i ⨾ c) e m st) fs) → HypI (Live.P L) i c e m fs
            → CFu.seqI (Live.P L) i c ≡ false → ArmSeg (vstate frm bl (i ⨾ c) e m st) fs
      unseq (vld h p j) L H q = fusedSeg L (not-f q) (H (not-f q))
      unseq (vmov d s) L H ()
      unseq (vst p j s) L H ()
      unseq (vaddr d p j) L H ()
      unseq (valloc d j) L H ()
      unseq (vfree p j) L H ()
      unseq (vfreec f l j) L H ()
      unseq (vlit d v) L H ()
      unseq (vtag d t) L H ()
      unseq (vcode d ℓ) L H ()
      unseq (vop s as rs) L H ()
      unseq (vnz d s) L H ()
      unseq (vcall g as rs) L H ()
      unseq (vcallc x w as rs) L H ()

    -- ★ a running state's step, its case's assumptions given (D652: a fused load and SigOp, their segment)
    stepLive : ∀ {σ fs} (L : Live σ fs) → Hyp L → ArmSeg σ fs
    stepLive {vstate frm bl (i ⨾ c) e m st} {fs} L H = go (CFu.seqI (Live.P L) i c) refl
      where
        go : ∀ x → CFu.seqI (Live.P L) i c ≡ x → ArmSeg (vstate frm bl (i ⨾ c) e m st) fs
        go true  q = one {FS} ldConst fr (stepIns i L H q)
        go false q = unseq i L H q
    stepLive {vstate frm bl (jmp l as) e m st} {fs} L H =
      one {FS} ldConst fr (wrap1 L refl (step-jmp L bq (FunP.blk P l (subst (λ bs → blockAt bs l ≡ just b) bF bq)) (proj₂ (proj₂ t)) (codeB L) (posB L)))
      where
        P  = Live.P L
        bF = proj₁ (Live.place L)
        tq = Once.LinCore.VCheckSound.codeT-pos fmt (FunP.fn P) (proj₂ (Live.place L)) (FunP.tgts P)
        t  = Once.LinCore.VCheckSound.tgt-at fmt (VFun.blocks (FunP.fn P)) l as tq
        b  = proj₁ t
        bq : blockAt bl l ≡ just b
        bq = tgtQ L l as tq
    stepLive {vstate frm bl (brt t l₀ a₀ l₁ a₁) e m st} {fs} L H =
      one {FS} ldConst fr (wrap1 L refl (step-brt L (brtLab L) A₀ A₁ (posB L)))
      where
        P   = Live.P L
        tg  = Once.LinCore.VCheckSound.codeT-pos fmt (FunP.fn P) (proj₂ (Live.place L)) (FunP.tgts P)
        dd  = Once.LinCore.VCheckSound.∧-r fmt {Once.LinCore.VAlloc.memN fmt t (CJ.Run.D {P} (Live.run L))} (CJ.Run.defd {P} (Live.run L))
        tq₀ = Once.LinCore.VCheckSound.∧-l fmt {Once.LinCore.VCheckSound.tgtOK fmt (VFun.blocks (FunP.fn P)) l₀ a₀} tg
        tq₁ = Once.LinCore.VCheckSound.∧-r fmt {Once.LinCore.VCheckSound.tgtOK fmt (VFun.blocks (FunP.fn P)) l₀ a₀} tg
        A₀ = armOf L l₀ a₀ tq₀
               (Once.LinCore.VCheckSound.∧-l fmt {Once.LinCore.VCheck.Defd.jumpD fmt (FunP.LI P) (FunP.Pm P) (CJ.Run.D {P} (Live.run L)) l₀ a₀} dd)
               (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m⊔n (length a₀) (length a₁)) (codeB L))
        A₁ = armOf L l₁ a₁ tq₁
               (Once.LinCore.VCheckSound.∧-r fmt {Once.LinCore.VCheck.Defd.jumpD fmt (FunP.LI P) (FunP.Pm P) (CJ.Run.D {P} (Live.run L)) l₀ a₀} dd)
               (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤n⊔m (length a₀) (length a₁)) (codeB L))
    stepLive {vstate frm bl (ret xs) e m []} L _ =
      Data.Empty.⊥-elim (Once.LinCore.VCheckSound.ret-at fmt nothing (FunP.fn (Live.P L)) (proj₂ (Live.place L)) (Live.rok L))
    stepLive {vstate frm bl (ret xs) e m (sp ∷ st)} L _ =
      one {FS} ldConst fr (wrap1 L refl (step-ret L (sym (Once.LinCore.VCheckSound.ret-at fmt (just (length (Susp.sres sp))) (FunP.fn (Live.P L)) (proj₂ (Live.place L)) (Live.rok L)))))
    stepLive {vstate frm bl leave e m st} L _ = one {FS} ldConst fr (wrap1 L refl (step-leave L))

  -- ★ a stopped pair stays
  stepStop : ∀ {σ fs} → Stop (VState.vmem σ) fs → Out σ fs
  stepStop {σ} {fs} S =
    0 , fs , [] , subst (λ σ₀ → Rel σ₀ fs) (sym (ite {x = σ} (Stop.v-halted S))) (inj₂ S)
    , subst (λ b → (if b then 0 else ctrlC {FS} ldConst fr (VState.code σ)) ≤ 0) (sym (Stop.v-halted S)) z≤n

  -- ★★ THE STEP: any related state, the obligations given
  stepRel : LitC → (∀ {σ fs} (L : Live σ fs) → Hyp L) → ∀ {σ fs} → Rel σ fs → ArmSeg σ fs
  stepRel lc ob (inj₁ L) = stepLive lc L (ob L)
  stepRel lc ob (inj₂ S) = one {FS} ldConst fr (stepStop S)

  ----------------------------------------------------------------------
  -- ★ related states show the same: halted, how it ended, the events
  ----------------------------------------------------------------------

  private
    tri : ∀ {A B C : Set} {a a′ : A} {b b′ : B} {c c′ : C} → a ≡ a′ → b ≡ b′ → c ≡ c′ → (a , b , c) ≡ (a′ , b′ , c′)
    tri refl refl refl = refl

  obsRel : ∀ {σ fs} → Rel σ fs → Obs {FS} ldConst fr (FlatState.floc fs) ≡ Obs {FS} ldConst fr (locOf {FS} ldConst fr σ)
  obsRel (inj₁ L) = tri (sym (MemRel.hlt-eq R)) (sym (cong₂ _,_ (MemRel.lft-eq R) (MemRel.flt-eq R))) (sym (MemRel.log-eq R))
    where R = CJ.Run.rel {Live.P L} (Live.run L)
  obsRel (inj₂ S) = tri (trans (Stop.f-halted S) (sym (Stop.v-halted S))) (sym (Stop.end-eq S)) (sym (Stop.log-eq S))

  ----------------------------------------------------------------------
  -- ★★ THE STEP SIMULATION: from the start's facts, the first state related, and the obligations
  ----------------------------------------------------------------------

  stepSim : ∀ {v₀ fs₀ fs₁} → LitC → (∀ {σ fs} (L : Live σ fs) → Hyp L)
          → ending (FlatState.floc fs₀) ≡ (false , false) → LocState.ev-log (FlatState.floc fs₀) ≡ []
          → FlatSteps image 1 fs₀ fs₁ → Rel v₀ fs₁
          → StepSim {FS} ldConst fr VP v₀ image fs₀
  stepSim {fs₁ = fs₁} lc ob se sl fst ini = record
    { R = Rel ; start-ending = se ; start-log = sl ; fs₁ = fs₁ ; first = fst ; init = ini
    ; obs = obsRel ; step = stepRel lc ob }

  ----------------------------------------------------------------------
  -- ★★ (D584) a function's layout facts, from VEmit's layout (the clamped colours)
  ----------------------------------------------------------------------

  open Once.LinCore.VEmit.Emit fmt ldConst k ro using (bufOf; frOf; colOf; usesF; module InFun)
  open Once.LinCore.VCheck fmt using (allocV)

  private
    t-true : ∀ {x} → Data.Bool.T x → x ≡ true
    t-true {true} _ = refl

    ltb : ∀ {a b} → (a <ᵇ b) ≡ true → a < b
    ltb {a} {b} e = Data.Nat.Properties.<ᵇ⇒< a b (subst Data.Bool.T (sym e) tt)

    btl : ∀ {a b} → a < b → (a <ᵇ b) ≡ true
    btl {a} {b} lt = t-true (Data.Nat.Properties.<⇒<ᵇ lt)

    -- a clamped colour, when a slot: inside the reserved slots (the clamped `0` a slot only with no registers)
    zero-slot : ∀ k′ m → (0 <ᵇ k′) ≡ false → 0 < m ⊔ (1 ∸ k′)
    zero-slot zero    m e = Data.Nat.Properties.≤-trans (s≤s z≤n) (Data.Nat.Properties.m≤n⊔m m 1)
    zero-slot (suc _) m ()

    clamp-< : ∀ k′ c m → ((if c <ᵇ m then c else 0) <ᵇ k′) ≡ false → (if c <ᵇ m then c else 0) < m ⊔ (1 ∸ k′)
    clamp-< k′ c m = go (c <ᵇ m) refl
      where
        go : ∀ x → (c <ᵇ m) ≡ x → ((if x then c else 0) <ᵇ k′) ≡ false → (if x then c else 0) < m ⊔ (1 ∸ k′)
        go true  e _ = Data.Nat.Properties.≤-trans (ltb e) (Data.Nat.Properties.m≤m⊔n m (1 ∸ k′))
        go false e q = zero-slot k′ m q


  ----------------------------------------------------------------------
  -- ★★ (D597) THE JUMP'S BLOCK from the program: a valid function where the image has it (main, or `findFn`'s),
  -- its block's `BlockAt` — the checker's facts (VCheckSound) and the label's (EmitImage)
  ----------------------------------------------------------------------

  -- (D653) a function's fused-load check, over its own emission parameters
  FzD : VFun ℕ → VIns ℕ → VCode ℕ → Bool
  FzD f = Once.LinCore.EmitJoint.FuseCheck.fzDeadI fmt {FS} ldConst k ro (VFun.name f) (bufOf f) (frOf f) (colOf f) (usesF f)
            (Once.LinCore.VAlloc.lookupL fmt (Once.LinCore.VAlloc.livesF fmt f)) (Once.LinCore.VAlloc.paramsOf fmt (VFun.blocks f))

  module ImageFacts (kg : k Data.Nat.≤ FrameSemantics.fs-gp FS) (lc : LitC) (mainF : VFun ℕ)
                    (img : image ≡ Once.LinCore.VEmit.Emit.progC fmt ldConst k ro mainF VP)
                    (nu : Once.LinCore.EmitImage.NamesU fmt {FS} (mainF ∷ VP))
                    (frq : ∀ f → fr f ≡ Once.LinCore.VEmit.Emit.frOf fmt ldConst k ro f)
                    (pv : All (λ f → Once.LinCore.VCheckSound.Valid.validF fmt ldConst k ro f ≡ true
                                     × Once.LinCore.VCheckSound.callsF fmt VP f ≡ true
                                     × Once.LinCore.VCheckSound.allIF fmt (Once.LinCore.EmitVop.VopShape.vopI fmt {FS} ldConst) f ≡ true
                                     × Once.LinCore.VCheckSound.allSF fmt (FzD f) f ≡ true) VP) where
    open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (findFn)
    open Once.LinCore.VCheckSound.Valid fmt ldConst k ro using (validF; module OfValid)

    -- where the image holds a function: main's body first, the called ones after (main named apart)
    Home : VFun ℕ → Set
    Home f = f ≡ mainF ⊎ ((VFun.name mainF ≡ VFun.name f → ⊥) × findFn VP (VFun.name f) ≡ just f)

    private
      lit-nl : ∀ {b} (v : Lit b) → FlatMachine.label-of? {FS} (ldConst v) ≡ nothing
      lit-nl v = cong (FlatMachine.label-of? {FS}) (proj₂ (proj₂ (proj₂ (lc v))))

      module FL = Once.LinCore.EmitImage.FunLabels fmt {FS} ldConst k ro lit-nl fr

      ps-at : ∀ o B′ fb′ col′ us′ bs l {b} → Once.LinCore.VAlloc.blockAt fmt bs l ≡ just b
            → Once.LinCore.VEmit.Emit.InFun.paramsAt fmt ldConst k ro o B′ fb′ col′ us′ bs l ≡ VBlock.params b
      ps-at o B′ fb′ col′ us′ (b ∷ bs) zero    refl = refl
      ps-at o B′ fb′ col′ us′ (b ∷ bs) (suc l) e    = ps-at o B′ fb′ col′ us′ bs l e

      not-t : ∀ {b} → Data.Bool.not b ≡ true → b ≡ false
      not-t {false} _ = refl

      uniq-of : ∀ o B′ fb′ col′ us′ ps → Once.LinCore.VCheckSound.uniqB fmt ps ≡ true
              → Once.LinCore.EmitJump.JumpStep.Uniq fmt {FS} ldConst k ro B′ o fb′ col′ us′ ps
      uniq-of o B′ fb′ col′ us′ []       _ = tt
      uniq-of o B′ fb′ col′ us′ (p ∷ ps) q =
        not-t (Once.LinCore.VCheckSound.∧-l fmt {Data.Bool.not (Once.LinCore.VAlloc.memN fmt p ps)} q)
        , uniq-of o B′ fb′ col′ us′ ps (Once.LinCore.VCheckSound.∧-r fmt {Data.Bool.not (Once.LinCore.VAlloc.memN fmt p ps)} q)

      -- the label's facts, over an image
      LabAtIn : AbstractTrace → VFun ℕ → ℕ → VBlock ℕ → Set
      LabAtIn image f l b = Σ ℕ λ pcB → Σ ℕ λ labB → FlatMachine.find-label {FS} image (Once.LinCore.VEmit.labOf fmt (VFun.name f) l) ≡ just pcB
                    × FL.LabTail image f (VFun.name f) l b pcB labB

      -- a function's labels: each once in the image
      cntOf : ∀ (f : VFun ℕ) j → Once.LinCore.LabelCount.cnt {FS} (Once.LinCore.VEmit.labOf fmt (VFun.name f) j) image Data.Nat.≤ 1
      cntOf f j = subst (λ im → Once.LinCore.LabelCount.cnt {FS} (Once.LinCore.VEmit.labOf fmt (VFun.name f) j) im Data.Nat.≤ 1) (sym img)
                        (Once.LinCore.EmitImage.ImageCnt.imageCnt fmt {FS} ldConst k ro lit-nl fr mainF VP (VFun.name f) j nu)

      just-inj : ∀ {a b : ℕ} → just a ≡ just b → a ≡ b
      just-inj refl = refl

      labAt : ∀ f → Home f → ∀ l {b} → Once.LinCore.VAlloc.blockAt fmt (VFun.blocks f) l ≡ just b → LabAtIn image f l b
      labAt f (inj₁ refl) l {b} eb = subst (λ im → LabAtIn im f l b) (sym img) r
        where
          r : LabAtIn (Once.LinCore.VEmit.Emit.progC fmt ldConst k ro mainF VP) mainF l b
          r = FL.labelAt-main mainF VP l eb
      labAt f (inj₂ (ne , fe)) l {b} eb = subst (λ im → LabAtIn im f l b) (sym img) r
        where
          r : LabAtIn (Once.LinCore.VEmit.Emit.progC fmt ldConst k ro mainF VP) f l b
          r = FL.labelAt mainF VP (VFun.name f) {f} l {b} ne fe eb

    -- ★ the jump's block, from the program
    blockAtOf : ∀ f → validF f ≡ true → Home f → ∀ l {b} → blockAt (VFun.blocks f) l ≡ just b
              → Once.LinCore.EmitJump.JumpBlock.BlockAt fmt {FS} ldConst k ro (bufOf f) (VFun.name f) (frOf f) (colOf f) (usesF f)
                  (Once.LinCore.VAlloc.lookupL fmt (Once.LinCore.VAlloc.livesF fmt f)) (Once.LinCore.VAlloc.paramsOf fmt (VFun.blocks f))
                  (InFun.paramsAt (VFun.name f) (bufOf f) (frOf f) (colOf f) (usesF f) (VFun.blocks f)) (length (VFun.blocks f)) image l b
    blockAtOf f ok h l {b} e =
      let eb = trans (sym (Once.LinCore.VCheckSound.blockAt-eq fmt {FS} Data.Nat._≟_ ldConst fr (VFun.blocks f) l)) e
          la = labAt f h l eb
          module V = OfValid f ok
      in record
        { ps-eq  = ps-at (VFun.name f) (bufOf f) (frOf f) (colOf f) (usesF f) (VFun.blocks f) l eb
        ; pm-eq  = V.pm-eq eb
        ; sub    = V.subB eb
        ; apartB = V.apartB eb
        ; head   = V.headB eb
        ; uniq   = uniq-of (VFun.name f) (bufOf f) (frOf f) (colOf f) (usesF f) (VBlock.params b) (V.uniqAt eb)
        ; defdB  = V.defdB eb
        ; labB   = proj₁ (proj₂ la)
        ; pcB    = proj₁ la
        ; found  = proj₁ (proj₂ (proj₂ la))
        ; atB    = proj₁ (proj₂ (proj₂ (proj₂ la)))
        ; ltB    = Once.LinCore.EmitImage.blockAt-< fmt {FS} (VFun.blocks f) l eb
        ; onlyB  = λ p fq → just-inj (trans (sym (Once.LinCore.LabelCount.cnt-find {FS} _ image 0 p (cntOf f l) fq)) (proj₁ (proj₂ (proj₂ la))))
        ; fallB  = proj₂ (proj₂ (proj₂ (proj₂ la))) }

    -- ★ the running function's parameters, from its layout (the target's registers no more than its own), its blocks
    -- placed and checked (D598)
    funP : ∀ f → validF f ≡ true → Home f → Once.LinCore.VCheckSound.callsF fmt VP f ≡ true
         → Once.LinCore.VCheckSound.allIF fmt (Once.LinCore.EmitVop.VopShape.vopI fmt {FS} ldConst) f ≡ true
         → Once.LinCore.VCheckSound.allSF fmt (FzD f) f ≡ true → FunP
    funP f ok h cf vf zf = record
      { B = bufOf f ; fb = frOf f ; FR = frOf f ; owner = VFun.name f ; col = colOf f ; us = usesF f ; nb = length (VFun.blocks f)
      ; LI = Once.LinCore.VAlloc.lookupL fmt (Once.LinCore.VAlloc.livesF fmt f) ; Pm = Once.LinCore.VAlloc.paramsOf fmt (VFun.blocks f)
      ; ps = InFun.paramsAt (VFun.name f) (bufOf f) (frOf f) (colOf f) (usesF f) (VFun.blocks f)
      ; gpfit = λ n q → btl (Data.Nat.Properties.<-≤-trans (ltb q) kg)
      ; slfit = λ n q → btl (s≤s (Data.Nat.Properties.+-monoʳ-< (bufOf f) (clamp-< k (proj₁ (allocV k f) n) (proj₂ (allocV k f)) q)))
      ; bufit = λ j lt → btl (Data.Nat.Properties.≤-trans lt (Data.Nat.Properties.m≤m+n (suc (bufOf f)) (proj₂ (allocV k f) ⊔ (1 ∸ k))))
      ; fbfr = refl ; fn = f ; fnbuf = Data.Nat.Properties.≤-refl
      ; blk = blockAtOf f ok h ; tgts = OfValid.targetsOK f ok
      ; labU = cntOf f
      ; crossC = OfValid.cross-call f ok ; crossCc = OfValid.cross-callc f ok
      ; callT = λ p → let r = Once.LinCore.VCheckSound.call-at fmt VP f p cf
                      in proj₁ r , trans (Once.LinCore.VCheckSound.lookupF-eq fmt {FS} Data.Nat._≟_ ldConst fr VP _) (proj₁ (proj₂ r)) , proj₂ (proj₂ r)
      ; vopT = vf ; fzT = zf }

    ----------------------------------------------------------------------
    -- ★★ (D605) THE CALLEE of a direct call, from the program: found by `findFn`, its code where the call's scan lands
    ----------------------------------------------------------------------

    private
      -- what holds of every function holds of the one found
      found-all : ∀ {Q : VFun ℕ → Set} fs q {F} → All Q fs → findFn fs q ≡ just F → Q F
      found-all {Q} (f ∷ fs) q {F} (a ∷ as) e = go (Relation.Nullary.does (VFun.name f ≟ᴱ q)) refl e
        where
          go : ∀ b → Relation.Nullary.does (VFun.name f ≟ᴱ q) ≡ b → (if b then just f else findFn fs q) ≡ just F → Q F
          go true  d refl = a
          go false d e′   = found-all fs q as e′

      found-name : ∀ fs q {F} → findFn fs q ≡ just F → VFun.name F ≡ q
      found-name (f ∷ fs) q {F} e = go (Relation.Nullary.does (VFun.name f ≟ᴱ q)) refl e
        where
          go : ∀ b → Relation.Nullary.does (VFun.name f ≟ᴱ q) ≡ b → (if b then just f else findFn fs q) ≡ just F → VFun.name F ≡ q
          go true  d refl = Once.CCC.Label.≡ᵇᴱ-true (VFun.name f) q d
          go false d e′   = found-name fs q e′

      lit-ne : ∀ {b} (v : Lit b) → FlatMachine.entry-of? {FS} (ldConst v) ≡ nothing
      lit-ne v = cong (FlatMachine.entry-of? {FS}) (proj₂ (proj₂ (proj₂ (lc v))))

    -- a function `findFn` finds: at home
    homeOf : ∀ q {F} → findFn VP q ≡ just F → Home F
    homeOf q {F} e =
      inj₂ ( (λ eq → found-all {λ g → VFun.name mainF ≡ VFun.name g → ⊥} VP q (proj₁ nu) e eq)
           , trans (cong (findFn VP) (found-name VP q e)) e )

    funOf : ∀ q {F} → findFn VP q ≡ just F → FunP
    funOf q {F} e = let v = found-all VP q pv e in funP F (proj₁ v) (homeOf q e) (proj₁ (proj₂ v)) (proj₁ (proj₂ (proj₂ v))) (proj₂ (proj₂ (proj₂ v)))


    private
      -- (D627) block 0's label first in the blocks
      lab0 : ∀ F ps bs m → 0 < length bs
           → FlatMachine.fetch {FS} (InFun.blocksC (VFun.name F) (bufOf F) (frOf F) (colOf F) (usesF F) ps 0 m bs) 0
             ≡ just (instr-ctrl (c-label (Once.LinCore.VEmit.labOf fmt (VFun.name F) 0)))
      lab0 F ps (b ∷ bs) m _ = refl

    -- ★ a direct call's callee: its record, from the program (found, valid, at home; its code where the scan lands)
    calleeOf : ∀ (Pc : FunP) g {as : List ℕ} {ws rs F} → findFn VP (e-fn g) ≡ just F → length as ≡ length (VFun.params F) → length as ≡ length ws
             → Once.LinCore.VCheckSound.retF fmt (just (length rs)) F ≡ true
             → CC.Callee Pc (e-fn g) ws rs
    calleeOf Pc g {as} {ws} {rs} {F} e ar lw rt =
      let v   = found-all VP (e-fn g) pv e
          ok  = proj₁ v
          P   = funOf (e-fn g) e
          EA  = Once.LinCore.EmitImage.Entries.entryAt fmt {FS} ldConst k ro lit-ne fr mainF VP (e-fn g) e
          j   = proj₁ EA
          IF  = InFun.paramsIn (VFun.name F) (bufOf F) (frOf F) (colOf F) (usesF F) 0 (VFun.params F)
          ps  = InFun.paramsAt (VFun.name F) (bufOf F) (frOf F) (colOf F) (usesF F) (VFun.blocks F)
          E   = proj₁ (InFun.codeC (VFun.name F) (bufOf F) (frOf F) (colOf F) (usesF F) ps 0 (length (VFun.blocks F)) (VFun.entry F))
          Bk  = InFun.blocksC (VFun.name F) (bufOf F) (frOf F) (colOf F) (usesF F) ps 0
                  (proj₂ (InFun.codeC (VFun.name F) (bufOf F) (frOf F) (colOf F) (usesF F) ps 0 (length (VFun.blocks F)) (VFun.entry F))) (VFun.blocks F)
          hd  = instr-ctrl (c-entry (VFun.name F) (frOf F)) ∷ mov-to-output ∷ store-at-slot (bufOf F) ∷ []
          atA : Once.LinCore.EmitFlat.At {FS} image j ((hd ++ IF ++ E) ++ Bk)
          atA = subst (λ z → Once.LinCore.EmitFlat.At {FS} image j z)
                      (trans (cong (hd ++_) (sym (Data.List.Properties.++-assoc IF E Bk))) (sym (Data.List.Properties.++-assoc hd (IF ++ E) Bk)))
                      (subst (λ im → Once.LinCore.EmitFlat.At {FS} im j (Once.LinCore.VEmit.Emit.funC fmt ldConst k ro F)) (sym img) (proj₂ (proj₂ EA)))
          atP : Once.LinCore.EmitFlat.At {FS} image j (hd ++ IF ++ E)
          atP = Once.LinCore.EmitFlat.At-++ˡ {FS} image j (hd ++ IF ++ E) Bk atA
          -- (D627) block 0's label after the entry's code
          fallE : 0 < length (VFun.blocks F)
                → FlatMachine.fetch {FS} image (suc j + length (mov-to-output ∷ store-at-slot (bufOf F) ∷ IF ++ E))
                  ≡ just (instr-ctrl (c-label (Once.LinCore.VEmit.labOf fmt (VFun.name F) 0)))
          fallE lt = subst (λ q → FlatMachine.fetch {FS} image q ≡ just (instr-ctrl (c-label (Once.LinCore.VEmit.labOf fmt (VFun.name F) 0))))
                           (trans (Data.Nat.Properties.+-identityʳ _) (Data.Nat.Properties.+-suc j _))
                           (Once.LinCore.EmitFlat.At-++ʳ {FS} image j (hd ++ IF ++ E) Bk atA 0 _ (lab0 F ps (VFun.blocks F) _ lt))
      in record
        { F = F ; P = P ; j = j ; o = VFun.name F ; labE = length (VFun.blocks F)
        ; found = e
        ; entry = subst (λ im → FlatMachine.find-entry {FS} im (e-fn g) ≡ just j) (sym img) (proj₁ (proj₂ EA))
        ; frF = frq F ; fnF = refl ; code = atP ; fallE = fallE
        ; arity = trans (sym ar) lw
        ; pdist = OfValid.pdist F ok ; apE = OfValid.apE F ok ; dfE = OfValid.dfE F ok ; rets = rt }

    -- ★ Hyp's direct call, discharged: the target from the caller's check (FunP.callT), its callee from the program
    hypCall : ∀ {g as rs c frm bl e m st fs} (L : Live (vstate frm bl (vcall g as rs ⨾ c) e m st) fs)
            → HypI (Live.P L) (vcall g as rs) c e m fs
    hypCall {g} {as} {rs} {e = e} L {ws} q =
      let t = FunP.callT (Live.P L) (proj₂ (Live.place L))
      in calleeOf (Live.P L) g {as} (proj₁ (proj₂ t)) (proj₁ (proj₂ (proj₂ t)))
           (Once.LinCore.EmitOp.OpStep.gets-len fmt {FS} ldConst k ro 0 (e-fn g) 0 (λ _ → 0) [] e as q) (proj₂ (proj₂ (proj₂ t)))

    ----------------------------------------------------------------------
    -- ★★ (D607) WHAT IS LEFT TO ASSUME, from the program: a sigop's argument/answer facts, a closure call's
    -- (the heap's closure, its callee); every other case of `Hyp` proved
    ----------------------------------------------------------------------

    HypRI : FunP → VIns ℕ → VCode ℕ → Env → Mem → FlatState → Set
    HypRI P (vcall g as rs) c e m fs = ⊤
    {-# CATCHALL #-}
    HypRI P i               c e m fs = HypI P i c e m fs

    HypR : ∀ {σ fs} → Live σ fs → Set
    HypR {vstate frm bl (i ⨾ c) e m st} {fs} L = HypRI (Live.P L) i c e m fs
    HypR {vstate frm bl (jmp l as) e m st} L          = ⊤
    HypR {vstate frm bl (brt t l₀ a₀ l₁ a₁) e m st} L = ⊤
    HypR {vstate frm bl (ret xs) e m st} L            = ⊤
    HypR {vstate frm bl leave e m st} L               = ⊤

    hypOf : ∀ {σ fs} (L : Live σ fs) → HypR L → Hyp L
    hypOf {vstate frm bl (vcall g as rs ⨾ c) e m st} L _ = hypCall L
    hypOf {vstate frm bl (vmov d s ⨾ c) e m st} L h = h
    hypOf {vstate frm bl (vld d p j ⨾ c) e m st} L h = h
    hypOf {vstate frm bl (vaddr d p j ⨾ c) e m st} L h = h
    hypOf {vstate frm bl (valloc d j ⨾ c) e m st} L h = h
    hypOf {vstate frm bl (vfree p j ⨾ c) e m st} L h = h
    hypOf {vstate frm bl (vlit d v ⨾ c) e m st} L h = h
    hypOf {vstate frm bl (vtag d t ⨾ c) e m st} L h = h
    hypOf {vstate frm bl (vcode d ℓ ⨾ c) e m st} L h = h
    hypOf {vstate frm bl (vnz d s ⨾ c) e m st} L h = h
    hypOf {vstate frm bl (vst p j s ⨾ c) e m st} L h = h
    hypOf {vstate frm bl (vop s as rs ⨾ c) e m st} L h = h
    hypOf {vstate frm bl (vcallc x w as rs ⨾ c) e m st} L h = h
    hypOf {vstate frm bl (vfreec f l j ⨾ c) e m st} L h = h
    hypOf {vstate frm bl (jmp l as) e m st} L h          = tt
    hypOf {vstate frm bl (brt t l₀ a₀ l₁ a₁) e m st} L h = tt
    hypOf {vstate frm bl (ret xs) e m []} L h            = tt
    hypOf {vstate frm bl (ret xs) e m (sp ∷ st)} L h     = tt
    hypOf {vstate frm bl leave e m st} L h               = tt

    -- ★★ the step simulation over the program, only the residue assumed
    stepSimP : ∀ {v₀ fs₀ fs₁} → (∀ {σ fs} (L : Live σ fs) → HypR L)
             → ending (FlatState.floc fs₀) ≡ (false , false) → LocState.ev-log (FlatState.floc fs₀) ≡ []
             → FlatSteps image 1 fs₀ fs₁ → Rel v₀ fs₁
             → StepSim {FS} ldConst fr VP v₀ image fs₀
    stepSimP ob = stepSim lc (λ L → hypOf L (ob L))

    ----------------------------------------------------------------------
    -- ★★ (D609) REACHABLE STATES: the relation paired with "σ is reached from the start", so the residue's dynamic
    -- facts (a sigop's answer, a closure's heap word and callee) are asked only of states the program reaches —
    -- R2b's typing gives them there (D607's flaw fixed)
    ----------------------------------------------------------------------


    Reach : VState → VState → Set
    Reach v₀ σ = Σ ℕ λ N → stepsS VP N v₀ ≡ σ

    private
      steps-suc : ∀ N v → stepsS VP (suc N) v ≡ stepS VP (stepsS VP N v)
      steps-suc zero    v = refl
      steps-suc (suc N) v = steps-suc N (stepS VP v)

    reach-step : ∀ {v₀ σ} → Reach v₀ σ → Reach v₀ (stepS VP σ)
    reach-step (N , e) = suc N , trans (steps-suc N _) (cong (stepS VP) e)

    reach-steps : ∀ {v₀ σ} n → Reach v₀ σ → Reach v₀ (stepsS VP n σ)
    reach-steps zero    r = r
    reach-steps (suc n) r = reach-steps n (reach-step r)

    RelR : VState → VState → FlatState → Set
    RelR v₀ σ fs = Rel σ fs × Reach v₀ σ

    -- ★★ the step simulation over the program: the residue asked only of reached states
    stepSimR : ∀ {v₀ fs₀ fs₁} → (∀ {σ fs} (L : Live σ fs) → Reach v₀ σ → HypR L)
             → ending (FlatState.floc fs₀) ≡ (false , false) → LocState.ev-log (FlatState.floc fs₀) ≡ []
             → FlatSteps image 1 fs₀ fs₁ → Rel v₀ fs₁
             → StepSim {FS} ldConst fr VP v₀ image fs₀
    stepSimR {v₀} {fs₁ = fs₁} ob se sl fst ini = record
      { R = RelR v₀ ; start-ending = se ; start-log = sl ; fs₁ = fs₁ ; first = fst ; init = ini , (0 , refl)
      ; obs = λ r → obsRel (proj₁ r) ; step = st }
      where
        -- a segment from a reached state: its end reached
        reached : ∀ {σ fs} → Reach v₀ σ → ArmSeg σ fs → Seg {FS} ldConst fr VP image (RelR v₀) σ fs
        reached {σ} r g = record
          { K = Seg.K g ; M = Seg.M g ; fs′ = Seg.fs′ g ; ch = Seg.ch g
          ; rel = Seg.rel g , reach-steps (suc (Seg.K g)) r ; ctl = Seg.ctl g ; qt = Seg.qt g }
        st : ∀ {σ fs} → RelR v₀ σ fs → Seg {FS} ldConst fr VP image (RelR v₀) σ fs
        st (inj₁ L , r) = reached r (stepLive lc L (hypOf L (ob L r)))
        st (inj₂ S , r) = reached r (one {FS} ldConst fr (stepStop S))
