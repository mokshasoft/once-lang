-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.Step (was `EmitStepSim`, T4b) — plan 0.159 R4 (g) (D582): ★ THE STEP,
-- ASSEMBLED. Every VCode step is related (`VCode.Emit.Assemble`, D576–D581); here
-- one step of any related state: a stopped pair stays (both halted), a
-- running one steps by its code's form through its case. What each case
-- assumes is one type over the running state (`Hyp`), so the obligations
-- are a single field (`∀ L → Hyp L`), discharged later from the layout and
-- the checker (R3b) and from the run's invariants.
-- Build time: the observation fact `qt2` is stated over abstract states;
-- the earlier `qt`, a where-fact at the concrete `vld ⨾ vop` state, alone
-- took 73 s and the module 130 s fresh (D744). `Steps.ImageFacts` lives in
-- `VCode.Emit.StepImageFacts` for the cap (44 s + 36 s).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _<_; z≤n; s≤s; _<ᵇ_; _⊔_; _∸_)
import Data.Bool
import Once.LinCore.VCode.Compile.Emit
import Once.LinCore.VCode.Compile.Alloc
import Once.LinCore.VCode.Compile.Check
import Once.LinCore.VCode.Emit.Placed
import Once.LinCore.VCode.Check.Soundness
import Once.LinCore.Machine.LabelCount
import Once.LinCore.VCode.Emit.Vop
import Once.LinCore.VCode.Emit.Jump
import Once.LinCore.VCode.Emit.Joint
open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
import Data.Empty
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Relation.Nullary.Negation.Core using (¬_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Locations using (AtDynamic)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open import Once.Adequacy.FlatEvents using (module FlatEventTrace)
open import Once.CCC.Label using (EntryId; e-fn; e-thunk)
open import Data.List.Relation.Unary.All using ([]; _∷_)
open import Once.Memory.HeapAddress using (offsetHL)
import Data.Nat
import Data.Nat.Properties

module Once.LinCore.VCode.Emit.Step (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open Once.LinCore.VCode.Emit.Placed fmt using (Suffix; here; there; BlockIn; bhere; bthere; Pos)

open import Once.LinCore.VCode.Syntax fmt using (module VFun; VFun; VIns; VCode; VBlock; module VBlock; module Step; module Machine; _⨾_; jmp; brt; ret; leave;
                                          vmov; vld; vaddr; valloc; vfree; vfreec; vlit; vtag; vcode; vnz; vst; vop; vcall; vcallc)
open import Once.LinCore.VCode.Layers fmt ans bw using (vctrl; vctrls; ctrlC; Obs; locOf)
open import Once.LinCore.VCode.Emit.Lit fmt using (module Rel)
open import Once.LinCore.VCode.Emit.StepSimulation fmt ans bw using (StepSim; one; Seg; module Seg)
open import Once.LinCore.Core.Syntax fmt using (Sig; module Sig)
open import Once.SigOp.Info using (module SigOpInfo)
import Once.LinCore.VCode.Emit.RegisterResidue
open import Once.LinCore.VCode.Emit.Assemble fmt using (gets-total; module Assemble; module AssembleSt; module AssembleOp)
open import Once.LinCore.VCode.Emit.AssembleCtrl fmt using (module AssembleJmp; module AssembleBrt; module AssembleRet; module AssembleCall)
open import Once.LinCore.VCode.Emit.SuspendedCallers fmt using (module Calls)
open import Once.LinCore.VCode.Emit.Stop fmt using (module Stopped)
open import Once.LinCore.VCode.Emit.RegisterSigop fmt using (module RegAns)
open import Once.LinCore.VCode.Emit.AssembleTag fmt using (module AssembleTagJ)
import Once.LinCore.VCode.Check.UsedOnce
import Once.LinCore.VCode.Emit.Names

module Steps {FS : FrameSemantics} (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (VP : List (VFun ℕ))
             (k : ℕ) (ro : RegOps) (free : EntryId → Bool) (image : AbstractTrace)
             -- (D656) the instantiation: what the emission inlines and where it reads, the arch computes and reads
             (I : Once.LinCore.VCode.Emit.RegisterResidue.Inst fmt {FS} ro) where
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
  open AssembleTagJ {FS} ldConst fr VP k ro image using (step-tagJ; module CT)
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
                                       × (Once.LinCore.VCode.Compile.Emit.Emit.regSig fmt ldConst k ro s ≡ true → ∀ {ws} → gets e as ≡ just ws → CRX.RegIn P s ws)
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
  open Once.LinCore.VCode.Emit.Placed.Sizes fmt ldConst k ro using (buf-suffix; buf-head; entry-buf; block-buf; buf-pos; code-buf; ins-buf)
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (sizeC; bufI)

  codeB : ∀ {σ fs} (L : Live σ fs) → proj₂ (sizeC (VState.code σ)) Data.Nat.≤ FunP.B (Live.P L)
  codeB L = Data.Nat.Properties.≤-trans (code-buf (FunP.fn (Live.P L)) (proj₂ (Live.place L))) (FunP.fnbuf (Live.P L))

  -- (D600) a branch's arm, from the function's checks: its block found and placed (FunP.tgts, FunP.blk), its arguments
  -- defined (the run's definedness), within the buffer
  -- a jump's target block, from the function's checks
  tgtB : ∀ {σ fs} (L : Live σ fs) l as → Once.LinCore.VCode.Check.Soundness.tgtOK fmt (VFun.blocks (FunP.fn (Live.P L))) l as ≡ true → VBlock ℕ
  tgtB L l as tq = proj₁ (Once.LinCore.VCode.Check.Soundness.tgt-at fmt (VFun.blocks (FunP.fn (Live.P L))) l as tq)

  tgtQ : ∀ {frm bl c e m st fs} (L : Live (vstate frm bl c e m st) fs) l as tq → blockAt bl l ≡ just (tgtB L l as tq)
  tgtQ L l as tq =
    trans (cong (λ bs → blockAt bs l) (proj₁ (Live.place L)))
      (trans (Once.LinCore.VCode.Check.Soundness.blockAt-eq fmt {FS} Data.Nat._≟_ ldConst fr (VFun.blocks (FunP.fn (Live.P L))) l)
        (proj₁ (proj₂ (Once.LinCore.VCode.Check.Soundness.tgt-at fmt (VFun.blocks (FunP.fn (Live.P L))) l as tq))))

  -- (plan 0.159) an arm under any environment whose names `D` are defined (the branch's own; past a tag, D802)
  armEnv : ∀ {frm bl c e m st fs} (L : Live (vstate frm bl c e m st) fs) (e′ : Env) (D : List ℕ) → CJ.Defined (Live.P L) e′ D → ∀ l as
         → (tq : Once.LinCore.VCode.Check.Soundness.tgtOK fmt (VFun.blocks (FunP.fn (Live.P L))) l as ≡ true)
         → Once.LinCore.VCode.Compile.Check.Defd.jumpD fmt (FunP.LI (Live.P L)) (FunP.Pm (Live.P L)) D l as ≡ true
         → length as Data.Nat.≤ FunP.B (Live.P L) → CB.Arm (Live.P L) bl e′ l as
  armEnv {bl = bl} L e′ D dfn l as tq jq lb =
    let P  = Live.P L
        bF = proj₁ (Live.place L)
        t  = Once.LinCore.VCode.Check.Soundness.tgt-at fmt (VFun.blocks (FunP.fn P)) l as tq
        b  = proj₁ t
        bq : blockAt bl l ≡ just b
        bq = tgtQ L l as tq
        G  = gets-total e′ as (λ n mn → dfn n
               (Once.LinCore.VCode.Emit.Jump.subN-mem fmt {FS} n as D
                 (Once.LinCore.VCode.Check.Soundness.∧-l fmt {Once.LinCore.VCode.Compile.Check.subN fmt as D} jq) mn))
    in record { blk = b ; wds = proj₁ G ; bq = bq ; g = proj₂ G
              ; BA = FunP.blk P l (subst (λ bs → blockAt bs l ≡ just b) bF bq) ; lp = proj₂ (proj₂ t) ; lb = lb }

  armOf : ∀ {t l₀ a₀ l₁ a₁ frm bl e m st fs} (L : Live (vstate frm bl (brt t l₀ a₀ l₁ a₁) e m st) fs) l as
        → (tq : Once.LinCore.VCode.Check.Soundness.tgtOK fmt (VFun.blocks (FunP.fn (Live.P L))) l as ≡ true)
        → Once.LinCore.VCode.Compile.Check.Defd.jumpD fmt (FunP.LI (Live.P L)) (FunP.Pm (Live.P L)) (CJ.Run.D {Live.P L} (Live.run L)) l as ≡ true
        → length as Data.Nat.≤ FunP.B (Live.P L) → CB.Arm (Live.P L) bl e l as
  armOf {e = e} L l as tq jq lb = armEnv L e (CJ.Run.D {Live.P L} (Live.run L)) (CJ.Run.dfn {Live.P L} (Live.run L)) l as tq jq lb

  private
    fetch-++ : ∀ (xs ys : AbstractTrace) j → FlatMachine.fetch {FS} (xs ++ ys) (length xs + j) ≡ FlatMachine.fetch {FS} ys j
    fetch-++ []       ys j = refl
    fetch-++ (x ∷ xs) ys j = fetch-++ xs ys j

  -- (D602) the branch's own stub: the scan for its label lands where the label stands (the label once in the image: FunP.labU)
  brtLab : ∀ {σ fs} (L : Live σ fs) → ∀ p
         → FlatMachine.fetch {FS} image p ≡ just (instr-ctrl (c-label (CE.lab (Live.P L) (CJ.Run.lab {Live.P L} (Live.run L)))))
         → FlatMachine.find-label {FS} image (CE.lab (Live.P L) (CJ.Run.lab {Live.P L} (Live.run L))) ≡ just p
  brtLab L p fq =
    Once.LinCore.Machine.LabelCount.cnt-find {FS} (CE.lab (Live.P L) (CJ.Run.lab {Live.P L} (Live.run L))) image 0 p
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
  regSig = Once.LinCore.VCode.Compile.Emit.Emit.regSig fmt ldConst k ro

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
        → HypI (Live.P L) (vop s as rs) c e m fs → CFu.seqI (Live.P L) (vop s as rs) c ≡ true → Out (vstate frm bl (vop s as rs ⨾ c) e m st) fs
  vopGo {s} {as} {rs} L (kb bv) (ex , _) sqi =
    let P   = Live.P L
        ok  = Once.LinCore.VCode.Check.Soundness.allI-at fmt (Once.LinCore.VCode.Emit.Vop.VopShape.vopI fmt {FS} ldConst) (FunP.fn P) (proj₂ (Live.place L)) (FunP.vopT P)
        kA  = kind (SigOpInfo.baseA (Sig.info s))
        kB  = kind (SigOpInfo.conB (Sig.info s))
        aok = CVS.argOK-of P (Sig.sA s) kA as
                (Once.LinCore.VCode.Check.Soundness.∧-l fmt {Once.LinCore.VCode.Emit.Vop.VopShape.argOKb fmt {FS} ldConst (Sig.sA s) kA as} ok)
        nok = CVS.ansOK-of P (Sig.sB s) kB as rs
                (Once.LinCore.VCode.Check.Soundness.∧-r fmt {Once.LinCore.VCode.Emit.Vop.VopShape.argOKb fmt {FS} ldConst (Sig.sA s) kA as} ok) (insB L)
        r   = step-vop L bv (insB L) aok nok ex sqi
    in wrap0 L refl (proj₁ (proj₂ r)) (proj₂ (proj₂ (proj₂ r)))
  vopGo {s} {as} {_} {c} {frm} {bl} {e} {m} L (kr rg oe) (_ , rx) sqi =
    let la = Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m+n (length as) 1) (insB L)
        -- (D655) the residue `RegEx`, of the VCode run
        r  = step-vopR I L rg oe (λ {ws} g → regX I L s as ws e m rg g (rx rg g) (CJ.vm-runs (Live.P L) (Live.run L)) refl la) sqi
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
    stepIns (vop s as rs) L h q = vopGo L (vopK (Live.P L) s as rs) h q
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

      -- a two-step segment's quiet inner state, over abstract states (as a where-fact at the concrete
      -- `vld ⨾ vop` state it unfolded the machine: 73 s)
      qt2 : ∀ {σ τ₁ τ₂ : VState} → stepS VP σ ≡ τ₁ → stepS VP τ₁ ≡ τ₂
          → Obs {FS} ldConst fr (locOf {FS} ldConst fr τ₁) ≡ Obs {FS} ldConst fr (locOf {FS} ldConst fr τ₂)
          → ∀ i → i < 1 → Obs {FS} ldConst fr (locOf {FS} ldConst fr (stepsS VP (suc i) σ))
                          ≡ Obs {FS} ldConst fr (locOf {FS} ldConst fr (stepsS VP 2 σ))
      qt2 {σ} s₁ s₂ ob zero _ = trans (cong (λ z → Obs {FS} ldConst fr (locOf {FS} ldConst fr z)) s₁)
                                  (trans ob (cong (λ z → Obs {FS} ldConst fr (locOf {FS} ldConst fr z)) (sym (trans (cong (stepS VP) s₁) s₂))))
      qt2 s₁ s₂ ob (suc i) (s≤s ())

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
               ; qt = qt2 {σ} s₁ s₂ obs }
        where
          σ  = vstate frm bl (vld h p j ⨾ vop s as (r ∷ []) ⨾ c′) e m st
          P₀ = Live.P L
          -- (D653) the program's check: the loaded name dead after the SigOp
          dead = Once.LinCore.VCode.Emit.Joint.FuseCheck.fz-dead fmt {FS} ldConst k ro (FunP.owner P₀) (FunP.B P₀) (FunP.fb P₀) (FunP.col P₀) (FunP.us P₀)
                   (FunP.LI P₀) (FunP.Pm P₀) h p j s as (r ∷ []) c′
                   (Once.LinCore.VCode.Check.Soundness.allS-at fmt (Once.LinCore.VCode.Emit.Joint.FuseCheck.fzDeadI fmt {FS} ldConst k ro (FunP.owner P₀) (FunP.B P₀) (FunP.fb P₀) (FunP.col P₀) (FunP.us P₀) (FunP.LI P₀) (FunP.Pm P₀))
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

      -- the emission's decision taken apart: the SigOp after the load, one answer, its operands placed
      fzRs : ∀ {h p j s as c′ frm bl e m st fs} rs (L : Live (vstate frm bl (vld h p j ⨾ vop s as rs ⨾ c′) e m st) fs)
           → CFu.fz (Live.P L) rs (CE.fuse? (Live.P L) h p s as) (CE.opRegs (Live.P L) (CE.atH (Live.P L) h (CE.gp (Live.P L) p , j)) (CE.spillRegs (Live.P L)) as) ≡ true
           → CFz.FzEx (Live.P L) e m h p j (vop s as rs ⨾ c′)
           → ArmSeg (vstate frm bl (vld h p j ⨾ vop s as rs ⨾ c′) e m st) fs
      fzRs {h} {p} {j} {s} {as} [] L () Z
      fzRs {h} {p} {j} {s} {as} (r ∷ []) L q Z =
        let P = Live.P L
            M = CE.opRegs P (CE.atH P h (CE.gp P p , j)) (CE.spillRegs P) as
            J = isJ-eq P M (Once.LinCore.VCode.Check.Soundness.∧-r fmt {CE.fuse? P h p s as} q)
        in fzSeg L (Once.LinCore.VCode.Check.Soundness.∧-l fmt {CE.fuse? P h p s as} q) (proj₂ J) q Z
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

      -- ★ (D802) the tag and the branch on it, one jump: two VCode steps (K = 1), the name dead in the arm
      -- when not written (`VCode.Check.UsedOnce.dead-brt`)
      module TgAt {d t d′ l₀ a₀ l₁ a₁ frm bl e m st fs} (L : Live (vstate frm bl (vtag d t ⨾ brt d′ l₀ a₀ l₁ a₁) e m st) fs)
                  (dd : (d Data.Nat.≡ᵇ d′) ≡ true) where
        σ  = vstate frm bl (vtag d t ⨾ brt d′ l₀ a₀ l₁ a₁) e m st
        P  = Live.P L
        Rn = Live.run L
        fn = FunP.fn P
        bls = VFun.blocks fn
        module TA = CT.TagAt P d t d′ l₀ a₀ l₁ a₁ frm bl e m st fs Rn dd
        pos = proj₂ (Live.place L)
        tg : Once.LinCore.VCode.Check.Soundness.codeT fmt bls (brt d′ l₀ a₀ l₁ a₁) ≡ true
        tg = Once.LinCore.VCode.Check.Soundness.codeT-pos fmt fn pos (FunP.tgts P)
        tqBy : ∀ t′ → Once.LinCore.VCode.Check.Soundness.tgtOK fmt bls (CE.pickL P t′ l₀ l₁) (CE.pickL P t′ a₀ a₁) ≡ true
        tqBy zero    = Once.LinCore.VCode.Check.Soundness.∧-l fmt {Once.LinCore.VCode.Check.Soundness.tgtOK fmt bls l₀ a₀} tg
        tqBy (suc _) = Once.LinCore.VCode.Check.Soundness.∧-r fmt {Once.LinCore.VCode.Check.Soundness.tgtOK fmt bls l₀ a₀} tg
        lbBy : ∀ t′ → length (CE.pickL P t′ a₀ a₁) Data.Nat.≤ FunP.B P
        lbBy zero    = Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m⊔n (length a₀) (length a₁)) (codeB L)
        lbBy (suc _) = Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤n⊔m (length a₀) (length a₁)) (codeB L)
        Ar = armEnv L TA.e′ TA.D′ TA.dfn TA.l TA.a (tqBy t) (TA.jdBy t) (lbBy t)
        -- the name's one use the branch: dead in both arms
        JL : (ℕ → List ℕ) → (ℕ → List ℕ) → ℕ → List ℕ → List ℕ
        JL = Once.LinCore.VCode.Compile.Alloc.Walk.jlive fmt
        module UO = Once.LinCore.VCode.Check.UsedOnce.Gen fmt {FS} ldConst k ro
        posD : Pos fn (vtag d t ⨾ brt d l₀ a₀ l₁ a₁)
        posD = subst (λ z → Pos fn (vtag d t ⨾ brt z l₀ a₀ l₁ a₁)) (sym TA.dq) pos
        dfD : Once.LinCore.VCode.Compile.Alloc.memN fmt d (d ∷ []) ≡ true
        dfD = cong (λ b → b Data.Bool.∨ false) (Once.LinCore.VCode.Emit.Names.refl-ᵇ fmt d)
        tr : ∀ l′ a′ → Once.LinCore.VCode.Compile.Alloc.memN fmt d (JL (Once.LinCore.VCode.Compile.Alloc.lookupL fmt (Once.LinCore.VCode.Compile.Alloc.livesF fmt fn)) (Once.LinCore.VCode.Compile.Alloc.paramsOf fmt bls) l′ a′) ≡ false
           → Once.LinCore.VCode.Compile.Alloc.memN fmt d (JL (FunP.LI P) (FunP.Pm P) l′ a′) ≡ false
        tr l′ a′ q = subst₂ (λ LI′ Pm′ → Once.LinCore.VCode.Compile.Alloc.memN fmt d (JL LI′ Pm′ l′ a′) ≡ false) (sym (FunP.liE P)) (sym (FunP.pmE P)) q
        deadBy : ∀ t′ → (Once.LinCore.VCode.Compile.Alloc.memN fmt d (JL (Once.LinCore.VCode.Compile.Alloc.lookupL fmt (Once.LinCore.VCode.Compile.Alloc.livesF fmt fn)) (Once.LinCore.VCode.Compile.Alloc.paramsOf fmt bls) l₀ a₀) ≡ false)
                      × (Once.LinCore.VCode.Compile.Alloc.memN fmt d (JL (Once.LinCore.VCode.Compile.Alloc.lookupL fmt (Once.LinCore.VCode.Compile.Alloc.livesF fmt fn)) (Once.LinCore.VCode.Compile.Alloc.paramsOf fmt bls) l₁ a₁) ≡ false)
               → Once.LinCore.VCode.Compile.Alloc.memN fmt d (JL (FunP.LI P) (FunP.Pm P) (CE.pickL P t′ l₀ l₁) (CE.pickL P t′ a₀ a₁)) ≡ false
        deadBy zero    q = tr l₀ a₀ (proj₁ q)
        deadBy (suc _) q = tr l₁ a₁ (proj₂ q)
        dead : CE.once P d ≡ true → Once.LinCore.VCode.Compile.Alloc.memN fmt d (JL (FunP.LI P) (FunP.Pm P) TA.l TA.a) ≡ false
        dead od = deadBy t (UO.H.dead-brt d fn posD (subst (λ u → UO.countN d u ≡ 1) (FunP.usE P) (Once.LinCore.VCode.Emit.Names.≡ᵇ⇒≡′ fmt od)) dfD)
        S = step-tagJ L dd dead Ar (posB L)
        le-h : ∀ b → 0 + ((if b then 0 else 1) + 0) ≤ 1
        le-h true  = z≤n
        le-h false = s≤s z≤n
        le1 : vctrls {FS} ldConst fr VP 2 σ ≤ 1
        le1 = subst (_≤ 1) (sym (cong₂ _+_ (ite0 (LocState.halted (Mem.loc m))) (cong (λ z → vctrl {FS} ldConst fr z + 0) TA.s₁)))
                (le-h (LocState.halted (Mem.loc TA.m′)))
        seg : ArmSeg σ fs
        seg = record { K = 1 ; M = proj₁ S ; fs′ = proj₁ (proj₂ S) ; ch = proj₁ (proj₂ (proj₂ S)) ; rel = proj₁ (proj₂ (proj₂ (proj₂ S)))
                     ; ctl = Data.Nat.Properties.≤-trans le1 (proj₂ (proj₂ (proj₂ (proj₂ S))))
                     ; qt = qt2 {σ} TA.s₁ (TA.s₂ Ar) refl }

      -- the emission's decision taken apart: a branch after the tag, on its name
      tagSeg : ∀ {d t c frm bl e m st fs} (L : Live (vstate frm bl (vtag d t ⨾ c) e m st) fs)
             → CFu.seqI (Live.P L) (vtag d t) c ≡ false → ArmSeg (vstate frm bl (vtag d t ⨾ c) e m st) fs
      tagSeg {c = brt d′ l₀ a₀ l₁ a₁} L q = TgAt.seg L (not-f q)
      tagSeg {c = i ⨾ c′} L ()
      tagSeg {c = jmp l as} L ()
      tagSeg {c = ret xs} L ()
      tagSeg {c = leave} L ()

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
      unseq (vtag d t) L H q = tagSeg L q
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
        tq = Once.LinCore.VCode.Check.Soundness.codeT-pos fmt (FunP.fn P) (proj₂ (Live.place L)) (FunP.tgts P)
        t  = Once.LinCore.VCode.Check.Soundness.tgt-at fmt (VFun.blocks (FunP.fn P)) l as tq
        b  = proj₁ t
        bq : blockAt bl l ≡ just b
        bq = tgtQ L l as tq
    stepLive {vstate frm bl (brt t l₀ a₀ l₁ a₁) e m st} {fs} L H =
      one {FS} ldConst fr (wrap1 L refl (step-brt L (brtLab L) A₀ A₁ (posB L)))
      where
        P   = Live.P L
        tg  = Once.LinCore.VCode.Check.Soundness.codeT-pos fmt (FunP.fn P) (proj₂ (Live.place L)) (FunP.tgts P)
        dd  = Once.LinCore.VCode.Check.Soundness.∧-r fmt {Once.LinCore.VCode.Compile.Alloc.memN fmt t (CJ.Run.D {P} (Live.run L))} (CJ.Run.defd {P} (Live.run L))
        tq₀ = Once.LinCore.VCode.Check.Soundness.∧-l fmt {Once.LinCore.VCode.Check.Soundness.tgtOK fmt (VFun.blocks (FunP.fn P)) l₀ a₀} tg
        tq₁ = Once.LinCore.VCode.Check.Soundness.∧-r fmt {Once.LinCore.VCode.Check.Soundness.tgtOK fmt (VFun.blocks (FunP.fn P)) l₀ a₀} tg
        A₀ = armOf L l₀ a₀ tq₀
               (Once.LinCore.VCode.Check.Soundness.∧-l fmt {Once.LinCore.VCode.Compile.Check.Defd.jumpD fmt (FunP.LI P) (FunP.Pm P) (CJ.Run.D {P} (Live.run L)) l₀ a₀} dd)
               (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m⊔n (length a₀) (length a₁)) (codeB L))
        A₁ = armOf L l₁ a₁ tq₁
               (Once.LinCore.VCode.Check.Soundness.∧-r fmt {Once.LinCore.VCode.Compile.Check.Defd.jumpD fmt (FunP.LI P) (FunP.Pm P) (CJ.Run.D {P} (Live.run L)) l₀ a₀} dd)
               (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤n⊔m (length a₀) (length a₁)) (codeB L))
    stepLive {vstate frm bl (ret xs) e m []} L _ =
      Data.Empty.⊥-elim (Once.LinCore.VCode.Check.Soundness.ret-at fmt nothing (FunP.fn (Live.P L)) (proj₂ (Live.place L)) (Live.rok L))
    stepLive {vstate frm bl (ret xs) e m (sp ∷ st)} L _ =
      one {FS} ldConst fr (wrap1 L refl (step-ret L (sym (Once.LinCore.VCode.Check.Soundness.ret-at fmt (just (length (Susp.sres sp))) (FunP.fn (Live.P L)) (proj₂ (Live.place L)) (Live.rok L)))))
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

  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (bufOf; colOf; usesF; module InFun)
  open Once.LinCore.VCode.Compile.Emit.Emit.Prog fmt ldConst k ro free using (frOf)
  open Once.LinCore.VCode.Compile.Check fmt using (allocV)

  -- (public: EmitStepSimI uses them)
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
  FzD f = Once.LinCore.VCode.Emit.Joint.FuseCheck.fzDeadI fmt {FS} ldConst k ro (VFun.name f) (bufOf f) (frOf f) (colOf f) (usesF f)
            (Once.LinCore.VCode.Compile.Alloc.lookupL fmt (Once.LinCore.VCode.Compile.Alloc.livesF fmt f)) (Once.LinCore.VCode.Compile.Alloc.paramsOf fmt (VFun.blocks f))
