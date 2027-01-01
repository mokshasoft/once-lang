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
-- The emission's fusions (several VCode steps against one stretch) are `VCode.Emit.Fusions`', the program's
-- layout facts (`Steps.ImageFacts`) `VCode.Emit.StepImageFacts`': split for the module cap.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

import Once.Spec.Name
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
open import Data.Bool using (Bool; true; false; if_then_else_; _∧_; _∨_)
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
open import Once.IR.Semantics.Event using (SigOpEvent)
open import Once.LinCore.Core.FlatTypes using (Base; Lit; int; float)
open import Data.Integer using (+_; -[1+_])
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
import Once.LinCore.VCode.Emit.Op
import Data.Nat.Properties

module Once.LinCore.VCode.Emit.Step (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open Once.LinCore.VCode.Emit.Placed fmt using (Suffix; here; there; BlockIn; bhere; bthere; Pos)

open import Once.LinCore.VCode.Syntax fmt using (module VFun; VFun; VIns; VCode; VBlock; module VBlock; module Step; module Machine; _⨾_; jmp; brt; ret; leave;
                                          vmov; vpush; vpop; vpushz; vkeep; vcallt; vtake; vgive; vbump; vbumpt; vfits; vroom; vld; vaddr; valloc; vfree; vfreec; vlit; vtag; vcode; vnz; vz; vst; vop; vcall; vcallc)
open import Once.LinCore.VCode.Layers fmt ans bw using (vctrl; vctrls; ctrlC; Obs; locOf)
open import Once.LinCore.VCode.Emit.Lit fmt using (module Rel)
open import Once.LinCore.VCode.Emit.StepKind using (still; words; back; into)
open import Once.LinCore.VCode.Emit.StepSimulation fmt ans bw using (StepSim; one; Seg; module Seg; kindC)
open import Once.LinCore.Core.Syntax fmt using (Sig; module Sig)
open import Once.SigOp.Info using (module SigOpInfo)
import Once.LinCore.VCode.Emit.RegisterResidue
open import Once.LinCore.VCode.Emit.Assemble fmt using (gets-total; module Assemble)
open import Once.LinCore.VCode.Emit.AssembleWords fmt using (module AssembleSt; module AssembleOp)
open import Once.LinCore.VCode.Emit.AssemblePush fmt using (module AssemblePush)
open import Once.LinCore.VCode.Emit.AssembleCtrl fmt using (module AssembleJmp; module AssembleBrt; module AssembleRet; module AssembleCall)
open import Once.LinCore.VCode.Emit.SuspendedCallers fmt using (module Calls)
open import Once.LinCore.VCode.Emit.Stop fmt using (module Stopped)
open import Once.LinCore.VCode.Emit.RegisterSigop fmt using (module RegAns)
open import Once.LinCore.VCode.Compile.Alloc fmt using (memN)
import Once.LinCore.VCode.Emit.Segment
import Once.LinCore.VCode.Emit.Absorbed
import Once.LinCore.VCode.Emit.Fusions
import Once.LinCore.VCode.Emit.Names

module Steps {FS : FrameSemantics} (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (VP : List (VFun ℕ))
             (k : ℕ) (ro : RegOps) (H : Once.Spec.Name.CanonicalName → ℕ) (free : EntryId → Bool) (image : AbstractTrace)
             -- (D656) the instantiation: what the emission inlines and where it reads, the arch computes and reads
             (I : Once.LinCore.VCode.Emit.RegisterResidue.Inst fmt {FS} ro) where
  open FlatMachine {FS} using (FlatState; module FlatState)
  open FlatStepsAPI {FS} using (FlatSteps; [])
  open FlatEventTrace {FS} using (chain-ctrls)
  open import Once.LinCore.VCode.Emit.Steady {FS} using (Turn; straight-steady; Mv; steady-mv; moved-mv; not-into; enters; in-one; crosses; Crossed; Back)
  open import Once.LinCore.VCode.Emit.Landing fmt {FS} ldConst fr k ro H using (Landed)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; module Mem; Env; gets; kind)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; stepsS; blockAt; Susp; module Susp)
  open Calls {FS} ldConst fr VP k ro H image using (FunP; module FunP; module Top; chain-inv)
  open Stopped {FS} ldConst using (Stop; module Stop)
  open Rel {FS} ldConst using (module MemRel)
  open Assemble {FS} ldConst fr VP k ro H image
  open AssembleSt {FS} ldConst fr VP k ro H image using (step-vst)
  open AssemblePush {FS} ldConst fr VP k ro H image using (step-vkeep; step-vpush; step-vpushz; step-vpop)
  open AssembleOp {FS} ldConst fr VP k ro H image using (step-vop; step-vopR; step-fused; module CVS; module CFz; module CL; module CRX)
  open AssembleJmp {FS} ldConst fr VP k ro H image using (step-jmp; module CJm)
  open AssembleBrt {FS} ldConst fr VP k ro H image using (step-brt; step-leave; module CBK)
  open AssembleRet {FS} ldConst fr VP k ro H image using (step-ret)
  open AssembleCall {FS} ldConst fr VP k ro H image using (step-vcall; step-vcallc; step-vcallt; Cross; module CC)
  open Once.LinCore.VCode.Emit.Segment.Segments fmt ans bw {FS} ldConst fr VP k ro H image I
    using (HypI; Hyp; ArmSeg; codeB; tgtB; tgtQ; armOf; brtLab; insB; posB; callB)
  open Once.LinCore.VCode.Emit.Fusions.Fused fmt ans bw {FS} ldConst fr VP k ro H image I using (unseq)
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (sizeC; placed)
  private
    module AB (P : FunP) = Once.LinCore.VCode.Emit.Absorbed.Ops.At fmt {FS} ldConst k ro H (FunP.owner P) (FunP.B P) (FunP.fb P) (FunP.col P) (FunP.us P) I

  -- … a call's end, at its callee's code
  Lnd : VState → FlatState → FlatState → Set
  Lnd σ fs fs′ = kindC (VState.code σ) ≡ into → LocState.halted (FlatState.floc fs) ≡ false → Landed VP image (stepS VP σ) fs′

  -- what a step from a related state gives
  Out : VState → FlatState → Set
  Out σ fs = Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps image M fs fs′) λ ch
             → Rel (stepS VP σ) fs′ × vctrl {FS} ldConst fr σ ≤ chain-ctrls ch × Mv (kindC (VState.code σ)) ch × Lnd σ fs fs′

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

  private
    moved : ∀ {b} {X : Set} → b ≡ false → b ≡ true → X
    moved refl ()

  -- a straight step's end; a push's or a pop's; a return's, the leave's; a call's; a jump's, a branch's
  wrapN : ∀ {σ fs fs′ M} (L : Live σ fs) → ctrlC {FS} ldConst fr (VState.code σ) ≡ 0 → (ch : FlatSteps image M fs fs′)
        → Mv (kindC (VState.code σ)) ch → Lnd σ fs fs′ → Rel (stepS VP σ) fs′ → Out σ fs
  wrapN {σ} L z ch s l r = _ , _ , ch , r , vc-le {σ} _ (vm {σ} L) (subst (_≤ _) (sym z) z≤n) , s , l

  wrap0 : ∀ {σ fs fs′ M} (L : Live σ fs) → ctrlC {FS} ldConst fr (VState.code σ) ≡ 0 → kindC (VState.code σ) ≡ still → (ch : FlatSteps image M fs fs′)
        → chain-ctrls ch ≡ 0 × Rel (stepS VP σ) fs′ → Out σ fs
  wrap0 {σ} L z n ch (c , r) = wrapN {σ} L z ch (steady-mv ch (kindC (VState.code σ)) (straight-steady ch c)) (not-into n) r

  wrapP : ∀ {σ fs fs′ M} (L : Live σ fs) → ctrlC {FS} ldConst fr (VState.code σ) ≡ 0 → kindC (VState.code σ) ≡ words
        → (ch : FlatSteps image M fs fs′) → enters ch ≡ 0 → Rel (stepS VP σ) fs′ → Out σ fs
  wrapP {σ} L z n ch t r = wrapN {σ} L z ch (moved-mv {ch = ch} words n t) (no n) r
    where
      no : ∀ {u} {X : Set} → u ≡ words → u ≡ into → X
      no refl ()

  wrapR : ∀ {σ fs} (L : Live σ fs) → ctrlC {FS} ldConst fr (VState.code σ) ≡ 1 → kindC (VState.code σ) ≡ back
        → (Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps image M fs fs′) λ ch → Rel (stepS VP σ) fs′ × Back ch) → Out σ fs
  wrapR {σ} L o n (M , fs′ , ch , r , (le , p) , e) =
    M , fs′ , ch , r , vc-le {σ} _ (vm {σ} L) (subst (_≤ _) (sym o) le) , moved-mv {ch = ch} back n (p , e) , no n
    where
      no : ∀ {u} {X : Set} → u ≡ back → u ≡ into → X
      no refl ()

  wrapC : ∀ {σ fs} (L : Live σ fs) → ctrlC {FS} ldConst fr (VState.code σ) ≤ 1 → kindC (VState.code σ) ≡ into
        → (Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps image M fs fs′) λ ch → Rel (stepS VP σ) fs′ × Crossed ch × Landed VP image (stepS VP σ) fs′) → Out σ fs
  wrapC {σ} L o n (M , fs′ , ch , r , (le , p) , l) =
    M , fs′ , ch , r , vc-le {σ} _ (vm {σ} L) (Data.Nat.Properties.≤-trans o le) , moved-mv {ch = ch} into n p , λ _ _ → l

  wrapT : ∀ {σ fs} (L : Live σ fs) → ctrlC {FS} ldConst fr (VState.code σ) ≡ 1 → kindC (VState.code σ) ≡ still
        → (Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps image M fs fs′) λ ch → Rel (stepS VP σ) fs′ × Turn ch) → Out σ fs
  wrapT {σ} L o n (M , fs′ , ch , r , le , s) = M , fs′ , ch , r , vc-le {σ} _ (vm {σ} L) (subst (_≤ _) (sym o) le) , steady-mv ch (kindC (VState.code σ)) s , not-into n

  -- a push's or a pop's code starts with no entry, so its one step is none
  private
    Head : AbstractTrace → Set
    Head t = Σ AbstractInstr λ x → FlatMachine.fetch {FS} t 0 ≡ just x × crosses x ≡ false

    if-head : ∀ b {t₁ t₂} r → Head (t₁ ++ r) → Head (t₂ ++ r) → Head ((if b then t₁ else t₂) ++ r)
    if-head true  r h₁ h₂ = h₁
    if-head false r h₁ h₂ = h₂

    at-head : ∀ b {g v} (q : AbstractReg → AbstractInstr) r → (∀ g′ → crosses (q g′) ≡ false) → crosses v ≡ false
            → let p = if b then ([] , g) else (v ∷ [] , Input1) in Head ((proj₁ p ++ q (proj₂ p) ∷ []) ++ r)
    at-head true  q r h z = _ , refl , h _
    at-head false q r h z = _ , refl , z

    word-head : ∀ P i c r → kindC (i ⨾ c) ≡ words → Head (CE.insC P i ++ r)
    word-head P (vpush s)    c r _ = if-head (CE.inReg P s) r (_ , refl , refl) (_ , refl , refl)
    word-head P (vkeep s)    c r _ = if-head (CE.inReg P s) r (_ , refl , refl) (_ , refl , refl)
    word-head P (vpop d)     c r _ = if-head (CE.inReg P d) r (_ , refl , refl) (_ , refl , refl)
    word-head P (vpushz p j) c r _ = at-head (CE.inReg P p) (λ g → instr-ctrl (c-push-at g j)) r (λ _ → refl) refl

  wrapW : ∀ {i c frm bl e m st fs fs′} (L : Live (vstate frm bl (i ⨾ c) e m st) fs) → ctrlC {FS} ldConst fr (i ⨾ c) ≡ 0 → kindC (i ⨾ c) ≡ words
        → CFu.seqI (Live.P L) i c ≡ true → (ch : FlatSteps image 1 fs fs′) → Rel (stepS VP (vstate frm bl (i ⨾ c) e m st)) fs′
        → Out (vstate frm bl (i ⨾ c) e m st) fs
  wrapW {i} {c} {fs = fs} L z n sq ch r =
    let P  = Live.P L
        Rn = Live.run L
        (x , f , no) = word-head P i c (proj₁ (CE.codeC P (FunP.ps P) (CJ.Run.nx {P} Rn) (CJ.Run.lab {P} Rn) c)) n
    in wrapP L z n ch (in-one ch (subst (λ p → FlatMachine.fetch {FS} image p ≡ just x) (Data.Nat.Properties.+-identityʳ (FlatState.fpc fs))
                                        (CJ.at-seq P (FlatState.fpc fs) (CJ.Run.nx {P} Rn) (CJ.Run.lab {P} Rn) i c sq (CJ.Run.at {P} Rn) 0 x f)) no) r

  -- ★ (D650) a vop's code: through the buffer, or the register SigOp's
  regSig : Sig → Bool
  regSig = Once.LinCore.VCode.Compile.Emit.Emit.regSig fmt ldConst k ro

  -- the registers the operands' loads may use: those the SigOp's body leaves (`spillFor`, at the literals seen)
  spillOf : (P : FunP) → Sig → List ℕ → _
  spillOf P s as = CE.spillFor P s (CE.litsM P (CE.noMem P) as)

  -- in line by itself
  quietN : FunP → VCode ℕ → Bool
  quietN P = Once.LinCore.VCode.Compile.Emit.Emit.quiet fmt ldConst k ro (FunP.us P) (λ n → FunP.col P n <ᵇ k) nothing

  data VopK (P : FunP) (s : Sig) (as : List ℕ) : List ℕ → Set where
    kb : ∀ {rs} → CE.insC P (vop s as rs) ≡ CE.vopBuf P s as rs → (∀ c → quietN P (vop s as rs ⨾ c) ≡ false) → VopK P s as rs
    kr : ∀ {r c₀ ars} → regSig s ≡ true → CE.opRegs P (CE.noMem P) (spillOf P s as) as ≡ just (c₀ , ars) → VopK P s as (r ∷ [])

  private
    insReg : ∀ P s as rs → regSig s ≡ true → CE.insC P (vop s as rs) ≡ CE.vopReg P s as rs (CE.opRegs P (CE.noMem P) (spillOf P s as) as)
    insReg P s as rs rg = cong (λ b → if b then CE.vopReg P s as rs (CE.opRegs P (CE.noMem P) (spillOf P s as) as) else CE.vopBuf P s as rs) rg

    -- not a register SigOp, or its operands not found: not in line
    not-reg : ∀ P s as rs → regSig s ≡ false → ∀ c → quietN P (vop s as rs ⨾ c) ≡ false
    not-reg P s as []            rg c = refl
    not-reg P s as (r ∷ [])      rg c = subst (λ b → ((b ∧ placed (λ n → FunP.col P n <ᵇ k) s (λ _ → nothing) as) ∨ false) ≡ false) (sym rg) refl
    not-reg P s as (r ∷ r′ ∷ rs) rg c = refl

    not-found : ∀ P s as r → CE.opRegs P (CE.noMem P) (spillOf P s as) as ≡ nothing → ∀ c → quietN P (vop s as (r ∷ []) ⨾ c) ≡ false
    not-found P s as r eq c = go (regSig s) (placed (λ n → FunP.col P n <ᵇ k) s (λ _ → nothing) as) refl
      where
        none : ∀ {A : Set} {oc} → CE.opRegs P (CE.noMem P) (spillOf P s as) as ≡ just oc → A
        none q = absurd (trans (sym eq) q)
          where
            absurd : ∀ {A B : Set} {x : B} → nothing ≡ just x → A
            absurd ()
        go : ∀ g b → placed (λ n → FunP.col P n <ᵇ k) s (λ _ → nothing) as ≡ b → ((g ∧ b) ∨ false) ≡ false
        go false b     q = refl
        go true  false q = refl
        go true  true  q = none (proj₂ (AB.own-ops P s as q))

    vopKR : ∀ P s as rs M → regSig s ≡ true → CE.opRegs P (CE.noMem P) (spillOf P s as) as ≡ M → VopK P s as rs
    vopKR P s as []            M                 rg eq = kb (insReg P s as [] rg) (λ _ → refl)
    vopKR P s as (r ∷ [])      (just (c₀ , ars)) rg eq = kr rg eq
    vopKR P s as (r ∷ [])      nothing           rg eq = kb (trans (insReg P s as (r ∷ []) rg) (cong (CE.vopReg P s as (r ∷ [])) eq)) (not-found P s as r eq)
    vopKR P s as (r ∷ r′ ∷ rs) M                 rg eq = kb (insReg P s as (r ∷ r′ ∷ rs) rg) (λ _ → refl)

  vopK : ∀ P s as rs → VopK P s as rs
  vopK P s as rs = go (regSig s) refl
    where
      go : ∀ b → regSig s ≡ b → VopK P s as rs
      go false rg = kb (CJ.ins-vop P s as rs rg) (not-reg P s as rs rg)
      go true  rg = vopKR P s as rs _ rg refl

  -- (D608) the instruction's shape, checked: covered by this simulation, a vop shaped by its kinds
  insOK : ∀ {i c frm bl e m st fs} (L : Live (vstate frm bl (i ⨾ c) e m st) fs) → Once.LinCore.VCode.Emit.Vop.VopShape.vopP fmt {FS} ldConst i ≡ true
  insOK L = Once.LinCore.VCode.Check.Soundness.allI-at fmt (Once.LinCore.VCode.Emit.Vop.VopShape.vopP fmt {FS} ldConst) (FunP.fn (Live.P L)) (proj₂ (Live.place L)) (FunP.vopT (Live.P L))

  vopGo : ∀ {s as rs c frm bl e m st fs} (L : Live (vstate frm bl (vop s as rs ⨾ c) e m st) fs) → VopK (Live.P L) s as rs
        → HypI (Live.P L) (vop s as rs) c e m fs → CFu.seqI (Live.P L) (vop s as rs) c ≡ true → Out (vstate frm bl (vop s as rs ⨾ c) e m st) fs
  vopGo {s} {as} {rs} {c} L (kb bv nq) (ex , rx) sqi =
    let P   = Live.P L
        ok  = insOK L
        kA  = kind (SigOpInfo.baseA (Sig.info s))
        kB  = kind (SigOpInfo.conB (Sig.info s))
        aok = CVS.argOK-of P (Sig.sA s) kA as
                (Once.LinCore.VCode.Check.Soundness.∧-l fmt {Once.LinCore.VCode.Emit.Vop.VopShape.argOKb fmt {FS} ldConst (Sig.sA s) kA as} ok)
        nok = CVS.ansOK-of P (Sig.sB s) kB as rs
                (Once.LinCore.VCode.Check.Soundness.∧-r fmt {Once.LinCore.VCode.Emit.Vop.VopShape.argOKb fmt {FS} ldConst (Sig.sA s) kA as} ok) (insB L)
        -- (D816) a word SigOp through the buffer: its words decode (the register residue, at the shape)
        r   = step-vop L bv (insB L) aok nok ex (λ q → rx (trans (Once.LinCore.VCode.Emit.Op.Kinds.shape-eq fmt {FS} ldConst k ro s) q)) sqi (nq c)
    in wrap0 L refl refl (proj₁ (proj₂ r)) (proj₂ (proj₂ r))
  vopGo {s} {as} {_} {c} {frm} {bl} {e} {m} L (kr rg oe) (_ , rx) sqi =
    let -- (D816) the residue: the words decode
        sh = Once.LinCore.VCode.Check.Soundness.∧-r fmt {Once.LinCore.VCode.Compile.Emit.Emit.inlOp fmt ldConst k ro (Sig.info s)} rg
        r  = step-vopR I L rg oe (λ {ws} g → rx sh g) sqi
    in wrap0 L refl refl (proj₁ (proj₂ r)) (proj₂ (proj₂ r))

  module _ (lc : LitC) where
    private
      syn : ∀ {i c frm bl e m st fs} (L : Live (vstate frm bl (i ⨾ c) e m st) fs) → CF.SynI (Live.P L) i
          → (∀ d s → ¬ i ≡ vnz d s) → CFu.seqI (Live.P L) i c ≡ true → ctrlC {FS} ldConst fr (i ⨾ c) ≡ 0 → kindC (i ⨾ c) ≡ still → Out (vstate frm bl (i ⨾ c) e m st) fs
      syn {i} {c} L sy nnz sq z n = let r = step-syn lc L sy nnz sq (AB.own-ins (Live.P L) i c sq) in wrap0 L z n (proj₁ (proj₂ r)) (proj₂ (proj₂ r))

    -- a push instruction's function has no frame register (`FunP.pushN`)
    unset : ∀ i {c frm bl e m st fs} (L : Live (vstate frm bl (i ⨾ c) e m st) fs) → Once.LinCore.VCode.Emit.Vop.VopShape.vopI fmt {FS} ldConst i ≡ false
          → FunP.setr (Live.P L) ≡ false
    unset i L vi = FunP.pushN (Live.P L) (go _ refl)
      where
        go : ∀ b → Once.LinCore.VCode.Check.Soundness.allIF fmt (Once.LinCore.VCode.Emit.Vop.VopShape.vopI fmt {FS} ldConst) (FunP.fn (Live.P L)) ≡ b → b ≡ false
        go true  q = moved vi (Once.LinCore.VCode.Check.Soundness.allI-at fmt (Once.LinCore.VCode.Emit.Vop.VopShape.vopI fmt {FS} ldConst) (FunP.fn (Live.P L)) (proj₂ (Live.place L)) q)
        go false q = refl

    -- (D652) an instruction whose code is its own
    stepIns : ∀ i {c frm bl e m st fs} (L : Live (vstate frm bl (i ⨾ c) e m st) fs) → Once.LinCore.VCode.Emit.Vop.VopShape.vopP fmt {FS} ldConst i ≡ true → HypI (Live.P L) i c e m fs
            → CFu.seqI (Live.P L) i c ≡ true → Out (vstate frm bl (i ⨾ c) e m st) fs
    stepIns (vmov d s)    L _ _ q = syn L (CF.s-mov {Live.P L} d s) (λ _ _ ()) q refl refl
    stepIns (vld d p j)   L _ _ q = syn L (CF.s-ld {Live.P L} d p j) (λ _ _ ()) q refl refl
    stepIns (vaddr d p j) L _ _ q = syn L (CF.s-addr {Live.P L} d p j) (λ _ _ ()) q refl refl
    stepIns (valloc d j)  L _ _ q = syn L (CF.s-alloc {Live.P L} d j) (λ _ _ ()) q refl refl
    stepIns (vfree p j)   L _ _ q = syn L (CF.s-free {Live.P L} p j) (λ _ _ ()) q refl refl
    stepIns (vlit d v)    L _ _ q = syn L (CF.s-lit {Live.P L} d v) (λ _ _ ()) q refl refl
    stepIns (vtag d t)    L _ _ q = syn L (CF.s-tag {Live.P L} d t) (λ _ _ ()) q refl refl
    stepIns (vcode d ℓ)   L _ _ q = syn L (CF.s-code {Live.P L} d ℓ) (λ _ _ ()) q refl refl
    stepIns (vnz d s)     L _ _ q = let r = step-vnz lc L in wrap0 L refl refl (proj₁ (proj₂ r)) (proj₂ (proj₂ r))
    stepIns (vz d s)      L _ _ q = syn L (CF.s-z {Live.P L} d s) (λ _ _ ()) q refl refl
    stepIns (vst p j s)   L _ _ q = let r = step-vst lc L in wrap0 L refl refl (proj₁ (proj₂ r)) (proj₂ (proj₂ r))
    stepIns (vop s as rs) L _ h q = vopGo L (vopK (Live.P L) s as rs) h q
    stepIns (vfreec f l j) L _ _ q = let r = step-vfreec L in wrap0 L refl refl (proj₁ (proj₂ r)) (proj₂ (proj₂ r))
    stepIns (vcall fn as rs) L _ ce q = wrapC L (s≤s z≤n) refl (step-vcall L (callB L as rs refl) (FunP.crossC (Live.P L) (proj₂ (Live.place L))) ce)
    stepIns (vcallc x w as rs) L _ (hl , ℓ , ex , w1 , cw , ib , ce) q =
      wrapC L (s≤s z≤n) refl (step-vcallc L ex w1 cw ib (callB L as rs refl) (FunP.crossCc (Live.P L) {ℓ = ℓ} (proj₂ (Live.place L))) ce)
    stepIns (vpush s) L _ _ q = let r = step-vpush L (unset (vpush s) L refl) q in wrapW L refl refl q (proj₁ (proj₂ r)) (proj₂ (proj₂ r))
    stepIns (vpop d) L _ _ q = let r = step-vpop L (unset (vpop d) L refl) q in wrapW L refl refl q (proj₁ (proj₂ r)) (proj₂ (proj₂ r))
    stepIns (vpushz p j) L _ _ q = let r = step-vpushz L (unset (vpushz p j) L refl) q in wrapW L refl refl q (proj₁ (proj₂ r)) (proj₂ (proj₂ r))
    stepIns (vkeep s) L _ _ q = let r = step-vkeep L (unset (vkeep s) L refl) q in wrapW L refl refl q (proj₁ (proj₂ r)) (proj₂ (proj₂ r))
    stepIns (vcallt f as rs) L _ ce q = wrapC L z≤n refl (step-vcallt L (unset (vcallt f as rs) L refl) (callB L as rs refl) ce)
    stepIns (vtake _ _) L ()
    stepIns (vgive _ _) L ()
    stepIns (vbump _ _) L ()
    stepIns (vbumpt d j) L _ _ q = syn L (CF.s-bumpt {Live.P L} d j) (λ _ _ ()) q refl refl
    stepIns (vroom n) L _ _ q = let r = step-vroom L q in wrap0 L refl refl (proj₁ (proj₂ r)) (proj₂ (proj₂ r))
    stepIns vfits L _ _ q = let r = step-vfits L q in wrap0 L refl refl (proj₁ (proj₂ r)) (proj₂ (proj₂ r))

    -- ★ a running state's step, its case's assumptions given (D652: a fused load and SigOp, their segment)
    stepLive : ∀ {σ fs} (L : Live σ fs) → Hyp L → ArmSeg σ fs
    stepLive {vstate frm bl (i ⨾ c) e m st} {fs} L H = go (CFu.seqI (Live.P L) i c) refl
      where
        go : ∀ x → CFu.seqI (Live.P L) i c ≡ x → ArmSeg (vstate frm bl (i ⨾ c) e m st) fs
        go true  q = one {FS} ldConst fr (stepIns i L (insOK L) H q)
        go false q = unseq lc i L H q
    stepLive {vstate frm bl (jmp l as) e m st} {fs} L H =
      one {FS} ldConst fr (wrapT L refl refl (step-jmp L bq (FunP.blk P l (subst (λ bs → blockAt bs l ≡ just b) bF bq)) (proj₂ (proj₂ t)) (codeB L) (posB L)))
      where
        P  = Live.P L
        bF = proj₁ (Live.place L)
        tq = Once.LinCore.VCode.Check.Soundness.codeT-pos fmt (FunP.fn P) (proj₂ (Live.place L)) (FunP.tgts P)
        t  = Once.LinCore.VCode.Check.Soundness.tgt-at fmt (VFun.blocks (FunP.fn P)) l as tq
        b  = proj₁ t
        bq : blockAt bl l ≡ just b
        bq = tgtQ L l as tq
    stepLive {vstate frm bl (brt t l₀ a₀ l₁ a₁) e m st} {fs} L H =
      one {FS} ldConst fr (wrapT L refl refl (step-brt L (brtLab L) A₀ A₁ (posB L)))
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
      one {FS} ldConst fr (wrapR L refl refl (step-ret L (sym (Once.LinCore.VCode.Check.Soundness.ret-at fmt (just (length (Susp.sres sp))) (FunP.fn (Live.P L)) (proj₂ (Live.place L)) (Live.rok L)))))
    stepLive {vstate frm bl leave e m st} L _ = one {FS} ldConst fr (wrapR L refl refl (step-leave L))

  -- ★ a stopped pair stays
  stepStop : ∀ {σ fs} → Stop (VState.vmem σ) fs → Out σ fs
  stepStop {σ} {fs} S =
    0 , fs , [] , subst (λ σ₀ → Rel σ₀ fs) (sym (ite {x = σ} (Stop.v-halted S))) (inj₂ S)
    , subst (λ b → (if b then 0 else ctrlC {FS} ldConst fr (VState.code σ)) ≤ 0) (sym (Stop.v-halted S)) z≤n
    , steady-mv [] (kindC (VState.code σ)) refl
    , λ _ h → t≢f (trans (sym (Stop.f-halted S)) h)
    where
      t≢f : ∀ {X : Set} → true ≡ false → X
      t≢f ()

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
  -- ★★ (D584) a function's layout facts, from VEmit's layout (the clamped colours)
  ----------------------------------------------------------------------

  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (bufOf; usesF; module InFun)
  open Once.LinCore.VCode.Compile.Emit.EmitAt fmt ldConst k ro H using (colOf)
  open Once.LinCore.VCode.Compile.Emit.EmitAt.Prog fmt ldConst k ro H free using (frOf)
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

