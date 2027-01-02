-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Shape.OwedArmLands — plan 0.159 (P2–P11): ★ WHAT THE LOOPS NOT YET PROVED OWE THE LOWERING'S
-- SIMULATION, as one postulate — for the programs that have such a key (`Shape.NoArm.noArm?`; list-sum has none), and
-- only past the rec keys' (`Shape.NoArm.recArms?`: tree-general's arm keys are rec keys).
--
-- A call of a key whose block is its own loop (`VCode.Sim.Base.WhichCall.ArmKey`: a store map, a tree's walk) lands
-- (`VCode.Sim.Base.Assembly.BB.ArmLands`), at the apex's instance (`VCode.Apex.Instance`): the lowering's program and
-- sizing, never an arbitrary one. Each shape's proof (one invariant per walk) discharges its keys; the module goes with
-- the last, before the branch lands on master.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Bool.Base using (true; false)
open import Data.Unit.Base using (tt)
import Data.Nat
open import Data.List.Base using ([]; _∷_; _++_; upTo)
open import Data.Empty using (⊥-elim)
import Data.List.Relation.Unary.All
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
open import Once.IR.Semantics.Trace using (Interp)
open import Once.LinCore.Core.FlatTypes using (Base; int)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi)
open import Once.CCC.Machine.SMCore using (LocState; Registers; AbstractTrace; RegOps; StoredValue)
open import Once.CCC.Machine.Flat using (module FlatMachine)

module Once.LinCore.VCode.Shape.OwedArmLands (Mach : FrameSemantics) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax (fs-numerics Mach) using (One; Defs; LTm; Sig; sdom; scod; ⌜_⌝; toF; Tm; LF∙; μt; lcata; owns; borrows; _⊗t_; shapeF; lentOn; Bt; Kone; _⊕f_; Kb; _⊗f_; Idf; LF; LTy)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Image.Machine (fs-numerics Mach) bw using (Codeᴵ; _⨾_; call; Key; BSig; _⊳_; kbody1; kbodyω; kfold; kbfold; kobs; kcopy; kfree; ktr1; ktrω; ktro; ktrc; ktrf; bsig)
open import Once.LinCore.Lower (fs-numerics Mach) bw using (nameOf; idx; nameR)
open import Data.Maybe.Base using (Maybe; just; nothing)
import Data.Maybe.Base
import Once.LinCore.VCode.Arm.Recursion.NodeStepPick
import Once.LinCore.VCode.Arm.Recursion.ShapeEqs
open import Relation.Binary.PropositionalEquality.Core using (refl; trans; cong; subst; sym)
open import Once.CCC.Label using (e-fn)
open import Once.LinCore.Core.Values (fs-numerics Mach) bw using (wsz)
open BSig using (top; dom; cod)
open import Once.LinCore.Image.Run (fs-numerics Mach) (fs-ffi Mach) bw using (Ret; StepI)
open import Once.LinCore.Image.Configurations (fs-numerics Mach) bw using (_∣_; _∥_; Slots; Stk; _∷ˢ_; see)
open import Once.LinCore.Image.HoldsImage (fs-numerics Mach) (fs-ffi Mach) bw using (InvI; InvH; module InvI)
open import Once.LinCore.VCode.Sim.TopOperandOwned (fs-numerics Mach) (fs-ffi Mach) bw using (Inj)
open import Once.LinCore.Image.PlainRuns (fs-numerics Mach) (fs-ffi Mach) bw using (Plain)
open import Once.LinCore.VCode.Syntax (fs-numerics Mach) using (VFun; module Machine; module Step)
open import Once.LinCore.VCode.Compile.Lower (fs-numerics Mach) bw using (recOn; recGate; genOf; verdictOf; listOn; walkOn; module Lowering)
open import Once.LinCore.CoreOpt.Recognise.Verdict (fs-numerics Mach) using (store-map)
open import Once.LinCore.VCode.Sim.Base.WhichCall (fs-numerics Mach) (fs-ffi Mach) bw using (ArmKey; store-key; tree-key; copy-key; lfree-key; rec-key; list-key; walk-key; NonRec; nonrec-rec; nonrec-lf)
open import Once.LinCore.VCode.Arm.Recursion.Step (fs-numerics Mach) (fs-ffi Mach) bw using (RecOut; module RecOut; RecOutW; module RecOutW)
open import Once.LinCore.VCode.Arm.Recursion.Words (fs-numerics Mach) (fs-ffi Mach) bw using (rec-words; rec-of; rec-wordsB; rec-ofB)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun (fs-numerics Mach) (fs-ffi Mach) bw using (rec-run; runB-at; rec-runB; nil-mtB; σS; rec-inv; RecInv; module RecInv; rinv; layered; w-bt; Flat)
import Once.LinCore.VCode.Arm.Recursion.Call
import Once.LinCore.VCode.Arm.Recursion.CallB
open import Once.LinCore.Image.Pointwise (fs-numerics Mach) (fs-ffi Mach) bw using (pw-see)
open import Once.LinCore.Image.Worded (fs-numerics Mach) (fs-ffi Mach) bw using (wordAt)
open import Once.LinCore.VCode.Arm.Recursion.Worded (fs-numerics Mach) (fs-ffi Mach) bw using (Worded)
import Once.LinCore.VCode.Arm.Recursion.Form
import Once.LinCore.VCode.Arm.Recursion.Expr
import Once.LinCore.VCode.Arm.Recursion.NilRun
import Once.LinCore.VCode.Arm.Recursion.NodeRun
import Once.LinCore.VCode.Arm.Recursion.NodeStep
import Once.LinCore.VCode.Arm.Recursion.NodeVal
open import Once.LinCore.CoreOpt.Recognise.Tree (fs-numerics Mach) using (kidsOf)
open import Once.LinCore.CoreOpt.Normalise (fs-numerics Mach) using (normal; envOf; sv-inl; sv-inr; sv-unit)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun (fs-numerics Mach) (fs-ffi Mach) bw using (nodeIn)
open import Data.Empty using (⊥)
import Data.List.Base
import Data.List.Properties
import Once.LinCore.CoreOpt.Recognise.Recursion
import Once.LinCore.VCode.Apex.OwedMachine
import Once.LinCore.VCode.Arm.Recursion.FoldFun
import Once.LinCore.VCode.Sim.Owed.Function
import Once.LinCore.VCode.Sim.Words
import Data.Bool.Base
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Base.Relation
import Once.LinCore.VCode.Sim.Base.Recursion
import Once.LinCore.VCode.Sim.Base.ListArm
import Once.LinCore.VCode.Arm.ListMap.Cover
import Once.LinCore.VCode.Arm.ListMap.CoverB
import Once.LinCore.VCode.Arm.ListMap.CoverDec
import Once.LinCore.VCode.Shape.ListMapLands
import Once.LinCore.VCode.Shape.WalkLands
open import Once.LinCore.VCode.Arm.ListMap.CoverDec (fs-numerics Mach) (fs-ffi Mach) bw using (ListView; listView; isMap; other)
import Once.LinCore.VCode.Trace.Residue
open import Once.LinCore.Core.Meaning (fs-numerics Mach) (fs-ffi Mach) using (opF)
open import Once.LinCore.Image.Universe (fs-numerics Mach) bw using (module Univ; module Program; module In; allK; univ; module ProgramW)
open import Once.LinCore.Core.Values (fs-numerics Mach) bw using (MV; mvF; mpair; mone; mmu; minl)
open import Once.LinCore.CoreOpt.NormaliseSound (fs-numerics Mach) (fs-ffi Mach) bw using (Mt)
open import Once.LinCore.Events.Semantics (fs-numerics Mach) (fs-ffi Mach) bw using (er; OpPath; p-ret; halted; Run; gives; cnt; ios)
open import Once.LinCore.Events.Total (fs-numerics Mach) (fs-ffi Mach) bw using (WTr)
open import Once.LinCore.Machine.OpStep (fs-numerics Mach) (fs-ffi Mach) bw using (module Agree; evsOf)
open import Once.LinCore.Machine.Literals Mach bw using (ldConst; wordOf)
import Once.LinCore.Events.BudgetSound
import Once.LinCore.VCode.Sim.Base.Assembly
import Once.LinCore.VCode.Apex.Instance
import Once.LinCore.VCode.Shape.NoArm
import Once.LinCore.VCode.Shape.FreeLands
import Once.LinCore.VCode.Shape.CopyLands
import Once.LinCore.VCode.Shape.ListFreeLands

module Lands {Γ} (ds : Defs Γ) (f : LTm Γ One One) (k : ℕ) (ro : RegOps) (ι : Interp)
             (o-op : ∀ {s : Sig} {x : MV ⌜ sdom s ⌝} {y₀ tp L L′}
                   → OpPath (opF s (toF (sdom s) (er x))) tp (inj₁ y₀)
                   → WTr (Once.LinCore.Events.BudgetSound.W.Wι (fs-numerics Mach) (fs-ffi Mach) bw ι) L tp L′
                   → ∀ fs → LocState.ev-log (FlatMachine.FlatState.floc {Mach} fs) ≡ L
                   → Agree.OpVal {Mach} (Program.U ds f) wordOf s x (mvF (scod s) y₀) (evsOf tp) fs)
             (o-opend : ∀ {s : Sig} {x : MV ⌜ sdom s ⌝} {tp L L′} → s ∈ Univ.ops (Program.U ds f)
                   → OpPath (opF s (toF (sdom s) (er x))) tp (inj₂ halted)
                   → WTr (Once.LinCore.Events.BudgetSound.W.Wι (fs-numerics Mach) (fs-ffi Mach) bw ι) L tp L′
                   → ∀ fs → LocState.ev-log (FlatMachine.FlatState.floc {Mach} fs) ≡ L
                   → Agree.OpHalt {Mach} (Program.U ds f) wordOf s x (evsOf tp) fs)
             (entry-frame : FrameSemantics.Frame Mach) (entry-regs : Registers Mach) (image : AbstractTrace) where
  private
    module VR = Once.LinCore.VCode.Sim.Relation.R (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst (Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image) wordOf using (FrameKeep; T₀; VRelated; module VRelated)
    module BR = Once.LinCore.VCode.Sim.Base.Relation.BR (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst (Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image) wordOf using (BaseR; module L)
    module MM = Machine {Mach} {ℕ} Data.Nat._≟_ ldConst (Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image) using (VState; blockAt; findFn; stepsS; module VState)
    module SM = Step {Mach} {ℕ} Data.Nat._≟_ ldConst using (module Mem)
    module TR = Once.LinCore.VCode.Trace.Residue.VR (fs-numerics Mach) {Mach} ldConst (Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image) using (Tr)
    U = Program.U ds f
    module PW = ProgramW ds f (univ ds f) refl using (ncty)
    NCTY = PW.ncty
    recForm = Lowering.recForm (univ ds f) NCTY
    lookupA = In.lookupA (univ ds f)
    module FMU = Once.LinCore.VCode.Arm.Recursion.Form.FM (fs-numerics Mach) bw (univ ds f) NCTY using (Shape; ShapeG; ShapeT; nodesOf; shape; shapeG; module Shape)
    module FF0 = Once.LinCore.VCode.Arm.Recursion.FoldFun.FF (fs-numerics Mach) (fs-ffi Mach) bw {Mach} (univ ds f) NCTY wordOf ldConst (Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image) using (ZRun; argL; exL; module Gen; module Run)
    module OF = Once.LinCore.VCode.Sim.Owed.Function.F (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst (Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image) wordOf using (find-more; find-moreB; find-rec; find-recB)
    module VW = Once.LinCore.VCode.Sim.Words.VRelW (fs-numerics Mach) (fs-ffi Mach) bw {Mach} (univ ds f) wordOf using (vv-len)
    gate-of : ∀ {Γ′} {ds′ : Defs Γ′} {F E A} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ F A) A} → recOn (kfold {at = pa} ds′ F alg) ≡ true → recGate ds′ F alg ≡ true
    gate-of {ds′ = ds′} {F} {pa = pa} {alg} e = ∧₂ (genOf (verdictOf (kfold {at = pa} ds′ F alg))) e
      where ∧₂ : ∀ a {b} → a Data.Bool.Base.∧ b ≡ true → b ≡ true
            ∧₂ true  q = q
            ∧₂ false ()
    module EXM = Once.LinCore.VCode.Arm.Recursion.Expr.EX (fs-numerics Mach) (fs-ffi Mach) bw {Mach} (univ ds f) NCTY wordOf ldConst (Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image) using (OpC; plainE)
    module NDM = Once.LinCore.VCode.Arm.Recursion.NodeRun.NR (fs-numerics Mach) (fs-ffi Mach) bw {Mach} (univ ds f) NCTY wordOf ldConst (Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image) using (GAtS; KidsIH; module Gen; module Ind)
    module NS = Once.LinCore.VCode.Arm.Recursion.NodeStep.NSt (fs-numerics Mach) (fs-ffi Mach) bw {Mach} (univ ds f) NCTY wordOf ldConst (Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image) using (Facts; eg2-from; facts-ok; facts?; node-step-at)
    module NRM = Once.LinCore.VCode.Arm.Recursion.NilRun.NR (fs-numerics Mach) (fs-ffi Mach) bw {Mach} (univ ds f) NCTY wordOf ldConst (Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image) using (nil-run; nil-runG)
    module OM = Once.LinCore.VCode.Apex.OwedMachine.M Mach bw (univ ds f) NCTY (Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image) using (lit-ok)
    module RC = Once.LinCore.VCode.Arm.Recursion.Call.RC (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst (Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image) wordOf (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image) using (FnRun; rec-call)
    module LAM = Once.LinCore.VCode.Sim.Base.ListArm.LA (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst (Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image) wordOf (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image) using (ListOwed; ListOwedW; land-list)
    module CMm = Once.LinCore.VCode.Arm.ListMap.Cover.CM (fs-numerics Mach) bw (univ ds f) NCTY using (CovM; covM?; module CovM)
    module CDm = Once.LinCore.VCode.Arm.ListMap.CoverDec.CD (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ldConst (univ ds f) NCTY using (covOf; covOfB; covV; covVB; listCov; listCovB)
    module CMB = Once.LinCore.VCode.Arm.ListMap.CoverB.CMB (fs-numerics Mach) bw (univ ds f) NCTY using (CovMB; covMB?; module CovMB)
    module RCB = Once.LinCore.VCode.Arm.Recursion.CallB.RCB (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst (Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image) wordOf (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image) using (FnRunB; rec-callB)

  private
    gate-ofB : ∀ {Γ′} {ds′ : Defs Γ′} {F E A} {pa : SrcPath} {p : lentOn ≡ true} {alg : Tm Γ′ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A}
             → recOn (kbfold {at = pa} ds′ F p alg) ≡ true → recGate ds′ F alg ≡ true
    gate-ofB {ds′ = ds′} {F} {pa = pa} {p} {alg} e = ∧₂ (genOf (verdictOf (kbfold {at = pa} ds′ F p alg))) e
      where ∧₂ : ∀ a {b} → a Data.Bool.Base.∧ b ≡ true → b ≡ true
            ∧₂ true  q = q
            ∧₂ false ()

    -- (L1) the lent fold's answer word: R3's lent run's (`CoreRun.rec-runB`)
    ansB : ∀ {Γ′} (ds′ : Defs Γ′) {G E} (pa : SrcPath) {p : lentOn ≡ true}
             (alg : Tm Γ′ (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E) (LF∙ (shapeF (Kone ⊕f G)) (Bt int)) (Bt int))
         → RecInv ds′ (Kone ⊕f G) alg → MV E → MV (μt (Kone ⊕f G)) → ℕ → StoredValue Mach
    ansB ds′ pa {p} alg I e v n = wordOf {int} (er (RecOutW.w (rec-runB ds′ pa {p} alg I e v n)))

  -- ★★ what the loops not yet proved owe: a call of an arm key other than the recursion's lands
  postulate
    arm-lands-owed : ∀ {σ′ : BSig} {Es S U′} {κ : Key σ′} {kc : Codeᴵ (top σ′ ⊳ Es ∣ cod σ′ ∷ S) U′} {r : Ret U′ VR.T₀}
                       {es : Slots (top σ′ ⊳ Es)} {a : MV (dom σ′)} {os : Stk S} {n σ h k₀}
                   → (ak : ArmKey κ) → NonRec ak → InvI (es ∥ a ∷ˢ os) r n h → In.CIn U (call κ ⨾ kc) → BR.BaseR (call κ ⨾ kc) r (es ∥ a ∷ˢ os) n σ k₀
                   → BR.L.Land (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image) (StepI.i-call {κ = κ} {k = kc} {r = r} {es = es} {a = a} {os = os} {n = n}) σ k₀

  -- ★★ (plan 0.159 arm 5 B2) a list write's key the cover reads (`Arm.ListMap.CoverDec.CD.listCov`: a list of words
  -- mapped in place, one word an element of the element's own, its code plain): the narrowed milestone's; the decided-check
  -- reports the same decision (`Passes.Decided`'s `listCov`)
  listCov : ∀ {Γ′} (ds′ : Defs Γ′) (F : LF) (A : LTy) {E} (alg : Tm Γ′ E (LF∙ F A) A) → Data.Bool.Base.Bool
  listCov = CDm.listCov

  -- (plan 0.159 arm 6) …and a lent list write's key the lent cover reads (`CoverDec.CD.listCovB`)
  listCovB : ∀ {Γ′} (ds′ : Defs Γ′) (F : LF) (A : LTy) {E} (alg : Tm Γ′ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A) → Data.Bool.Base.Bool
  listCovB = CDm.listCovB

  -- ★★ what a list write's key owes (`Sim.Base.ListArm.ListOwed`: the core's run, the machine's call), where the cover
  -- does not read it
  postulate
    list-owed : ∀ {Γ′} {ds′ : Defs Γ′} {F E A} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ F A) A}
              → (bsig (just E) (μt F) A , kfold {at = pa} ds′ F alg) ∈ allK U → listOn (kfold {at = pa} ds′ F alg) ≡ true
              → listCov ds′ F A alg ≡ false → LAM.ListOwed ds′ pa alg
    -- (plan 0.159 arm 6) …and a lent list write's key, where the lent cover does not read it
    list-owedB : ∀ {Γ′} {ds′ : Defs Γ′} {F E A} {pa : SrcPath} {p : lentOn ≡ true} {alg : Tm Γ′ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A}
               → (bsig (just (μt F ⊗t E)) One A , kbfold {at = pa} ds′ F p alg) ∈ allK U → listOn (kbfold {at = pa} ds′ F p alg) ≡ true
               → listCovB ds′ F A alg ≡ false → LAM.ListOwedW ds′ pa (borrows p) alg

  -- (the owned fold's code, at either answer form: `rets` its words, a pick a test's)
  ShapeO : ∀ {Γ′} → Once.LinCore.CoreOpt.Recognise.Recursion.Answer (fs-numerics Mach) → Defs Γ′ → (F : LF) → ∀ {E X} → Tm Γ′ E X (Bt int) → ℕ → Data.List.Base.List (VFun ℕ) → Set
  ShapeO tl ds′ F {E} alg j fs = FMU.ShapeT tl true (wsz E) (upTo (wsz E) ++ wsz E ∷ []) ds′ F alg j fs

  -- ★★ (arm 2 B, R4) what the tree recursion's call owes, at a fold the recursion takes (`recOn`): the machine's call
  -- computes the core's run's value (R4); a lent fold's landing whole. (R2, its answer holds no cell:
  -- `Arm.Recursion.Words.rec-words`; R3, the core's run: `Arm.Recursion.CoreRun.rec-run`.)
  postulate
    rec-call-owed : ∀ {Γ′} {ds′ : Defs Γ′} {F E Es S U′ A} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ F A) A}
                      {kc : Codeᴵ (E ∷ Es ∣ A ∷ S) U′} {r : Ret U′ VR.T₀}
                      {es : Slots (E ∷ Es)} {v : MV (μt F)} {os : Stk S} {n σ}
                  → recOn (kfold {at = pa} ds′ F alg) ≡ true
                  → (V : VR.VRelated (call (kfold {at = pa} ds′ F alg) ⨾ kc) r (es ∥ v ∷ˢ os) n σ)
                  → ∀ {h} → InvH (es ∥ (v ∷ˢ os)) r n h → Inj (VR.VRelated.v-θ V) h
                  → (rr : RecOut ds′ pa alg (see es) v n)
                  → ∀ n″ → Σ ℕ λ N → Σ MM.VState λ σ′ → MM.stepsS (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image) N σ ≡ σ′
                     × Σ (VR.VRelated kc r (es ∥ RecOut.w rr ∷ˢ os) n″ σ′) (λ W → VR.VRelated.v-θ W ≡ VR.VRelated.v-θ V)
                     × LocState.ev-log (SM.Mem.loc (MM.VState.vmem σ′)) ≡ LocState.ev-log (SM.Mem.loc (MM.VState.vmem σ))
                     × VR.FrameKeep σ σ′
                     × TR.Tr N σ
    -- (R4c) an `Int` answer's recursion, where it gives code, at a layer of other than two children: the node function's
    -- run at one node, its children that are nodes run (the induction is `NodeRun.NR.Ind`; at two children
    -- `Arm.Recursion.NodeStep` proves it from the code facts, `node-facts-owed`)
    node-step-owed : ∀ {Γ′} {ds′ : Defs Γ′} {G E} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (Bt int)) (Bt int)}
                 → recOn (kfold {at = pa} ds′ (Kone ⊕f G) alg) ≡ true → (fG : Flat G) (I : RecInv ds′ (Kone ⊕f G) alg) (j : ℕ) → ∀ {fs}
                 → recForm true j (wsz E) (upTo (wsz E) ++ wsz E ∷ []) ds′ (Kone ⊕f G) (Bt int) alg ≡ just fs
                 → (∀ {i l} → kidsOf G 0 ≡ i ∷ l ∷ [] → ⊥)
                 → ∀ i p → Worded p → NDM.KidsIH ds′ fG pa alg I (nameR j) fG p → ∀ t → NDM.GAtS ds′ fG pa alg I (nameR j) t i p
    -- (R4d) nil's code, where an op of it is no word op
    z-run-owed : ∀ {Γ′} {ds′ : Defs Γ′} {G E} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (Bt int)) (Bt int)}
                 → (fG : Flat G) (I : RecInv ds′ (Kone ⊕f G) alg) (j : ℕ) → ∀ {tl fs}
                 → (S : ShapeO tl ds′ (Kone ⊕f G) alg j fs) → EXM.plainE (FMU.Shape.zS S) ≡ false
                 → FF0.ZRun ds′ fG pa alg I (FMU.Shape.zc S) (FMU.Shape.zr S)
    -- where the recursion gives no code (its block the lowering's own)
    fn-low-owed : ∀ {Γ′} {ds′ : Defs Γ′} {G E} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (Bt int)) (Bt int)}
                → recOn (kfold {at = pa} ds′ (Kone ⊕f G) alg) ≡ true → (fG : Flat G) (I : RecInv ds′ (Kone ⊕f G) alg)
                → (p : (bsig (just E) (μt (Kone ⊕f G)) (Bt int) , kfold {at = pa} ds′ (Kone ⊕f G) alg) ∈ allK U)
                → recForm true (idx p) (wsz E) (upTo (wsz E) ++ wsz E ∷ []) ds′ (Kone ⊕f G) (Bt int) alg ≡ nothing
                → RC.FnRun ds′ fG pa alg I (nameOf (idx p))
    -- (L1, R4c lent) the lent node function's step at one node, where the lent recursion gives code, at a layer of
    -- other than two children (two: `node-atB`)
    node-stepB-owed : ∀ {Γ′} {ds′ : Defs Γ′} {G E} {pa : SrcPath} {p : lentOn ≡ true}
                        {alg : Tm Γ′ (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E) (LF∙ (shapeF (Kone ⊕f G)) (Bt int)) (Bt int)}
                    → recOn (kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ≡ true → (fG : Flat G) (I : RecInv ds′ (Kone ⊕f G) alg)
                    → (j : ℕ) → ∀ {fs} → recForm false j (wsz E) (wsz E ∷ upTo (wsz E)) ds′ (Kone ⊕f G) (Bt int) alg ≡ just fs
                    → (∀ {i l} → kidsOf G 0 ≡ i ∷ l ∷ [] → ⊥)
                    → ∀ i p′ → Worded p′ → NDM.Gen.KidsIH fG (ansB ds′ pa {p} alg I) false (nameR j) fG p′
                    → ∀ t → NDM.Gen.GAtS fG (ansB ds′ pa {p} alg I) false (nameR j) t i p′
    -- (L1, R4d lent) nil's code, lent, where an op of it is no word op
    z-runB-owed : ∀ {Γ′} {ds′ : Defs Γ′} {G E} {pa : SrcPath} {p : lentOn ≡ true}
                    {alg : Tm Γ′ (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E) (LF∙ (shapeF (Kone ⊕f G)) (Bt int)) (Bt int)}
                → (fG : Flat G) (I : RecInv ds′ (Kone ⊕f G) alg) (j : ℕ) → ∀ {tl fs}
                → (S : FMU.ShapeT tl false (wsz E) (wsz E ∷ upTo (wsz E)) ds′ (Kone ⊕f G) alg j fs) → EXM.plainE (FMU.Shape.zS S) ≡ false
                → FF0.Gen.ZRun fG (ansB ds′ pa {p} alg I) false (FMU.Shape.zc S) (FMU.Shape.zr S)
    -- where the lent recursion gives no code (its block the lowering's own)
    fn-lowB-owed : ∀ {Γ′} {ds′ : Defs Γ′} {G E} {pa : SrcPath} {p : lentOn ≡ true}
                     {alg : Tm Γ′ (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E) (LF∙ (shapeF (Kone ⊕f G)) (Bt int)) (Bt int)}
                 → recOn (kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ≡ true → (fG : Flat G) (I : RecInv ds′ (Kone ⊕f G) alg)
                 → (q : (bsig (just (μt (Kone ⊕f G) ⊗t E)) One (Bt int) , kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ∈ allK U)
                 → recForm false (idx q) (wsz E) (wsz E ∷ upTo (wsz E)) ds′ (Kone ⊕f G) (Bt int) alg ≡ nothing
                 → RCB.FnRunB ds′ fG pa {p} alg I (nameOf (idx q))
    -- (L1) the lent fold's call on the machine at any other answer or layer: its function's run, at R3's run
    -- (`CoreRun.rec-runB`)
    rec-lent-call-owed : ∀ {Γ′} {ds′ : Defs Γ′} {F E Es S U′ A} {pa : SrcPath} {p : lentOn ≡ true}
                           {alg : Tm Γ′ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A}
                           {kc : Codeᴵ ((μt F ⊗t E) ∷ Es ∣ A ∷ S) U′} {r : Ret U′ VR.T₀}
                           {es : Slots ((μt F ⊗t E) ∷ Es)} {a : MV One} {os : Stk S} {n σ}
                       → recOn (kbfold {at = pa} ds′ F p alg) ≡ true
                       → (V : VR.VRelated (call (kbfold {at = pa} ds′ F p alg) ⨾ kc) r (es ∥ a ∷ˢ os) n σ)
                       → ∀ {h} → InvH (es ∥ (a ∷ˢ os)) r n h → Inj (VR.VRelated.v-θ V) h
                       → (rr : RecOutW ds′ pa (borrows p) alg (see es) a n)
                       → ∀ n″ → Σ ℕ λ N → Σ MM.VState λ σ′ → MM.stepsS (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image) N σ ≡ σ′
                          × Σ (VR.VRelated kc r (es ∥ RecOutW.w rr ∷ˢ os) n″ σ′) (λ W → VR.VRelated.v-θ W ≡ VR.VRelated.v-θ V)
                          × LocState.ev-log (SM.Mem.loc (MM.VState.vmem σ′)) ≡ LocState.ev-log (SM.Mem.loc (MM.VState.vmem σ))
                          × VR.FrameKeep σ σ′
                          × TR.Tr N σ

  private
    open Once.LinCore.VCode.Sim.Base.Recursion.SR (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst (Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image) wordOf (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image) using (land-rec)

    -- (R4b) the fold function's run: its code's (`FoldFun.FF.Run.fnRun`, its shape `Form.FM.shape`), where the recursion
    -- gives code
    -- (R4d) the world's contract at a returning op: `o-op` at no event
    oV : EXM.OpC
    oV {s} {x} {y₀} eo fs = o-op {s} {x} {y₀} {[]} {LocState.ev-log (FlatMachine.FlatState.floc {Mach} fs)} (subst (λ t → OpPath t [] (inj₁ y₀)) (sym eo) p-ret) refl fs refl

    -- ★ (R4c, A1) THE NODE FUNCTION'S CODE FACTS at two children: the tree's children are the layer's (`eK`), and the
    -- lowering's node function meets the body's gates with its answer at one name (`NodeStep.NSt.Facts`). Static facts of
    -- the generated code, DECIDED on it (`nodeOK`, sound by `node-sound`); owed only where the decision says no

    -- (the nil's and the node's normal forms are the recursion's, at either mode's shape)
    eZ-of : ∀ {Γ′} {ds′ : Defs Γ′} {G E X} {alg : Tm Γ′ E X (Bt int)} {tl own wE ps j fs} (S : FMU.ShapeT tl own wE ps ds′ (Kone ⊕f G) alg j fs) {z : _}
          → normal ds′ alg (envOf E) (sv-inl sv-unit) ≡ just z → FMU.Shape.zS S ∷ [] ≡ z ∷ []
    eZ-of S nilS = Once.LinCore.VCode.Arm.Recursion.ShapeEqs.SE.zS-eq (fs-numerics Mach) (fs-ffi Mach) bw (univ ds f) NCTY S nilS

    eN-of : ∀ {Γ′} {ds′ : Defs Γ′} {G E X} {alg : Tm Γ′ E X (Bt int)} {tl own wE ps j fs} (S : FMU.ShapeT tl own wE ps ds′ (Kone ⊕f G) alg j fs) {c : _}
          → normal ds′ alg (envOf E) (sv-inr (nodeIn (Bt int) G)) ≡ just c → FMU.Shape.cS S ∷ [] ≡ c ∷ []
    eN-of S nodeS = Once.LinCore.VCode.Arm.Recursion.ShapeEqs.SE.cS-eq (fs-numerics Mach) (fs-ffi Mach) bw (univ ds f) NCTY S nodeS

    -- the facts at a fold `FI` and mode `own`, at the shape `S` of that mode's code (`NodeStep.NSt.Facts`)
    FactsG : ∀ {Γ′} {ds′ : Defs Γ′} {G E′ E X} {alg : Tm Γ′ E X (Bt int)}
           → (fG : Flat G) (FI : Once.LinCore.VCode.Arm.Recursion.NodeVal.FoldI (fs-numerics Mach) (fs-ffi Mach) bw fG E′) (own : Data.Bool.Base.Bool) {wE : ℕ} {ps : Data.List.Base.List ℕ}
           → (j : ℕ) {fs : _} (S : FMU.ShapeG own wE ps ds′ (Kone ⊕f G) alg j fs) {i l : ℕ} (k2 : kidsOf G 0 ≡ i ∷ l ∷ []) → Set
    FactsG fG FI own {wE} j S {i} {l} k2 =
      Σ (FMU.Shape.tp S ∷ Data.List.Base.reverse (FMU.Shape.tqs S) ≡ i ∷ l ∷ []) λ eK →
        NS.Facts fG FI own (nameR j) wE i l (FMU.Shape.zS S ∷ []) (FMU.Shape.cS S ∷ []) OM.lit-ok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2
          (NS.eg2-from fG FI own (nameR j) wE i l (FMU.Shape.zS S ∷ []) (FMU.Shape.cS S ∷ []) OM.lit-ok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 eK (FMU.Shape.eg S))

    -- the decision, by the children's equation
    okdG : ∀ {Γ′} {ds′ : Defs Γ′} {G E′ E X} {alg : Tm Γ′ E X (Bt int)}
         → (fG : Flat G) (FI : Once.LinCore.VCode.Arm.Recursion.NodeVal.FoldI (fs-numerics Mach) (fs-ffi Mach) bw fG E′) (own : Data.Bool.Base.Bool) {wE : ℕ} {ps : Data.List.Base.List ℕ}
         → (j : ℕ) {fs : _} (S : FMU.ShapeG own wE ps ds′ (Kone ⊕f G) alg j fs) {i l : ℕ} (k2 : kidsOf G 0 ≡ i ∷ l ∷ [])
         → Dec (FMU.Shape.tp S ∷ Data.List.Base.reverse (FMU.Shape.tqs S) ≡ i ∷ l ∷ []) → Data.Bool.Base.Bool
    okdG fG FI own {wE} j S {i} {l} k2 (yes eK) =
      NS.facts? fG FI own (nameR j) wE i l (FMU.Shape.zS S ∷ []) (FMU.Shape.cS S ∷ []) OM.lit-ok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2
        (NS.eg2-from fG FI own (nameR j) wE i l (FMU.Shape.zS S ∷ []) (FMU.Shape.cS S ∷ []) OM.lit-ok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 eK (FMU.Shape.eg S))
    okdG fG FI own j S k2 (no _) = false

    -- ★ decided per program: the children's equation, then the facts
    nodeOKG : ∀ {Γ′} {ds′ : Defs Γ′} {G E′ E X} {alg : Tm Γ′ E X (Bt int)}
            → (fG : Flat G) (FI : Once.LinCore.VCode.Arm.Recursion.NodeVal.FoldI (fs-numerics Mach) (fs-ffi Mach) bw fG E′) (own : Data.Bool.Base.Bool) {wE : ℕ} {ps : Data.List.Base.List ℕ}
            → (j : ℕ) {fs : _} (S : FMU.ShapeG own wE ps ds′ (Kone ⊕f G) alg j fs) {i l : ℕ} (k2 : kidsOf G 0 ≡ i ∷ l ∷ []) → Data.Bool.Base.Bool
    nodeOKG fG FI own j S {i} {l} k2 =
      okdG fG FI own j S k2 (Data.List.Properties.≡-dec Data.Nat._≟_ (FMU.Shape.tp S ∷ Data.List.Base.reverse (FMU.Shape.tqs S)) (i ∷ l ∷ []))

    -- sound: a yes gives the facts (the fold's nil and node the shape's)
    node-soundG : ∀ {Γ′} {ds′ : Defs Γ′} {G E′ E X} {alg : Tm Γ′ E X (Bt int)}
                → (fG : Flat G) (FI : Once.LinCore.VCode.Arm.Recursion.NodeVal.FoldI (fs-numerics Mach) (fs-ffi Mach) bw fG E′) (own : Data.Bool.Base.Bool) {wE : ℕ} {ps : Data.List.Base.List ℕ}
                → (j : ℕ) {fs : _} (S : FMU.ShapeG own wE ps ds′ (Kone ⊕f G) alg j fs) {i l : ℕ} (k2 : kidsOf G 0 ≡ i ∷ l ∷ [])
                → FMU.Shape.zS S ∷ [] ≡ Once.LinCore.VCode.Arm.Recursion.NodeVal.FoldI.z FI ∷ []
                → FMU.Shape.cS S ∷ [] ≡ Once.LinCore.VCode.Arm.Recursion.NodeVal.FoldI.c FI ∷ []
                → (d : Dec (FMU.Shape.tp S ∷ Data.List.Base.reverse (FMU.Shape.tqs S) ≡ i ∷ l ∷ [])) → okdG fG FI own j S k2 d ≡ true
                → FactsG fG FI own j S k2
    node-soundG fG FI own {wE} j S {i} {l} k2 eZ eN (yes eK) q =
      eK , NS.facts-ok fG FI own (nameR j) wE i l (FMU.Shape.zS S ∷ []) (FMU.Shape.cS S ∷ []) OM.lit-ok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2
             (NS.eg2-from fG FI own (nameR j) wE i l (FMU.Shape.zS S ∷ []) (FMU.Shape.cS S ∷ []) OM.lit-ok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 eK (FMU.Shape.eg S)) eZ eN q
    node-soundG fG FI own j S k2 eZ eN (no _) ()

    -- the facts: decided, else what is owed where the decision says no
    facts-ofG : ∀ {Γ′} {ds′ : Defs Γ′} {G E′ E X} {alg : Tm Γ′ E X (Bt int)}
              → (fG : Flat G) (FI : Once.LinCore.VCode.Arm.Recursion.NodeVal.FoldI (fs-numerics Mach) (fs-ffi Mach) bw fG E′) (own : Data.Bool.Base.Bool) {wE : ℕ} {ps : Data.List.Base.List ℕ}
              → (j : ℕ) {fs : _} (S : FMU.ShapeG own wE ps ds′ (Kone ⊕f G) alg j fs) {i l : ℕ} (k2 : kidsOf G 0 ≡ i ∷ l ∷ [])
              → FMU.Shape.zS S ∷ [] ≡ Once.LinCore.VCode.Arm.Recursion.NodeVal.FoldI.z FI ∷ []
              → FMU.Shape.cS S ∷ [] ≡ Once.LinCore.VCode.Arm.Recursion.NodeVal.FoldI.c FI ∷ []
              → (nodeOKG fG FI own j S k2 ≡ false → FactsG fG FI own j S k2)
              → FactsG fG FI own j S k2
    facts-ofG fG FI own j S {i} {l} k2 eZ eN owed = by (nodeOKG fG FI own j S k2) refl
      where
        by : ∀ b → nodeOKG fG FI own j S k2 ≡ b → FactsG fG FI own j S k2
        by true  q = node-soundG fG FI own j S k2 eZ eN (Data.List.Properties.≡-dec Data.Nat._≟_ (FMU.Shape.tp S ∷ Data.List.Base.reverse (FMU.Shape.tqs S)) (i ∷ l ∷ [])) q
        by false q = owed q

    -- ★ owned: at the owned fold (`NodeVal.foldI-own`)
    nodeOK : ∀ {Γ′} {ds′ : Defs Γ′} {G E} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (Bt int)) (Bt int)}
             → (fG : Flat G) (kids : (1 Data.Nat.<ᵇ Data.List.Base.length (kidsOf G 0)) ≡ true) {z c : _}
               (nilS : normal ds′ alg (envOf E) (sv-inl sv-unit) ≡ just z)
               (nodeS : normal ds′ alg (envOf E) (sv-inr (nodeIn (Bt int) G)) ≡ just c)
             → (j : ℕ) {fs : _} (S : FMU.Shape ds′ (Kone ⊕f G) alg j fs) {i l : ℕ} (k2 : kidsOf G 0 ≡ i ∷ l ∷ []) → Data.Bool.Base.Bool
    nodeOK {ds′ = ds′} {pa = pa} {alg} fG kids nilS nodeS j S k2 =
      nodeOKG fG (Once.LinCore.VCode.Arm.Recursion.NodeVal.foldI-own (fs-numerics Mach) (fs-ffi Mach) bw ds′ pa alg fG kids nilS nodeS) true j S k2

    postulate
      node-facts-owed : ∀ {Γ′} {ds′ : Defs Γ′} {G E} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (Bt int)) (Bt int)}
                      → recOn (kfold {at = pa} ds′ (Kone ⊕f G) alg) ≡ true
                      → (fG : Flat G) (kids : (1 Data.Nat.<ᵇ Data.List.Base.length (kidsOf G 0)) ≡ true) {z c : _}
                        (nilS : normal ds′ alg (envOf E) (sv-inl sv-unit) ≡ just z)
                        (nodeS : normal ds′ alg (envOf E) (sv-inr (nodeIn (Bt int) G)) ≡ just c)
                      → (j : ℕ) {fs : _} (S : FMU.Shape ds′ (Kone ⊕f G) alg j fs) {i l : ℕ} (k2 : kidsOf G 0 ≡ i ∷ l ∷ [])
                      → nodeOK {pa = pa} fG kids nilS nodeS j S k2 ≡ false
                      → FactsG fG (Once.LinCore.VCode.Arm.Recursion.NodeVal.foldI-own (fs-numerics Mach) (fs-ffi Mach) bw ds′ pa alg fG kids nilS nodeS) true j S k2

    facts-of : ∀ {Γ′} {ds′ : Defs Γ′} {G E} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (Bt int)) (Bt int)}
             → (fG : Flat G) (kids : (1 Data.Nat.<ᵇ Data.List.Base.length (kidsOf G 0)) ≡ true) {z c : _}
               (nilS : normal ds′ alg (envOf E) (sv-inl sv-unit) ≡ just z)
               (nodeS : normal ds′ alg (envOf E) (sv-inr (nodeIn (Bt int) G)) ≡ just c)
             → (j : ℕ) {fs : _} (S : FMU.Shape ds′ (Kone ⊕f G) alg j fs) {i l : ℕ} (k2 : kidsOf G 0 ≡ i ∷ l ∷ []) → recOn (kfold {at = pa} ds′ (Kone ⊕f G) alg) ≡ true
             → FactsG fG (Once.LinCore.VCode.Arm.Recursion.NodeVal.foldI-own (fs-numerics Mach) (fs-ffi Mach) bw ds′ pa alg fG kids nilS nodeS) true j S k2
    facts-of {ds′ = ds′} {pa = pa} {alg} fG kids nilS nodeS j S k2 e =
      facts-ofG fG (Once.LinCore.VCode.Arm.Recursion.NodeVal.foldI-own (fs-numerics Mach) (fs-ffi Mach) bw ds′ pa alg fG kids nilS nodeS) true j S k2
        (eZ-of S nilS) (eN-of S nodeS) (node-facts-owed e fG kids nilS nodeS j S k2)

    -- ★ (L1) lent: at the lent fold (`NodeVal.foldI-lent`) and the lent code (`Form.ShapeG false`)
    nodeOKB : ∀ {Γ′} {ds′ : Defs Γ′} {G E} {pa : SrcPath} {p : lentOn ≡ true}
                {alg : Tm Γ′ (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E) (LF∙ (shapeF (Kone ⊕f G)) (Bt int)) (Bt int)}
            → (fG : Flat G) (kids : (1 Data.Nat.<ᵇ Data.List.Base.length (kidsOf G 0)) ≡ true) {z c : _}
              (nilS : normal ds′ alg (envOf (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E)) (sv-inl sv-unit) ≡ just z)
              (nodeS : normal ds′ alg (envOf (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E)) (sv-inr (nodeIn (Bt int) G)) ≡ just c)
            → (j : ℕ) {fs : _} (S : FMU.ShapeG false (wsz E) (wsz E ∷ upTo (wsz E)) ds′ (Kone ⊕f G) alg j fs) {i l : ℕ} (k2 : kidsOf G 0 ≡ i ∷ l ∷ [])
            → Data.Bool.Base.Bool
    nodeOKB {ds′ = ds′} {pa = pa} {p} {alg} fG kids nilS nodeS j S k2 =
      nodeOKG fG (Once.LinCore.VCode.Arm.Recursion.NodeVal.foldI-lent (fs-numerics Mach) (fs-ffi Mach) bw ds′ pa {p} alg fG kids nilS nodeS) false j S k2

    postulate
      node-factsB-owed : ∀ {Γ′} {ds′ : Defs Γ′} {G E} {pa : SrcPath} {p : lentOn ≡ true}
                           {alg : Tm Γ′ (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E) (LF∙ (shapeF (Kone ⊕f G)) (Bt int)) (Bt int)}
                       → recOn (kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ≡ true
                       → (fG : Flat G) (kids : (1 Data.Nat.<ᵇ Data.List.Base.length (kidsOf G 0)) ≡ true) {z c : _}
                         (nilS : normal ds′ alg (envOf (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E)) (sv-inl sv-unit) ≡ just z)
                         (nodeS : normal ds′ alg (envOf (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E)) (sv-inr (nodeIn (Bt int) G)) ≡ just c)
                       → (j : ℕ) {fs : _} (S : FMU.ShapeG false (wsz E) (wsz E ∷ upTo (wsz E)) ds′ (Kone ⊕f G) alg j fs) {i l : ℕ} (k2 : kidsOf G 0 ≡ i ∷ l ∷ [])
                       → nodeOKB {pa = pa} {p} fG kids nilS nodeS j S k2 ≡ false
                       → FactsG fG (Once.LinCore.VCode.Arm.Recursion.NodeVal.foldI-lent (fs-numerics Mach) (fs-ffi Mach) bw ds′ pa {p} alg fG kids nilS nodeS) false j S k2

    facts-ofB : ∀ {Γ′} {ds′ : Defs Γ′} {G E} {pa : SrcPath} {p : lentOn ≡ true}
                  {alg : Tm Γ′ (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E) (LF∙ (shapeF (Kone ⊕f G)) (Bt int)) (Bt int)}
              → (fG : Flat G) (kids : (1 Data.Nat.<ᵇ Data.List.Base.length (kidsOf G 0)) ≡ true) {z c : _}
                (nilS : normal ds′ alg (envOf (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E)) (sv-inl sv-unit) ≡ just z)
                (nodeS : normal ds′ alg (envOf (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E)) (sv-inr (nodeIn (Bt int) G)) ≡ just c)
              → (j : ℕ) {fs : _} (S : FMU.ShapeG false (wsz E) (wsz E ∷ upTo (wsz E)) ds′ (Kone ⊕f G) alg j fs) {i l : ℕ} (k2 : kidsOf G 0 ≡ i ∷ l ∷ [])
              → recOn (kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ≡ true
              → FactsG fG (Once.LinCore.VCode.Arm.Recursion.NodeVal.foldI-lent (fs-numerics Mach) (fs-ffi Mach) bw ds′ pa {p} alg fG kids nilS nodeS) false j S k2
    facts-ofB {ds′ = ds′} {pa = pa} {p} {alg} fG kids nilS nodeS j S k2 e =
      facts-ofG fG (Once.LinCore.VCode.Arm.Recursion.NodeVal.foldI-lent (fs-numerics Mach) (fs-ffi Mach) bw ds′ pa {p} alg fG kids nilS nodeS) false j S k2
        (eZ-of S nilS) (eN-of S nodeS) (node-factsB-owed e fG kids nilS nodeS j S k2)

    -- the node step at the fold's run (`NodeRun.NR.Ind`'s)
    StepsAt : ∀ {Γ′} (ds′ : Defs Γ′) {G E} (pa : SrcPath) (alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (Bt int)) (Bt int)) (fG : Flat G) (I : RecInv ds′ (Kone ⊕f G) alg) (j : ℕ) → Set
    StepsAt ds′ pa alg fG I j = ∀ i p′ → Worded p′ → NDM.KidsIH ds′ fG pa alg I (nameR j) fG p′ → ∀ t → NDM.GAtS ds′ fG pa alg I (nameR j) t i p′

    -- …at a layer of two children, the fold's invariant at its parts
    TwoAt : ∀ {Γ′} (ds′ : Defs Γ′) {G E} (pa : SrcPath) (alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (Bt int)) (Bt int)) (fG : Flat G) (j : ℕ) → Set
    TwoAt ds′ {G} {E} pa alg fG j =
      (kids : (1 Data.Nat.<ᵇ Data.List.Base.length (kidsOf G 0)) ≡ true) {z c : _}
      (nilS : normal ds′ alg (envOf E) (sv-inl sv-unit) ≡ just z) (nodeS : normal ds′ alg (envOf E) (sv-inr (nodeIn (Bt int) G)) ≡ just c)
      → ∀ {i l} → kidsOf G 0 ≡ i ∷ l ∷ [] → StepsAt ds′ pa alg fG (rinv (layered fG kids) w-bt nilS nodeS) j

    -- ★★ (R4c) the node step's skeleton, either answer form: at two children `two`, else owed
    node-atW : ∀ {Γ′} {ds′ : Defs Γ′} {G E} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (Bt int)) (Bt int)}
             → recOn (kfold {at = pa} ds′ (Kone ⊕f G) alg) ≡ true → (fG : Flat G) (I : RecInv ds′ (Kone ⊕f G) alg) (j : ℕ) → ∀ {fs}
             → recForm true j (wsz E) (upTo (wsz E) ++ wsz E ∷ []) ds′ (Kone ⊕f G) (Bt int) alg ≡ just fs
             → TwoAt ds′ pa alg fG j → StepsAt ds′ pa alg fG I j
    node-atW {ds′ = ds′} {G} {E} {pa} {alg} e fG I@(rinv (layered fG′ kids) w-bt nilS nodeS) j {fs} q two =
      at2 fG′ (Once.LinCore.VCode.Arm.Recursion.NodeStep.flat-u (fs-numerics Mach) (fs-ffi Mach) bw fG′ fG)
      where
        at2 : ∀ φ → φ ≡ fG → StepsAt ds′ pa alg fG (rinv (layered φ kids) w-bt nilS nodeS) j
        at2 .fG refl = by (kidsOf G 0) refl
          where
            I₂ = rinv (layered fG kids) w-bt nilS nodeS
            by : ∀ ks → kidsOf G 0 ≡ ks → StepsAt ds′ pa alg fG I₂ j
            by (i ∷ l ∷ []) k2 = two kids nilS nodeS k2
            by [] k2 = node-step-owed e fG I₂ j q (λ {i} {l} k → nk (trans (sym k2) k))
              where nk : ∀ {i l} → [] ≡ i ∷ l ∷ [] → ⊥
                    nk ()
            by (a ∷ []) k2 = node-step-owed e fG I₂ j q (λ {i} {l} k → nk (trans (sym k2) k))
              where nk : ∀ {a i l} → a ∷ [] ≡ i ∷ l ∷ [] → ⊥
                    nk ()
            by (a ∷ b ∷ c ∷ d) k2 = node-step-owed e fG I₂ j q (λ {i} {l} k → nk (trans (sym k2) k))
              where nk : ∀ {a b c d i l} → a ∷ b ∷ c ∷ d ≡ i ∷ l ∷ [] → ⊥
                    nk ()

    -- ★★ (R4c) the node step: at two children from the code facts (`NodeStep`), else owed
    node-at : ∀ {Γ′} {ds′ : Defs Γ′} {G E} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (Bt int)) (Bt int)}
            → recOn (kfold {at = pa} ds′ (Kone ⊕f G) alg) ≡ true → (fG : Flat G) (I : RecInv ds′ (Kone ⊕f G) alg)
            → (p : (bsig (just E) (μt (Kone ⊕f G)) (Bt int) , kfold {at = pa} ds′ (Kone ⊕f G) alg) ∈ allK U) → ∀ {fs}
            → (q : recForm true (idx p) (wsz E) (upTo (wsz E) ++ wsz E ∷ []) ds′ (Kone ⊕f G) (Bt int) alg ≡ just fs)
            → (S : FMU.Shape ds′ (Kone ⊕f G) alg (idx p) fs)
            → ∀ i p′ → Worded p′ → NDM.KidsIH ds′ fG pa alg I (nameR (idx p)) fG p′ → ∀ t → NDM.GAtS ds′ fG pa alg I (nameR (idx p)) t i p′
    node-at {ds′ = ds′} {G} {E} {pa} {alg} e fG I p {fs} q S =
      node-atW e fG I (idx p) q (λ kids nilS nodeS {i} {l} k2 →
          let (eK , Fa) = facts-of {pa = pa} fG kids nilS nodeS (idx p) S k2 e
          in NS.node-step-at fG (Once.LinCore.VCode.Arm.Recursion.NodeVal.foldI-own (fs-numerics Mach) (fs-ffi Mach) bw ds′ pa alg fG kids nilS nodeS) true (nameR (idx p)) (wsz E) i l (FMU.Shape.zS S ∷ []) (FMU.Shape.cS S ∷ []) OM.lit-ok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2
               (NS.eg2-from fG (Once.LinCore.VCode.Arm.Recursion.NodeVal.foldI-own (fs-numerics Mach) (fs-ffi Mach) bw ds′ pa alg fG kids nilS nodeS) true (nameR (idx p)) (wsz E) i l (FMU.Shape.zS S ∷ []) (FMU.Shape.cS S ∷ []) OM.lit-ok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 eK (FMU.Shape.eg S))
               Fa
               (subst (λ P → MM.findFn P (e-fn (nameR (idx p))) ≡ just (Lowering.recNamed (univ ds f) NCTY (idx p) (FMU.Shape.g′ S)))
                      (sym (Once.LinCore.VCode.Apex.Instance.I.Pv-def Mach bw ds f k ro entry-frame entry-regs image))
                      (OF.find-more ds′ (Kone ⊕f G) alg p e (trans q (cong just (FMU.Shape.efs S))))))

    -- ★★ (plan 0.159 height (b)) a pick's node step at two children: decided (`NodeStepPick.pickStep`, at the code's
    -- children the layer's), else nothing
    pickAt : ∀ {Γ′} {ds′ : Defs Γ′} {G E} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (Bt int)) (Bt int)}
           → recOn (kfold {at = pa} ds′ (Kone ⊕f G) alg) ≡ true → (fG : Flat G)
           → (p : (bsig (just E) (μt (Kone ⊕f G)) (Bt int) , kfold {at = pa} ds′ (Kone ⊕f G) alg) ∈ allK U) → ∀ {fs} → recForm true (idx p) (wsz E) (upTo (wsz E) ++ wsz E ∷ []) ds′ (Kone ⊕f G) (Bt int) alg ≡ just fs
           → (S : ShapeO Once.LinCore.CoreOpt.Recognise.Recursion.pick ds′ (Kone ⊕f G) alg (idx p) fs)
           → (kids : (1 Data.Nat.<ᵇ Data.List.Base.length (kidsOf G 0)) ≡ true) {z c : _}
             (nilS : normal ds′ alg (envOf E) (sv-inl sv-unit) ≡ just z) (nodeS : normal ds′ alg (envOf E) (sv-inr (nodeIn (Bt int) G)) ≡ just c)
           → ∀ {i l} → kidsOf G 0 ≡ i ∷ l ∷ [] → Maybe (StepsAt ds′ pa alg fG (rinv (layered fG kids) w-bt nilS nodeS) (idx p))
    pickAt {ds′ = ds′} {G} {E} {pa} {alg} e fG p {fs} q S kids nilS nodeS {i} {l} k2 =
      byE (Data.List.Properties.≡-dec Data.Nat._≟_ (FMU.Shape.tp S ∷ Data.List.Base.reverse (FMU.Shape.tqs S)) (i ∷ l ∷ []))
      where
        hd : ∀ {x y : _} → Data.List.Base.List._∷_ x [] ≡ y ∷ [] → x ≡ y
        hd refl = refl
        fF′ = subst (λ P → MM.findFn P (e-fn (nameR (idx p))) ≡ just (Lowering.recNamed (univ ds f) NCTY (idx p) (FMU.Shape.g′ S)))
                    (sym (Once.LinCore.VCode.Apex.Instance.I.Pv-def Mach bw ds f k ro entry-frame entry-regs image))
                    (OF.find-more ds′ (Kone ⊕f G) alg p e (trans q (cong just (FMU.Shape.efs S))))
        byE : Dec (FMU.Shape.tp S ∷ Data.List.Base.reverse (FMU.Shape.tqs S) ≡ i ∷ l ∷ []) → Maybe (StepsAt ds′ pa alg fG (rinv (layered fG kids) w-bt nilS nodeS) (idx p))
        byE (yes eK) =
          Data.Maybe.Base.map (λ st → st fF′)
            (Once.LinCore.VCode.Arm.Recursion.NodeStepPick.NSP.pickStep (fs-numerics Mach) (fs-ffi Mach) bw {Mach} (univ ds f) NCTY wordOf ldConst (Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image) fG (Once.LinCore.VCode.Arm.Recursion.NodeVal.foldI-own (fs-numerics Mach) (fs-ffi Mach) bw ds′ pa alg fG kids nilS nodeS) true (nameR (idx p)) (wsz E) i l (FMU.Shape.zS S ∷ []) (FMU.nodesOf Once.LinCore.CoreOpt.Recognise.Recursion.pick (FMU.Shape.cS S)) OM.lit-ok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 (FMU.Shape.cS S) (sym (hd (eN-of S nodeS))) refl (eZ-of S nilS)
               (Once.LinCore.VCode.Arm.Recursion.NodeStepPick.NSP.eg2-fromP (fs-numerics Mach) (fs-ffi Mach) bw {Mach} (univ ds f) NCTY wordOf ldConst (Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image) fG (Once.LinCore.VCode.Arm.Recursion.NodeVal.foldI-own (fs-numerics Mach) (fs-ffi Mach) bw ds′ pa alg fG kids nilS nodeS) true (nameR (idx p)) (wsz E) i l (FMU.Shape.zS S ∷ []) (FMU.nodesOf Once.LinCore.CoreOpt.Recognise.Recursion.pick (FMU.Shape.cS S)) OM.lit-ok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 eK (FMU.Shape.eg S)))
        byE (no _) = nothing

    postulate
      -- (plan 0.159 height (b)) …where it is not decided: owed (the decisions take it as uncovered)
      pick-owed : ∀ {Γ′} {ds′ : Defs Γ′} {G E} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (Bt int)) (Bt int)}
                → (e : recOn (kfold {at = pa} ds′ (Kone ⊕f G) alg) ≡ true) (fG : Flat G)
                → (p : (bsig (just E) (μt (Kone ⊕f G)) (Bt int) , kfold {at = pa} ds′ (Kone ⊕f G) alg) ∈ allK U) → ∀ {fs} → (q : recForm true (idx p) (wsz E) (upTo (wsz E) ++ wsz E ∷ []) ds′ (Kone ⊕f G) (Bt int) alg ≡ just fs)
                → (S : ShapeO Once.LinCore.CoreOpt.Recognise.Recursion.pick ds′ (Kone ⊕f G) alg (idx p) fs)
                → (kids : (1 Data.Nat.<ᵇ Data.List.Base.length (kidsOf G 0)) ≡ true) {z c : _}
             (nilS : normal ds′ alg (envOf E) (sv-inl sv-unit) ≡ just z) (nodeS : normal ds′ alg (envOf E) (sv-inr (nodeIn (Bt int) G)) ≡ just c)
                → ∀ {i l} (k2 : kidsOf G 0 ≡ i ∷ l ∷ []) → pickAt e fG p q S kids nilS nodeS k2 ≡ nothing
                → StepsAt ds′ pa alg fG (rinv (layered fG kids) w-bt nilS nodeS) (idx p)

    node-atP : ∀ {Γ′} {ds′ : Defs Γ′} {G E} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (Bt int)) (Bt int)}
             → recOn (kfold {at = pa} ds′ (Kone ⊕f G) alg) ≡ true → (fG : Flat G) (I : RecInv ds′ (Kone ⊕f G) alg)
             → (p : (bsig (just E) (μt (Kone ⊕f G)) (Bt int) , kfold {at = pa} ds′ (Kone ⊕f G) alg) ∈ allK U) → ∀ {fs} → (q : recForm true (idx p) (wsz E) (upTo (wsz E) ++ wsz E ∷ []) ds′ (Kone ⊕f G) (Bt int) alg ≡ just fs)
             → ShapeO Once.LinCore.CoreOpt.Recognise.Recursion.pick ds′ (Kone ⊕f G) alg (idx p) fs → StepsAt ds′ pa alg fG I (idx p)
    node-atP {ds′ = ds′} {G} {E} {pa} {alg} e fG I p {fs} q S = node-atW e fG I (idx p) q two
      where
        two : TwoAt ds′ pa alg fG (idx p)
        two kids nilS nodeS k2 = byM (pickAt e fG p q S kids nilS nodeS k2) refl
          where
            byM : ∀ m → pickAt e fG p q S kids nilS nodeS k2 ≡ m → StepsAt ds′ pa alg fG (rinv (layered fG kids) w-bt nilS nodeS) (idx p)
            byM (just st) _ = st
            byM nothing   r = pick-owed e fG p q S kids nilS nodeS k2 r

    -- the lent node step at the fold's run (`NodeRun.NR.Gen.Ind`'s)
    StepsAtB : ∀ {Γ′} (ds′ : Defs Γ′) {G E} (pa : SrcPath) {p : lentOn ≡ true} (alg : Tm Γ′ (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E) (LF∙ (shapeF (Kone ⊕f G)) (Bt int)) (Bt int)) (fG : Flat G) (I : RecInv ds′ (Kone ⊕f G) alg) (j : ℕ) → Set
    StepsAtB ds′ pa {p} alg fG I j = ∀ i p′ → Worded p′ → NDM.Gen.KidsIH fG (ansB ds′ pa {p} alg I) false (nameR j) fG p′ → ∀ t → NDM.Gen.GAtS fG (ansB ds′ pa {p} alg I) false (nameR j) t i p′

    TwoAtB : ∀ {Γ′} (ds′ : Defs Γ′) {G E} (pa : SrcPath) {p : lentOn ≡ true} (alg : Tm Γ′ (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E) (LF∙ (shapeF (Kone ⊕f G)) (Bt int)) (Bt int)) (fG : Flat G) (j : ℕ) → Set
    TwoAtB ds′ {G} {E} pa {p} alg fG j =
      (kids : (1 Data.Nat.<ᵇ Data.List.Base.length (kidsOf G 0)) ≡ true) {z c : _}
             (nilS : normal ds′ alg (envOf (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E)) (sv-inl sv-unit) ≡ just z) (nodeS : normal ds′ alg (envOf (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E)) (sv-inr (nodeIn (Bt int) G)) ≡ just c)
      → ∀ {i l} → kidsOf G 0 ≡ i ∷ l ∷ [] → StepsAtB ds′ pa {p} alg fG (rinv (layered fG kids) w-bt nilS nodeS) j

    -- ★★ (L1, R4c lent) the lent node step's skeleton, either answer form: at two children `two`, else owed
    node-atBW : ∀ {Γ′} {ds′ : Defs Γ′} {G E} {pa : SrcPath} {p : lentOn ≡ true} {alg : Tm Γ′ (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E) (LF∙ (shapeF (Kone ⊕f G)) (Bt int)) (Bt int)}
              → recOn (kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ≡ true → (fG : Flat G) (I : RecInv ds′ (Kone ⊕f G) alg) (j : ℕ) → ∀ {fs}
              → recForm false j (wsz E) (wsz E ∷ upTo (wsz E)) ds′ (Kone ⊕f G) (Bt int) alg ≡ just fs
              → TwoAtB ds′ pa {p} alg fG j → StepsAtB ds′ pa {p} alg fG I j
    node-atBW {ds′ = ds′} {G} {E} {pa} {p} {alg} e fG I@(rinv (layered fG′ kids) w-bt nilS nodeS) j {fs} r two =
      at2 fG′ (Once.LinCore.VCode.Arm.Recursion.NodeStep.flat-u (fs-numerics Mach) (fs-ffi Mach) bw fG′ fG)
      where
        at2 : ∀ φ → φ ≡ fG → StepsAtB ds′ pa {p} alg fG (rinv (layered φ kids) w-bt nilS nodeS) j
        at2 .fG refl = by (kidsOf G 0) refl
          where
            I₂ = rinv (layered fG kids) w-bt nilS nodeS
            by : ∀ ks → kidsOf G 0 ≡ ks → StepsAtB ds′ pa {p} alg fG I₂ j
            by (i ∷ l ∷ []) k2 = two kids nilS nodeS k2
            by [] k2 = node-stepB-owed e fG I₂ j r (λ {i} {l} k → nk (trans (sym k2) k))
              where nk : ∀ {i l} → [] ≡ i ∷ l ∷ [] → ⊥
                    nk ()
            by (a ∷ []) k2 = node-stepB-owed e fG I₂ j r (λ {i} {l} k → nk (trans (sym k2) k))
              where nk : ∀ {a i l} → a ∷ [] ≡ i ∷ l ∷ [] → ⊥
                    nk ()
            by (a ∷ b ∷ c ∷ d) k2 = node-stepB-owed e fG I₂ j r (λ {i} {l} k → nk (trans (sym k2) k))
              where nk : ∀ {a b c d i l} → a ∷ b ∷ c ∷ d ≡ i ∷ l ∷ [] → ⊥
                    nk ()

    -- ★★ (L1, R4c lent) the lent node step: at two children from the code facts (`NodeStep` at the lent fold), else owed
    node-atB : ∀ {Γ′} {ds′ : Defs Γ′} {G E} {pa : SrcPath} {p : lentOn ≡ true}
                 {alg : Tm Γ′ (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E) (LF∙ (shapeF (Kone ⊕f G)) (Bt int)) (Bt int)}
             → recOn (kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ≡ true → (fG : Flat G) (I : RecInv ds′ (Kone ⊕f G) alg)
             → (q : (bsig (just (μt (Kone ⊕f G) ⊗t E)) One (Bt int) , kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ∈ allK U) → ∀ {fs}
             → (r : recForm false (idx q) (wsz E) (wsz E ∷ upTo (wsz E)) ds′ (Kone ⊕f G) (Bt int) alg ≡ just fs)
             → (S : FMU.ShapeG false (wsz E) (wsz E ∷ upTo (wsz E)) ds′ (Kone ⊕f G) alg (idx q) fs)
             → ∀ i p′ → Worded p′ → NDM.Gen.KidsIH fG (ansB ds′ pa {p} alg I) false (nameR (idx q)) fG p′
             → ∀ t → NDM.Gen.GAtS fG (ansB ds′ pa {p} alg I) false (nameR (idx q)) t i p′
    node-atB {ds′ = ds′} {G} {E} {pa} {p} {alg} e fG I q {fs} r S =
      node-atBW e fG I (idx q) r (λ kids nilS nodeS {i} {l} k2 →
          let (eK , Fa) = facts-ofB {pa = pa} {p} fG kids nilS nodeS (idx q) S k2 e
          in NS.node-step-at fG (Once.LinCore.VCode.Arm.Recursion.NodeVal.foldI-lent (fs-numerics Mach) (fs-ffi Mach) bw ds′ pa {p} alg fG kids nilS nodeS) false (nameR (idx q)) (wsz E) i l (FMU.Shape.zS S ∷ []) (FMU.Shape.cS S ∷ []) OM.lit-ok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2
               (NS.eg2-from fG (Once.LinCore.VCode.Arm.Recursion.NodeVal.foldI-lent (fs-numerics Mach) (fs-ffi Mach) bw ds′ pa {p} alg fG kids nilS nodeS) false (nameR (idx q)) (wsz E) i l (FMU.Shape.zS S ∷ []) (FMU.Shape.cS S ∷ []) OM.lit-ok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 eK (FMU.Shape.eg S))
               Fa
               (subst (λ P → MM.findFn P (e-fn (nameR (idx q))) ≡ just (Lowering.recNamed (univ ds f) NCTY (idx q) (FMU.Shape.g′ S)))
                      (sym (Once.LinCore.VCode.Apex.Instance.I.Pv-def Mach bw ds f k ro entry-frame entry-regs image))
                      (OF.find-moreB ds′ (Kone ⊕f G) p alg q e (trans r (cong just (FMU.Shape.efs S))))))

    -- ★★ (plan 0.159 height (b)) a lent pick's node step at two children: decided (`NodeStepPick.pickStep` at the lent
    -- fold), else nothing
    pickAtB : ∀ {Γ′} {ds′ : Defs Γ′} {G E} {pa : SrcPath} {p : lentOn ≡ true} {alg : Tm Γ′ (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E) (LF∙ (shapeF (Kone ⊕f G)) (Bt int)) (Bt int)}
            → recOn (kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ≡ true → (fG : Flat G)
            → (q : (bsig (just (μt (Kone ⊕f G) ⊗t E)) One (Bt int) , kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ∈ allK U) → ∀ {fs} → recForm false (idx q) (wsz E) (wsz E ∷ upTo (wsz E)) ds′ (Kone ⊕f G) (Bt int) alg ≡ just fs
            → (S : FMU.ShapeT Once.LinCore.CoreOpt.Recognise.Recursion.pick false (wsz E) (wsz E ∷ upTo (wsz E)) ds′ (Kone ⊕f G) alg (idx q) fs)
            → (kids : (1 Data.Nat.<ᵇ Data.List.Base.length (kidsOf G 0)) ≡ true) {z c : _}
             (nilS : normal ds′ alg (envOf (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E)) (sv-inl sv-unit) ≡ just z) (nodeS : normal ds′ alg (envOf (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E)) (sv-inr (nodeIn (Bt int) G)) ≡ just c)
            → ∀ {i l} → kidsOf G 0 ≡ i ∷ l ∷ [] → Maybe (StepsAtB ds′ pa {p} alg fG (rinv (layered fG kids) w-bt nilS nodeS) (idx q))
    pickAtB {ds′ = ds′} {G} {E} {pa} {p} {alg} e fG q {fs} r S kids nilS nodeS {i} {l} k2 =
      byE (Data.List.Properties.≡-dec Data.Nat._≟_ (FMU.Shape.tp S ∷ Data.List.Base.reverse (FMU.Shape.tqs S)) (i ∷ l ∷ []))
      where
        hd : ∀ {x y : _} → Data.List.Base.List._∷_ x [] ≡ y ∷ [] → x ≡ y
        hd refl = refl
        fF′ = subst (λ P → MM.findFn P (e-fn (nameR (idx q))) ≡ just (Lowering.recNamed (univ ds f) NCTY (idx q) (FMU.Shape.g′ S)))
                    (sym (Once.LinCore.VCode.Apex.Instance.I.Pv-def Mach bw ds f k ro entry-frame entry-regs image))
                    (OF.find-moreB ds′ (Kone ⊕f G) p alg q e (trans r (cong just (FMU.Shape.efs S))))
        byE : Dec (FMU.Shape.tp S ∷ Data.List.Base.reverse (FMU.Shape.tqs S) ≡ i ∷ l ∷ []) → Maybe (StepsAtB ds′ pa {p} alg fG (rinv (layered fG kids) w-bt nilS nodeS) (idx q))
        byE (yes eK) =
          Data.Maybe.Base.map (λ st → st fF′)
            (Once.LinCore.VCode.Arm.Recursion.NodeStepPick.NSP.pickStep (fs-numerics Mach) (fs-ffi Mach) bw {Mach} (univ ds f) NCTY wordOf ldConst (Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image) fG (Once.LinCore.VCode.Arm.Recursion.NodeVal.foldI-lent (fs-numerics Mach) (fs-ffi Mach) bw ds′ pa {p} alg fG kids nilS nodeS) false (nameR (idx q)) (wsz E) i l (FMU.Shape.zS S ∷ []) (FMU.nodesOf Once.LinCore.CoreOpt.Recognise.Recursion.pick (FMU.Shape.cS S)) OM.lit-ok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 (FMU.Shape.cS S) (sym (hd (eN-of S nodeS))) refl (eZ-of S nilS)
               (Once.LinCore.VCode.Arm.Recursion.NodeStepPick.NSP.eg2-fromP (fs-numerics Mach) (fs-ffi Mach) bw {Mach} (univ ds f) NCTY wordOf ldConst (Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image) fG (Once.LinCore.VCode.Arm.Recursion.NodeVal.foldI-lent (fs-numerics Mach) (fs-ffi Mach) bw ds′ pa {p} alg fG kids nilS nodeS) false (nameR (idx q)) (wsz E) i l (FMU.Shape.zS S ∷ []) (FMU.nodesOf Once.LinCore.CoreOpt.Recognise.Recursion.pick (FMU.Shape.cS S)) OM.lit-ok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) k2 eK (FMU.Shape.eg S)))
        byE (no _) = nothing

    postulate
      -- (plan 0.159 height (b)) …where it is not decided: owed (the decisions take it as uncovered)
      pick-owedB : ∀ {Γ′} {ds′ : Defs Γ′} {G E} {pa : SrcPath} {p : lentOn ≡ true} {alg : Tm Γ′ (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E) (LF∙ (shapeF (Kone ⊕f G)) (Bt int)) (Bt int)}
                 → (e : recOn (kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ≡ true) (fG : Flat G)
                 → (q : (bsig (just (μt (Kone ⊕f G) ⊗t E)) One (Bt int) , kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ∈ allK U) → ∀ {fs} → (r : recForm false (idx q) (wsz E) (wsz E ∷ upTo (wsz E)) ds′ (Kone ⊕f G) (Bt int) alg ≡ just fs)
                 → (S : FMU.ShapeT Once.LinCore.CoreOpt.Recognise.Recursion.pick false (wsz E) (wsz E ∷ upTo (wsz E)) ds′ (Kone ⊕f G) alg (idx q) fs)
                 → (kids : (1 Data.Nat.<ᵇ Data.List.Base.length (kidsOf G 0)) ≡ true) {z c : _}
             (nilS : normal ds′ alg (envOf (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E)) (sv-inl sv-unit) ≡ just z) (nodeS : normal ds′ alg (envOf (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E)) (sv-inr (nodeIn (Bt int) G)) ≡ just c)
                 → ∀ {i l} (k2 : kidsOf G 0 ≡ i ∷ l ∷ []) → pickAtB e fG q r S kids nilS nodeS k2 ≡ nothing
                 → StepsAtB ds′ pa {p} alg fG (rinv (layered fG kids) w-bt nilS nodeS) (idx q)

    node-atBP : ∀ {Γ′} {ds′ : Defs Γ′} {G E} {pa : SrcPath} {p : lentOn ≡ true} {alg : Tm Γ′ (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E) (LF∙ (shapeF (Kone ⊕f G)) (Bt int)) (Bt int)}
              → recOn (kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ≡ true → (fG : Flat G) (I : RecInv ds′ (Kone ⊕f G) alg)
              → (q : (bsig (just (μt (Kone ⊕f G) ⊗t E)) One (Bt int) , kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ∈ allK U) → ∀ {fs} → (r : recForm false (idx q) (wsz E) (wsz E ∷ upTo (wsz E)) ds′ (Kone ⊕f G) (Bt int) alg ≡ just fs)
              → FMU.ShapeT Once.LinCore.CoreOpt.Recognise.Recursion.pick false (wsz E) (wsz E ∷ upTo (wsz E)) ds′ (Kone ⊕f G) alg (idx q) fs → StepsAtB ds′ pa {p} alg fG I (idx q)
    node-atBP {ds′ = ds′} {G} {E} {pa} {p} {alg} e fG I q {fs} r S = node-atBW e fG I (idx q) r two
      where
        two : TwoAtB ds′ pa {p} alg fG (idx q)
        two kids nilS nodeS k2 = byM (pickAtB e fG q r S kids nilS nodeS k2) refl
          where
            byM : ∀ m → pickAtB e fG q r S kids nilS nodeS k2 ≡ m → StepsAtB ds′ pa {p} alg fG (rinv (layered fG kids) w-bt nilS nodeS) (idx q)
            byM (just st) _ = st
            byM nothing   e′ = pick-owedB e fG q r S kids nilS nodeS k2 e′

    -- ★ (R4d) nil's code's run: its expression's (`NilRun`), where every op of it is a word op
    z-run : ∀ {Γ′} {ds′ : Defs Γ′} {G E} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (Bt int)) (Bt int)}
          → (fG : Flat G) (I : RecInv ds′ (Kone ⊕f G) alg) (j : ℕ) → ∀ {tl fs} (S : ShapeO tl ds′ (Kone ⊕f G) alg j fs)
          → FF0.ZRun ds′ fG pa alg I (FMU.Shape.zc S) (FMU.Shape.zr S)
    z-run {ds′ = ds′} {pa = pa} {alg} fG I j S = by (EXM.plainE (FMU.Shape.zS S)) refl
      where
        by : ∀ b → EXM.plainE (FMU.Shape.zS S) ≡ b → FF0.ZRun ds′ fG pa alg I (FMU.Shape.zc S) (FMU.Shape.zr S)
        by true  q = NRM.nil-run (OM.lit-ok) (λ {s} {x} {y₀} → oV {s} {x} {y₀}) ds′ fG pa alg I S q
        by false q = z-run-owed fG I j S q

    Fw-of : ∀ {σ′} {κ : Key σ′} (p : (σ′ , κ) ∈ allK U) {Γ′} {ds′ : Defs Γ′} {F E X} {alg : Tm Γ′ E X (Bt int)} {tl j fs} → ShapeO tl ds′ F alg j fs → VFun ℕ
    Fw-of p S = Lowering.recWrap (univ ds f) NCTY (idx p) (just (FMU.Shape.o S ∷ FMU.Shape.g′ S ∷ [])) (FMU.Shape.o S)

    fF-of : ∀ {Γ′} {ds′ : Defs Γ′} {G E} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (Bt int)) (Bt int)}
          → recOn (kfold {at = pa} ds′ (Kone ⊕f G) alg) ≡ true
          → (p : (bsig (just E) (μt (Kone ⊕f G)) (Bt int) , kfold {at = pa} ds′ (Kone ⊕f G) alg) ∈ allK U) → ∀ {fs}
          → recForm true (idx p) (wsz E) (upTo (wsz E) ++ wsz E ∷ []) ds′ (Kone ⊕f G) (Bt int) alg ≡ just fs
          → ∀ {tl} (S : ShapeO tl ds′ (Kone ⊕f G) alg (idx p) fs)
          → MM.findFn (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image) (e-fn (nameOf (idx p))) ≡ just (Fw-of p S)
    fF-of {ds′ = ds′} {G} {E} {pa} {alg} e p {fs} q S =
      subst (λ P → MM.findFn P (e-fn (nameOf (idx p))) ≡ just (Fw-of p S)) (sym (Once.LinCore.VCode.Apex.Instance.I.Pv-def Mach bw ds f k ro entry-frame entry-regs image))
        (OF.find-rec ds′ (Kone ⊕f G) alg p e (trans q (cong just (FMU.Shape.efs S))))

    fn-at : ∀ {Γ′} {ds′ : Defs Γ′} {G E} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (Bt int)) (Bt int)}
          → recOn (kfold {at = pa} ds′ (Kone ⊕f G) alg) ≡ true → (fG : Flat G) (I : RecInv ds′ (Kone ⊕f G) alg)
          → (p : (bsig (just E) (μt (Kone ⊕f G)) (Bt int) , kfold {at = pa} ds′ (Kone ⊕f G) alg) ∈ allK U) → ∀ {fs}
          → (q : recForm true (idx p) (wsz E) (upTo (wsz E) ++ wsz E ∷ []) ds′ (Kone ⊕f G) (Bt int) alg ≡ just fs)
          → FMU.Shape ds′ (Kone ⊕f G) alg (idx p) fs
          → RC.FnRun ds′ fG pa alg I (nameOf (idx p))
    -- ★ the recursion's function's run, at either answer form's code and its node step
    fn-atT : ∀ {Γ′} {ds′ : Defs Γ′} {G E} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (Bt int)) (Bt int)}
           → recOn (kfold {at = pa} ds′ (Kone ⊕f G) alg) ≡ true → (fG : Flat G) (I : RecInv ds′ (Kone ⊕f G) alg)
           → (p : (bsig (just E) (μt (Kone ⊕f G)) (Bt int) , kfold {at = pa} ds′ (Kone ⊕f G) alg) ∈ allK U) → ∀ {fs} → (q : recForm true (idx p) (wsz E) (upTo (wsz E) ++ wsz E ∷ []) ds′ (Kone ⊕f G) (Bt int) alg ≡ just fs)
           → ∀ {tl} → ShapeO tl ds′ (Kone ⊕f G) alg (idx p) fs → StepsAt ds′ pa alg fG I (idx p)
           → RC.FnRun ds′ fG pa alg I (nameOf (idx p))
    fn-atT {ds′ = ds′} {G} {E} {pa} {alg} e fG I p q S nd frm₀ bl₀ cK st₀ e₀ m₀ as c wsE xw θ ev v n wv eg vvE vvV C hm =
      FF0.Run.fnRun ds′ fG pa alg I (nameOf (idx p)) (nameR (idx p)) (Fw-of p S) (fF-of e p q S) (wsz E) (FMU.Shape.aN S) (FMU.Shape.zr S) (FMU.Shape.zc S)
        (FMU.Shape.eP S) (FMU.Shape.eE S) (cong (λ bs → MM.blockAt bs 0) (FMU.Shape.eB S)) (cong (λ bs → MM.blockAt bs 1) (FMU.Shape.eB S))
        (NDM.Ind.g-run ds′ fG pa alg I (nameR (idx p)) nd) (z-run fG I (idx p) S)
        frm₀ bl₀ cK st₀ e₀ m₀ as c wsE xw θ ev v n wv eg (VW.vv-len vvE) vvV C hm

    fn-at e fG I p q S = fn-atT e fG I p q S (node-at e fG I p q S)

    -- (plan 0.159 height (b)) …and a pick's
    fn-atP : ∀ {Γ′} {ds′ : Defs Γ′} {G E} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (Bt int)) (Bt int)}
           → recOn (kfold {at = pa} ds′ (Kone ⊕f G) alg) ≡ true → (fG : Flat G) (I : RecInv ds′ (Kone ⊕f G) alg)
           → (p : (bsig (just E) (μt (Kone ⊕f G)) (Bt int) , kfold {at = pa} ds′ (Kone ⊕f G) alg) ∈ allK U) → ∀ {fs} → (q : recForm true (idx p) (wsz E) (upTo (wsz E) ++ wsz E ∷ []) ds′ (Kone ⊕f G) (Bt int) alg ≡ just fs)
           → ShapeO Once.LinCore.CoreOpt.Recognise.Recursion.pick ds′ (Kone ⊕f G) alg (idx p) fs
           → RC.FnRun ds′ fG pa alg I (nameOf (idx p))
    fn-atP e fG I p q S = fn-atT e fG I p q S (node-atP e fG I p q S)

    fn-by : ∀ {Γ′} {ds′ : Defs Γ′} {G E} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (Bt int)) (Bt int)}
          → recOn (kfold {at = pa} ds′ (Kone ⊕f G) alg) ≡ true → (fG : Flat G) (I : RecInv ds′ (Kone ⊕f G) alg)
          → (p : (bsig (just E) (μt (Kone ⊕f G)) (Bt int) , kfold {at = pa} ds′ (Kone ⊕f G) alg) ∈ allK U)
          → ∀ m → recForm true (idx p) (wsz E) (upTo (wsz E) ++ wsz E ∷ []) ds′ (Kone ⊕f G) (Bt int) alg ≡ m
          → RC.FnRun ds′ fG pa alg I (nameOf (idx p))
    fn-by e fG I p nothing   q = fn-low-owed e fG I p q
    fn-by {ds′ = ds′} {G} {E} {pa} {alg} e fG I p (just fs) q =
      byS (FMU.shape (idx p) ds′ (Kone ⊕f G) alg (gate-of {ds′ = ds′} {F = Kone ⊕f G} {pa = pa} {alg = alg} e) q)
      where
        byS : FMU.Shape ds′ (Kone ⊕f G) alg (idx p) fs ⊎ FMU.ShapeT Once.LinCore.CoreOpt.Recognise.Recursion.pick true (wsz E) (upTo (wsz E) ++ wsz E ∷ []) ds′ (Kone ⊕f G) alg (idx p) fs → RC.FnRun ds′ fG pa alg I (nameOf (idx p))
        byS (inj₁ S) = fn-at e fG I p q S
        byS (inj₂ k) = fn-atP e fG I p q k

    fn-run : ∀ {Γ′} {ds′ : Defs Γ′} {G E} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (Bt int)) (Bt int)}
           → recOn (kfold {at = pa} ds′ (Kone ⊕f G) alg) ≡ true → (fG : Flat G) (I : RecInv ds′ (Kone ⊕f G) alg)
           → (p : (bsig (just E) (μt (Kone ⊕f G)) (Bt int) , kfold {at = pa} ds′ (Kone ⊕f G) alg) ∈ allK U)
           → RC.FnRun ds′ fG pa alg I (nameOf (idx p))
    fn-run {ds′ = ds′} {G} {E} {pa} {alg} e fG I p = fn-by e fG I p (recForm true (idx p) (wsz E) (upTo (wsz E) ++ wsz E ∷ []) ds′ (Kone ⊕f G) (Bt int) alg) refl

    -- an owned fold's: R3's run, the machine's call (R4a) at an `Int` answer, else owed
    -- ★ (A5) a tree a configuration holds is worded: the invariant's words (`Image.Worded`, `InvI.i-wd`)
    worded-of : ∀ {Es S U′ A} {es : Slots Es} {v : MV A} {os : Stk S} {r : Ret U′ VR.T₀} {n h}
              → InvI (es ∥ v ∷ˢ os) r n h → Worded v
    worded-of inv = proj₁ (proj₂ (proj₁ (InvI.i-wd inv)))

    rec-own : ∀ {Γ′} {ds′ : Defs Γ′} {F E Es S U′ A} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ F A) A}
                {kc : Codeᴵ (E ∷ Es ∣ A ∷ S) U′} {r : Ret U′ VR.T₀}
                {es : Slots (E ∷ Es)} {v : MV (μt F)} {os : Stk S} {n σ h k₀}
            → recOn (kfold {at = pa} ds′ F alg) ≡ true → RecInv ds′ F alg
            → InvI (es ∥ v ∷ˢ os) r n h → In.CIn U (call (kfold {at = pa} ds′ F alg) ⨾ kc)
            → BR.BaseR (call (kfold {at = pa} ds′ F alg) ⨾ kc) r (es ∥ v ∷ˢ os) n σ k₀
            → BR.L.Land (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image) (StepI.i-call {κ = kfold {at = pa} ds′ F alg} {k = kc} {r = r} {es = es} {a = v} {os = os} {n = n}) σ k₀
    rec-own {ds′ = ds′} {pa = pa} {alg = alg} {es = es} {v = v} {n = n} e I@(rinv (layered fG kids) (w-bt {int}) nilS nodeS) inv C b =
      land-rec StepI.i-call inv C b (rec-words {ds′ = ds′} {pa = pa} {alg = alg} e) (rec-run ds′ pa alg I (see es) v n)
               (λ V iv ij → RC.rec-call fG I (fn-run e fG I) V iv ij (worded-of inv))
    {-# CATCHALL #-}
    rec-own {ds′ = ds′} {F = F} {pa = pa} {alg = alg} {es = es} {v = v} {n = n} e I inv C b =
      land-rec StepI.i-call inv C b (rec-words {ds′ = ds′} {F = F} {pa = pa} {alg = alg} e) (rec-run ds′ pa alg I (see es) v n)
               (λ V iv ij → rec-call-owed {ds′ = ds′} {F = F} {pa = pa} {alg = alg} e V iv ij (rec-run ds′ pa alg I (see es) v n))

    -- ★ (L1, R4b lent) THE LENT FOLD FUNCTION'S RUN: `FoldFun.FF.Gen.Run` at `own = false`, the tree's word the first
    -- argument (`argL`, `exL`), over the lent code's shape (`Form.FM.shapeG false`)
    FwG-of : ∀ {σ′} {κ : Key σ′} (q : (σ′ , κ) ∈ allK U) {Γ′} {ds′ : Defs Γ′} {F E X} {alg : Tm Γ′ E X (Bt int)} {tl own wE ps j fs}
           → FMU.ShapeT tl own wE ps ds′ F alg j fs → VFun ℕ
    FwG-of q S = Lowering.recWrap (univ ds f) NCTY (idx q) (just (FMU.Shape.o S ∷ FMU.Shape.g′ S ∷ [])) (FMU.Shape.o S)

    -- ★ (L1, R4c lent) THE LENT NODE FUNCTION'S RUN, by structural induction on the tree (`NodeRun.NR.Gen.Ind`)
    g-runB : ∀ {Γ′} {ds′ : Defs Γ′} {G E} {pa : SrcPath} {p : lentOn ≡ true}
               {alg : Tm Γ′ (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E) (LF∙ (shapeF (Kone ⊕f G)) (Bt int)) (Bt int)}
           → (fG : Flat G) (I : RecInv ds′ (Kone ⊕f G) alg) (j : ℕ) → StepsAtB ds′ pa {p} alg fG I j
           → FF0.Gen.GRun fG (ansB ds′ pa {p} alg I) false (nameR j)
    g-runB {ds′ = ds′} {pa = pa} {p = p} {alg = alg} fG I j nd =
      NDM.Gen.Ind.g-run fG (ansB ds′ pa {p} alg I) false (nameR j) nd

    -- ★ (L1, R4d lent) nil's code's run, lent: `NilRun.nil-runG` at R3's lent nil value (`CoreRun.nil-mtB`)
    z-runB : ∀ {Γ′} {ds′ : Defs Γ′} {G E} {pa : SrcPath} {p : lentOn ≡ true}
               {alg : Tm Γ′ (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E) (LF∙ (shapeF (Kone ⊕f G)) (Bt int)) (Bt int)}
           → (fG : Flat G) (I : RecInv ds′ (Kone ⊕f G) alg) (j : ℕ) → ∀ {tl fs}
           → (S : FMU.ShapeT tl false (wsz E) (wsz E ∷ upTo (wsz E)) ds′ (Kone ⊕f G) alg j fs)
           → FF0.Gen.ZRun fG (ansB ds′ pa {p} alg I) false (FMU.Shape.zc S) (FMU.Shape.zr S)
    z-runB {ds′ = ds′} {G} {E} {pa} {p} {alg} fG I j S = by (EXM.plainE (FMU.Shape.zS S)) refl
      where
        just-inj : ∀ {X : Set} {x y : X} → just x ≡ just y → x ≡ y
        just-inj refl = refl
        wN : MV E → _ → ℕ → MV (Bt int)
        wN e i n = RecOutW.w (rec-runB ds′ pa {p} alg I e (mmu {F = Kone ⊕f G} i (minl mone)) n)
        by : ∀ b → EXM.plainE (FMU.Shape.zS S) ≡ b → FF0.Gen.ZRun fG (ansB ds′ pa {p} alg I) false (FMU.Shape.zc S) (FMU.Shape.zr S)
        by true  q = NRM.nil-runG OM.lit-ok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) fG (ansB ds′ pa {p} alg I) false S q wN
                       (λ e i n → subst (λ z → Mt (σS []) z (Bt int) (wN e i n)) (just-inj (trans (sym (RecInv.nilS I)) (FMU.Shape.zN S)))
                                        (nil-mtB ds′ pa {p} alg I e i n))
                       (λ e i n → refl)
        by false q = z-runB-owed fG I j S q

    fn-atBT : ∀ {Γ′} {ds′ : Defs Γ′} {G E} {pa : SrcPath} {p : lentOn ≡ true}
               {alg : Tm Γ′ (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E) (LF∙ (shapeF (Kone ⊕f G)) (Bt int)) (Bt int)}
           → recOn (kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ≡ true → (fG : Flat G) (I : RecInv ds′ (Kone ⊕f G) alg)
           → (q : (bsig (just (μt (Kone ⊕f G) ⊗t E)) One (Bt int) , kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ∈ allK U) → ∀ {fs}
           → recForm false (idx q) (wsz E) (wsz E ∷ upTo (wsz E)) ds′ (Kone ⊕f G) (Bt int) alg ≡ just fs
           → ∀ {tl} → FMU.ShapeT tl false (wsz E) (wsz E ∷ upTo (wsz E)) ds′ (Kone ⊕f G) alg (idx q) fs → StepsAtB ds′ pa {p} alg fG I (idx q)
           → RCB.FnRunB ds′ fG pa {p} alg I (nameOf (idx q))
    fn-atBT {ds′ = ds′} {G} {E} {pa} {p} {alg} e fG I q {fs} r S nd frm₀ bl₀ cK st₀ e₀ m₀ as c xw wsE θ ev v n wv eg vvV vvE hm =
      FF0.Gen.Run.fnRun fG (ansB ds′ pa {p} alg I) false (nameOf (idx q)) (nameR (idx q)) (FwG-of q S) fF (wsz E)
        (FMU.Shape.aN S) (FMU.Shape.zr S) (FMU.Shape.zc S) FF0.argL (FF0.exL (FwG-of q S) (wsz E) (FMU.Shape.eP S)) (FMU.Shape.eE S)
        (cong (λ bs → MM.blockAt bs 0) (FMU.Shape.eB S)) (cong (λ bs → MM.blockAt bs 1) (FMU.Shape.eB S))
        (g-runB fG I (idx q) nd) (z-runB fG I (idx q) S)
        frm₀ bl₀ cK st₀ e₀ m₀ as c wsE xw θ ev v n wv eg (VW.vv-len vvE) vvV tt hm
      where
        fF : MM.findFn (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image) (e-fn (nameOf (idx q))) ≡ just (FwG-of q S)
        fF = subst (λ P → MM.findFn P (e-fn (nameOf (idx q))) ≡ just (FwG-of q S)) (sym (Once.LinCore.VCode.Apex.Instance.I.Pv-def Mach bw ds f k ro entry-frame entry-regs image))
               (OF.find-recB ds′ (Kone ⊕f G) p alg q e (trans r (cong just (FMU.Shape.efs S))))

    fn-atB : ∀ {Γ′} {ds′ : Defs Γ′} {G E} {pa : SrcPath} {p : lentOn ≡ true} {alg : Tm Γ′ (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E) (LF∙ (shapeF (Kone ⊕f G)) (Bt int)) (Bt int)}
           → recOn (kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ≡ true → (fG : Flat G) (I : RecInv ds′ (Kone ⊕f G) alg)
           → (q : (bsig (just (μt (Kone ⊕f G) ⊗t E)) One (Bt int) , kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ∈ allK U) → ∀ {fs} → (r : recForm false (idx q) (wsz E) (wsz E ∷ upTo (wsz E)) ds′ (Kone ⊕f G) (Bt int) alg ≡ just fs)
           → FMU.ShapeT Once.LinCore.CoreOpt.Recognise.Recursion.rets false (wsz E) (wsz E ∷ upTo (wsz E)) ds′ (Kone ⊕f G) alg (idx q) fs
           → RCB.FnRunB ds′ fG pa {p} alg I (nameOf (idx q))
    fn-atB e fG I q r S = fn-atBT e fG I q r S (node-atB e fG I q r S)

    -- (plan 0.159 height (b)) …and a pick's
    fn-atBP : ∀ {Γ′} {ds′ : Defs Γ′} {G E} {pa : SrcPath} {p : lentOn ≡ true} {alg : Tm Γ′ (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E) (LF∙ (shapeF (Kone ⊕f G)) (Bt int)) (Bt int)}
            → recOn (kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ≡ true → (fG : Flat G) (I : RecInv ds′ (Kone ⊕f G) alg)
            → (q : (bsig (just (μt (Kone ⊕f G) ⊗t E)) One (Bt int) , kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ∈ allK U) → ∀ {fs} → (r : recForm false (idx q) (wsz E) (wsz E ∷ upTo (wsz E)) ds′ (Kone ⊕f G) (Bt int) alg ≡ just fs)
            → FMU.ShapeT Once.LinCore.CoreOpt.Recognise.Recursion.pick false (wsz E) (wsz E ∷ upTo (wsz E)) ds′ (Kone ⊕f G) alg (idx q) fs
            → RCB.FnRunB ds′ fG pa {p} alg I (nameOf (idx q))
    fn-atBP e fG I q r S = fn-atBT e fG I q r S (node-atBP e fG I q r S)

    fn-byB : ∀ {Γ′} {ds′ : Defs Γ′} {G E} {pa : SrcPath} {p : lentOn ≡ true}
               {alg : Tm Γ′ (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E) (LF∙ (shapeF (Kone ⊕f G)) (Bt int)) (Bt int)}
           → recOn (kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ≡ true → (fG : Flat G) (I : RecInv ds′ (Kone ⊕f G) alg)
           → (q : (bsig (just (μt (Kone ⊕f G) ⊗t E)) One (Bt int) , kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ∈ allK U)
           → ∀ m → recForm false (idx q) (wsz E) (wsz E ∷ upTo (wsz E)) ds′ (Kone ⊕f G) (Bt int) alg ≡ m
           → RCB.FnRunB ds′ fG pa {p} alg I (nameOf (idx q))
    fn-byB e fG I q nothing   r = fn-lowB-owed e fG I q r
    fn-byB {ds′ = ds′} {G} {E} {pa} {p} {alg} e fG I q (just fs) r =
      byS (FMU.shapeG false (wsz E) (wsz E ∷ upTo (wsz E)) (idx q) ds′ (Kone ⊕f G) alg
             (gate-ofB {ds′ = ds′} {F = Kone ⊕f G} {pa = pa} {p = p} {alg = alg} e) r)
      where
        byS : FMU.ShapeG false (wsz E) (wsz E ∷ upTo (wsz E)) ds′ (Kone ⊕f G) alg (idx q) fs ⊎ FMU.ShapeT Once.LinCore.CoreOpt.Recognise.Recursion.pick false (wsz E) (wsz E ∷ upTo (wsz E)) ds′ (Kone ⊕f G) alg (idx q) fs
            → RCB.FnRunB ds′ fG pa {p} alg I (nameOf (idx q))
        byS (inj₁ S) = fn-atB e fG I q r S
        byS (inj₂ k) = fn-atBP e fG I q r k

    fn-runB : ∀ {Γ′} {ds′ : Defs Γ′} {G E} {pa : SrcPath} {p : lentOn ≡ true}
                {alg : Tm Γ′ (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E) (LF∙ (shapeF (Kone ⊕f G)) (Bt int)) (Bt int)}
            → recOn (kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ≡ true → (fG : Flat G) (I : RecInv ds′ (Kone ⊕f G) alg)
            → (q : (bsig (just (μt (Kone ⊕f G) ⊗t E)) One (Bt int) , kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ∈ allK U)
            → RCB.FnRunB ds′ fG pa {p} alg I (nameOf (idx q))
    fn-runB {ds′ = ds′} {G} {E} {pa} {p} {alg} e fG I q =
      fn-byB e fG I q (recForm false (idx q) (wsz E) (wsz E ∷ upTo (wsz E)) ds′ (Kone ⊕f G) (Bt int) alg) refl

    -- ★ (L1) a lent fold's: R3's lent run (`CoreRun.runB-at`), the machine's call (R4a lent, `CallB.rec-callB`) at an
    -- `Int` answer, else owed
    rec-lentI : ∀ {Γ′} {ds′ : Defs Γ′} {F E Es S U′ A} {pa : SrcPath} {p : lentOn ≡ true}
                  {alg : Tm Γ′ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A}
                  {kc : Codeᴵ ((μt F ⊗t E) ∷ Es ∣ A ∷ S) U′} {r : Ret U′ VR.T₀}
                  {es : Slots ((μt F ⊗t E) ∷ Es)} {a : MV One} {os : Stk S} {n σ h k₀}
              → recOn (kbfold {at = pa} ds′ F p alg) ≡ true → RecInv ds′ F alg
              → InvI (es ∥ a ∷ˢ os) r n h → In.CIn U (call (kbfold {at = pa} ds′ F p alg) ⨾ kc)
              → BR.BaseR (call (kbfold {at = pa} ds′ F p alg) ⨾ kc) r (es ∥ a ∷ˢ os) n σ k₀
              → BR.L.Land (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image) (StepI.i-call {κ = kbfold {at = pa} ds′ F p alg} {k = kc} {r = r} {es = es} {a = a} {os = os} {n = n}) σ k₀
    rec-lentI {ds′ = ds′} {pa = pa} {p = p} {alg = alg} {es = es} {a = a} {n = n} e I@(rinv (layered fG kids) (w-bt {int}) nilS nodeS) inv C b =
      land-rec {w = borrows p} StepI.i-call inv C b (rec-wordsB {ds′ = ds′} {pa = pa} {p = p} {alg = alg} e) (runB-at ds′ pa {p} alg I (see es) a n)
               (λ V iv ij → RCB.rec-callB fG I (fn-runB e fG I) V (pw-see wordAt es (proj₁ (proj₁ (InvI.i-wd inv)))))
    {-# CATCHALL #-}
    rec-lentI {ds′ = ds′} {F = F} {pa = pa} {p = p} {alg = alg} {es = es} {a = a} {n = n} e I inv C b =
      land-rec {w = borrows p} StepI.i-call inv C b (rec-wordsB {ds′ = ds′} {F = F} {pa = pa} {p = p} {alg = alg} e) (runB-at ds′ pa {p} alg I (see es) a n)
               (λ V iv ij → rec-lent-call-owed {ds′ = ds′} {F = F} {pa = pa} {p = p} {alg = alg} e V iv ij (runB-at ds′ pa {p} alg I (see es) a n))

    rec-lent : ∀ {Γ′} {ds′ : Defs Γ′} {F E Es S U′ A} {pa : SrcPath} {p : lentOn ≡ true}
                      {alg : Tm Γ′ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A}
                      {kc : Codeᴵ ((μt F ⊗t E) ∷ Es ∣ A ∷ S) U′} {r : Ret U′ VR.T₀}
                      {es : Slots ((μt F ⊗t E) ∷ Es)} {a : MV One} {os : Stk S} {n σ h k₀}
                  → recOn (kbfold {at = pa} ds′ F p alg) ≡ true
                  → InvI (es ∥ a ∷ˢ os) r n h → In.CIn U (call (kbfold {at = pa} ds′ F p alg) ⨾ kc)
                  → BR.BaseR (call (kbfold {at = pa} ds′ F p alg) ⨾ kc) r (es ∥ a ∷ˢ os) n σ k₀
                  → BR.L.Land (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image) (StepI.i-call {κ = kbfold {at = pa} ds′ F p alg} {k = kc} {r = r} {es = es} {a = a} {os = os} {n = n}) σ k₀
    rec-lent {ds′ = ds′} {F = F} {pa = pa} {p = p} {alg = alg} e inv C b =
      rec-lentI e (rec-inv ds′ F alg (proj₂ (rec-ofB {ds′ = ds′} {F = F} {pa = pa} {p = p} {alg = alg} e))) inv C b

    -- the recursion's: an owned fold's from R2–R4, a lent fold's owed whole; no other key is taken
    rec-lands : ∀ {σ′ : BSig} {Es S U′} {κ : Key σ′} {kc : Codeᴵ (top σ′ ⊳ Es ∣ cod σ′ ∷ S) U′} {r : Ret U′ VR.T₀}
                  {es : Slots (top σ′ ⊳ Es)} {a : MV (dom σ′)} {os : Stk S} {n σ h k₀}
              → recOn κ ≡ true → InvI (es ∥ a ∷ˢ os) r n h → In.CIn U (call κ ⨾ kc) → BR.BaseR (call κ ⨾ kc) r (es ∥ a ∷ˢ os) n σ k₀
              → BR.L.Land (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image) (StepI.i-call {κ = κ} {k = kc} {r = r} {es = es} {a = a} {os = os} {n = n}) σ k₀
    rec-lands {κ = kfold {at = pa} ds′ F alg} e inv C b =
      rec-own e (rec-inv ds′ F alg (proj₂ (rec-of {ds′ = ds′} {F = F} {pa = pa} {alg = alg} e))) inv C b
    rec-lands {κ = kbfold {at = pa} ds′ F p alg} e inv C b = rec-lent {ds′ = ds′} {F = F} {pa = pa} {p = p} {alg = alg} e inv C b
    rec-lands {κ = kbody1 _ _ _} () inv C b
    rec-lands {κ = kbodyω _ _ _} () inv C b
    rec-lands {κ = kobs _ _ _}   () inv C b
    rec-lands {κ = kcopy _}      () inv C b
    rec-lands {κ = kfree _}      () inv C b
    rec-lands {κ = ktr1 _ _ _}   () inv C b
    rec-lands {κ = ktrω _ _ _}   () inv C b
    rec-lands {κ = ktro _ _ _}   () inv C b
    rec-lands {κ = ktrc _ _}     () inv C b
    rec-lands {κ = ktrf _ _}     () inv C b

    -- (plan 0.159 arm 5 B2) a list write's call: what its key owes (`land-list`); no other key is taken
    -- ★★ (plan 0.159 arm 5 B2) a list write's key owes what `Sim.Base.ListArm.ListOwed` asks: where the cover reads it,
    -- the map's run (`Arm.ListMap.FnRunMap.fnRunMap`) at its call (`Sim.Step.ListCall.list-callO`), its name finding the
    -- in-place loop (`Arm.ListMap.Cover.CM.block-map`); elsewhere `list-owed`
    -- the covered map's landing (`Shape.ListMapLands.LL.list-cov`)
    list-cov : ∀ {Γ′} {ds′ : Defs Γ′} {E b₁ b₂} {pa : SrcPath}
                 {alg : Tm Γ′ E (LF∙ (Kone ⊕f (Kb b₁ ⊗f Idf)) (μt (Kone ⊕f (Kb b₂ ⊗f Idf)))) (μt (Kone ⊕f (Kb b₂ ⊗f Idf)))}
             → listOn (kfold {at = pa} ds′ (Kone ⊕f (Kb b₁ ⊗f Idf)) alg) ≡ true
             → (C : CMm.CovM ds′ alg) → EXM.plainE (Once.LinCore.VCode.Arm.ListMap.Cover.MapRead.h (CMm.CovM.R C)) ≡ true
             → LAM.ListOwed ds′ pa alg
    list-cov = Once.LinCore.VCode.Shape.ListMapLands.LL.list-cov Mach bw ds f k ro entry-frame entry-regs image (λ {s} {x} {y₀} → oV {s} {x} {y₀})

    list-owedV : ∀ {Γ′} {ds′ : Defs Γ′} {F A E} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ F A) A} (w : ListView F A)
               → listOn (kfold {at = pa} ds′ F alg) ≡ true → (CDm.covV ds′ w alg ≡ false → LAM.ListOwed ds′ pa alg) → LAM.ListOwed ds′ pa alg
    list-owedV {ds′ = ds′} {alg = alg} (isMap b₁ b₂) l k′ = byC (CMm.covM? ds′ alg) refl
      where
        byC : ∀ m → CMm.covM? ds′ alg ≡ m → LAM.ListOwed _ _ alg
        byC nothing  e = k′ (cong CDm.covOf e)
        byC (just C) e = byP (EXM.plainE (Once.LinCore.VCode.Arm.ListMap.Cover.MapRead.h (CMm.CovM.R C))) refl
          where
            byP : ∀ b → EXM.plainE (Once.LinCore.VCode.Arm.ListMap.Cover.MapRead.h (CMm.CovM.R C)) ≡ b → LAM.ListOwed _ _ alg
            byP true  q = list-cov l C q
            byP false q = k′ (trans (cong CDm.covOf e) q)
    list-owedV other l k′ = k′ refl

    list-owed-at : ∀ {Γ′} {ds′ : Defs Γ′} {F E A} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ F A) A}
                 → (bsig (just E) (μt F) A , kfold {at = pa} ds′ F alg) ∈ allK U → listOn (kfold {at = pa} ds′ F alg) ≡ true
                 → LAM.ListOwed ds′ pa alg
    list-owed-at {F = F} {A = A} p l = list-owedV (listView F A) l (list-owed p l)

    -- (plan 0.159 arm 6) the covered lent map's landing (`Shape.ListMapLands.LL.list-covB`); elsewhere `list-owedB`
    list-covB : ∀ {Γ′} {ds′ : Defs Γ′} {E b₁ b₂} {pa : SrcPath} {p : lentOn ≡ true}
                  {alg : Tm Γ′ (LF∙ (Kone ⊕f (Kb b₁ ⊗f Idf)) (μt (Kone ⊕f (Kb b₁ ⊗f Idf))) ⊗t E) (LF∙ (Kone ⊕f (Kb b₁ ⊗f Idf)) (μt (Kone ⊕f (Kb b₂ ⊗f Idf)))) (μt (Kone ⊕f (Kb b₂ ⊗f Idf)))}
              → listOn (kbfold {at = pa} ds′ (Kone ⊕f (Kb b₁ ⊗f Idf)) p alg) ≡ true
              → (C : CMB.CovMB ds′ alg) → EXM.plainE (Once.LinCore.VCode.Arm.ListMap.Cover.MapRead.h (CMB.CovMB.R C)) ≡ true
              → LAM.ListOwedW ds′ pa (borrows {Kone ⊕f (Kb b₁ ⊗f Idf)} {E} p) alg
    list-covB = Once.LinCore.VCode.Shape.ListMapLands.LL.list-covB Mach bw ds f k ro entry-frame entry-regs image (λ {s} {x} {y₀} → oV {s} {x} {y₀})

    list-owedVB : ∀ {Γ′} {ds′ : Defs Γ′} {F A E} {pa : SrcPath} {p : lentOn ≡ true} {alg : Tm Γ′ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A} (w : ListView F A)
                → listOn (kbfold {at = pa} ds′ F p alg) ≡ true → (CDm.covVB ds′ w alg ≡ false → LAM.ListOwedW ds′ pa (borrows p) alg)
                → LAM.ListOwedW ds′ pa (borrows p) alg
    list-owedVB {ds′ = ds′} {alg = alg} (isMap b₁ b₂) l k′ = byC (CMB.covMB? ds′ alg) refl
      where
        byC : ∀ m → CMB.covMB? ds′ alg ≡ m → LAM.ListOwedW _ _ _ alg
        byC nothing  e = k′ (cong CDm.covOfB e)
        byC (just C) e = byP (EXM.plainE (Once.LinCore.VCode.Arm.ListMap.Cover.MapRead.h (CMB.CovMB.R C))) refl
          where
            byP : ∀ b → EXM.plainE (Once.LinCore.VCode.Arm.ListMap.Cover.MapRead.h (CMB.CovMB.R C)) ≡ b → LAM.ListOwedW _ _ _ alg
            byP true  q = list-covB l C q
            byP false q = k′ (trans (cong CDm.covOfB e) q)
    list-owedVB other l k′ = k′ refl

    list-owed-atB : ∀ {Γ′} {ds′ : Defs Γ′} {F E A} {pa : SrcPath} {p : lentOn ≡ true} {alg : Tm Γ′ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A}
                  → (bsig (just (μt F ⊗t E)) One A , kbfold {at = pa} ds′ F p alg) ∈ allK U → listOn (kbfold {at = pa} ds′ F p alg) ≡ true
                  → LAM.ListOwedW ds′ pa (borrows p) alg
    list-owed-atB {F = F} {A = A} q l = list-owedVB (listView F A) l (list-owedB q l)

    list-lands : ∀ {σ′ : BSig} {Es S U′} {κ : Key σ′} {kc : Codeᴵ (top σ′ ⊳ Es ∣ cod σ′ ∷ S) U′} {r : Ret U′ VR.T₀}
                   {es : Slots (top σ′ ⊳ Es)} {a : MV (dom σ′)} {os : Stk S} {n σ h k₀}
               → listOn κ ≡ true → InvI (es ∥ a ∷ˢ os) r n h → In.CIn U (call κ ⨾ kc) → BR.BaseR (call κ ⨾ kc) r (es ∥ a ∷ˢ os) n σ k₀
               → BR.L.Land (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image) (StepI.i-call {κ = κ} {k = kc} {r = r} {es = es} {a = a} {os = os} {n = n}) σ k₀
    list-lands {κ = kfold {at = pa} ds′ F alg} l inv C b = LAM.land-list (list-owed-at (proj₁ C) l) StepI.i-call inv C b
    -- (plan 0.159 arm 6) a lent list write's: the covered lent map's landing, elsewhere what its key owes
    list-lands {κ = kbfold {at = pa} ds′ F p alg} l inv C b = LAM.land-list (list-owed-atB (proj₁ C) l) StepI.i-call inv C b
    list-lands {κ = kbody1 _ _ _} () inv C b
    list-lands {κ = kbodyω _ _ _} () inv C b
    list-lands {κ = kobs _ _ _}   () inv C b
    list-lands {κ = kcopy _}      () inv C b
    list-lands {κ = kfree _}      () inv C b
    list-lands {κ = ktr1 _ _ _}   () inv C b
    list-lands {κ = ktrω _ _ _}   () inv C b
    list-lands {κ = ktro _ _ _}   () inv C b
    list-lands {κ = ktrc _ _}     () inv C b
    list-lands {κ = ktrf _ _}     () inv C b

    by-key : Once.LinCore.VCode.Sim.Base.Assembly.BB.ArmLands (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst (Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image) wordOf ι (λ {s} {x} {y₀} {tp} {L} {L′} → o-op {s} {x} {y₀} {tp} {L} {L′}) (λ {s} {x} {tp} {L} {L′} → o-opend {s} {x} {tp} {L} {L′}) (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VCode.Apex.Instance.I.m₀ Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VCode.Apex.Instance.I.fP Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VCode.Apex.Instance.I.fL Mach bw ds f k ro entry-frame entry-regs image)
    by-key (rec-key e)     inv C b = rec-lands e inv C b
    by-key (store-key q)   inv C b = arm-lands-owed (store-key q) tt inv C b
    by-key (tree-key q)    inv C b = arm-lands-owed (tree-key q) tt inv C b
    by-key (copy-key q)    inv C b = arm-lands-owed (copy-key q) tt inv C b
    -- (list-drop owned) a list's free: the list free's land, never owed
    by-key (lfree-key t l) inv C b = Once.LinCore.VCode.Shape.ListFreeLands.LFLs.Lands.lfree-lands Mach bw ds f k ro entry-frame entry-regs image t l inv C b
    by-key (list-key l)    inv C b = list-lands l inv C b
    -- (the other tree walks B0) a walk's: what its key owes (the walk's B narrows it)
    by-key (walk-key w)    inv C b = Once.LinCore.VCode.Shape.WalkLands.WL.Lands.walk-lands Mach bw ds f k ro entry-frame entry-regs image (λ {s} {x} {y₀} → oV {s} {x} {y₀}) arm-lands-owed w inv C b

    -- (the narrowing) where every arm key is a rec key, a store map's or a tree's free is never called
    refute : ∀ {σ′ : BSig} {κ : Key σ′} (ak : ArmKey κ) → NonRec ak
           → Once.LinCore.VCode.Shape.NoArm.RecArm (fs-numerics Mach) (fs-ffi Mach) bw κ → ⊥
    refute ak nr (inj₁ na) = na ak
    refute ak nr (inj₂ (inj₁ r)) = nonrec-rec ak nr r
    refute ak nr (inj₂ (inj₂ l)) = nonrec-lf ak nr l

    by-keyR : Once.LinCore.VCode.Shape.NoArm.RecArms (fs-numerics Mach) (fs-ffi Mach) bw (Program.U ds f) → Once.LinCore.VCode.Sim.Base.Assembly.BB.ArmLands (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst (Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image) wordOf ι (λ {s} {x} {y₀} {tp} {L} {L′} → o-op {s} {x} {y₀} {tp} {L} {L′}) (λ {s} {x} {tp} {L} {L′} → o-opend {s} {x} {tp} {L} {L′}) (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VCode.Apex.Instance.I.m₀ Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VCode.Apex.Instance.I.fP Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VCode.Apex.Instance.I.fL Mach bw ds f k ro entry-frame entry-regs image)
    by-keyR ra (rec-key e)     inv C b = rec-lands e inv C b
    by-keyR ra (store-key q)   inv C b = ⊥-elim (refute (store-key q) tt (Data.List.Relation.Unary.All.lookup ra (proj₁ C)))
    by-keyR ra (tree-key q)    inv C b = ⊥-elim (refute (tree-key q) tt (Data.List.Relation.Unary.All.lookup ra (proj₁ C)))
    by-keyR ra (copy-key q)    inv C b = ⊥-elim (refute (copy-key q) tt (Data.List.Relation.Unary.All.lookup ra (proj₁ C)))
    by-keyR ra (lfree-key t l) inv C b = Once.LinCore.VCode.Shape.ListFreeLands.LFLs.Lands.lfree-lands Mach bw ds f k ro entry-frame entry-regs image t l inv C b
    by-keyR ra (list-key l)    inv C b = ⊥-elim (refute (list-key l) tt (Data.List.Relation.Unary.All.lookup ra (proj₁ C)))
    by-keyR ra (walk-key w)    inv C b = ⊥-elim (refute (walk-key w) tt (Data.List.Relation.Unary.All.lookup ra (proj₁ C)))

    byRec : Dec (Once.LinCore.VCode.Shape.NoArm.RecArms (fs-numerics Mach) (fs-ffi Mach) bw (Program.U ds f)) → Once.LinCore.VCode.Sim.Base.Assembly.BB.ArmLands (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst (Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image) wordOf ι (λ {s} {x} {y₀} {tp} {L} {L′} → o-op {s} {x} {y₀} {tp} {L} {L′}) (λ {s} {x} {tp} {L} {L′} → o-opend {s} {x} {tp} {L} {L′}) (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VCode.Apex.Instance.I.m₀ Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VCode.Apex.Instance.I.fP Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VCode.Apex.Instance.I.fL Mach bw ds f k ro entry-frame entry-regs image)
    -- (plan 0.159 arm 5 B2) where every arm key is a rec key or a list write's: those land, a store map's or a tree's
    -- free is never called
    store-list : ∀ {σ′ : BSig} {κ : Key σ′} {m} → verdictOf κ ≡ just (store-map m) → listOn κ ≡ true → ⊥
    store-list {κ = κ@(kfold _ _ _)} q l = gs q (∧-ll (genOf (verdictOf κ)) l)
      where
        ∧-ll : ∀ a {b} → a Data.Bool.Base.∧ b ≡ true → a ≡ true
        ∧-ll true  e = refl
        ∧-ll false ()
        gs : ∀ {v m} → v ≡ just (store-map m) → genOf v ≡ true → ⊥
        gs refl ()
    store-list {κ = κ@(kbfold _ _ _ _)} q l = gs q (∧-ll (genOf (verdictOf κ)) l)
      where
        ∧-ll : ∀ a {b} → a Data.Bool.Base.∧ b ≡ true → a ≡ true
        ∧-ll true  e = refl
        ∧-ll false ()
        gs : ∀ {v m} → v ≡ just (store-map m) → genOf v ≡ true → ⊥
        gs refl ()
    store-list {κ = kbody1 _ _ _} () l
    store-list {κ = kbodyω _ _ _} () l
    store-list {κ = kobs _ _ _}   () l
    store-list {κ = kcopy _}      () l
    store-list {κ = kfree _}      () l
    store-list {κ = ktr1 _ _ _}   () l
    store-list {κ = ktrω _ _ _}   () l
    store-list {κ = ktro _ _ _}   () l
    store-list {κ = ktrc _ _}     () l
    store-list {κ = ktrf _ _}     () l

    store-walk : ∀ {σ′ : BSig} {κ : Key σ′} {m} → verdictOf κ ≡ just (store-map m) → walkOn κ ≡ true → ⊥
    store-walk {κ = κ@(kfold _ _ _)} q l = gs q (∧-ll (genOf (verdictOf κ)) l)
      where
        ∧-ll : ∀ a {b} → a Data.Bool.Base.∧ b ≡ true → a ≡ true
        ∧-ll true  e = refl
        ∧-ll false ()
        gs : ∀ {v m} → v ≡ just (store-map m) → genOf v ≡ true → ⊥
        gs refl ()
    store-walk {κ = κ@(kbfold _ _ _ _)} q l = gs q (∧-ll (genOf (verdictOf κ)) l)
      where
        ∧-ll : ∀ a {b} → a Data.Bool.Base.∧ b ≡ true → a ≡ true
        ∧-ll true  e = refl
        ∧-ll false ()
        gs : ∀ {v m} → v ≡ just (store-map m) → genOf v ≡ true → ⊥
        gs refl ()
    store-walk {κ = kbody1 _ _ _} () l
    store-walk {κ = kbodyω _ _ _} () l
    store-walk {κ = kobs _ _ _}   () l
    store-walk {κ = kcopy _}      () l
    store-walk {κ = kfree _}      () l
    store-walk {κ = ktr1 _ _ _}   () l
    store-walk {κ = ktrω _ _ _}   () l
    store-walk {κ = ktro _ _ _}   () l
    store-walk {κ = ktrc _ _}     () l
    store-walk {κ = ktrf _ _}     () l

    store-free : ∀ {σ′ : BSig} {κ : Key σ′} {m} → verdictOf κ ≡ just (store-map m)
               → Once.LinCore.VCode.Shape.NoArm.treeOn (fs-numerics Mach) (fs-ffi Mach) bw κ ≡ true → ⊥
    store-free {κ = kfold _ _ _}   q ()
    store-free {κ = kbfold _ _ _ _} q ()
    store-free {κ = kbody1 _ _ _} () l
    store-free {κ = kbodyω _ _ _} () l
    store-free {κ = kobs _ _ _}   () l
    store-free {κ = kcopy _}      () l
    store-free {κ = kfree _}      () l
    store-free {κ = ktr1 _ _ _}   () l
    store-free {κ = ktrω _ _ _}   () l
    store-free {κ = ktro _ _ _}   () l
    store-free {κ = ktrc _ _}     () l
    store-free {κ = ktrf _ _}     () l

    by-keyL : Once.LinCore.VCode.Shape.NoArm.ListArms (fs-numerics Mach) (fs-ffi Mach) bw (Program.U ds f) → Once.LinCore.VCode.Sim.Base.Assembly.BB.ArmLands (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst (Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image) wordOf ι (λ {s} {x} {y₀} {tp} {L} {L′} → o-op {s} {x} {y₀} {tp} {L} {L′}) (λ {s} {x} {tp} {L} {L′} → o-opend {s} {x} {tp} {L} {L′}) (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VCode.Apex.Instance.I.m₀ Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VCode.Apex.Instance.I.fP Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VCode.Apex.Instance.I.fL Mach bw ds f k ro entry-frame entry-regs image)
    by-keyL la (rec-key e)   inv C b = rec-lands e inv C b
    by-keyL la (list-key l)  inv C b = list-lands l inv C b
    by-keyL la (walk-key w)  inv C b = Once.LinCore.VCode.Shape.WalkLands.WL.Lands.walk-lands Mach bw ds f k ro entry-frame entry-regs image (λ {s} {x} {y₀} → oV {s} {x} {y₀}) arm-lands-owed w inv C b
    by-keyL la (lfree-key t l) inv C b = Once.LinCore.VCode.Shape.ListFreeLands.LFLs.Lands.lfree-lands Mach bw ds f k ro entry-frame entry-regs image t l inv C b
    by-keyL la (store-key q) inv C b = by (Data.List.Relation.Unary.All.lookup la (proj₁ C))
      where
        by : Once.LinCore.VCode.Shape.NoArm.ListArm (fs-numerics Mach) (fs-ffi Mach) bw _ → _
        by (inj₁ ra) = ⊥-elim (refute (store-key q) tt ra)
        by (inj₂ l)  = ⊥-elim (store-list q l)
    by-keyL la (tree-key q)  inv C b = by (Data.List.Relation.Unary.All.lookup la (proj₁ C))
      where
        by : Once.LinCore.VCode.Shape.NoArm.ListArm (fs-numerics Mach) (fs-ffi Mach) bw _ → _
        by (inj₁ ra) = ⊥-elim (refute (tree-key q) tt ra)
        by (inj₂ ())
    by-keyL la (copy-key q)  inv C b = by (Data.List.Relation.Unary.All.lookup la (proj₁ C))
      where
        by : Once.LinCore.VCode.Shape.NoArm.ListArm (fs-numerics Mach) (fs-ffi Mach) bw _ → _
        by (inj₁ ra) = ⊥-elim (refute (copy-key q) tt ra)
        by (inj₂ ())

    -- (the other tree walks W7) …or a tree walk's: its call lands by `Shape.WalkLands`
    by-keyW : Once.LinCore.VCode.Shape.NoArm.WalkArms (fs-numerics Mach) (fs-ffi Mach) bw (Program.U ds f) → Once.LinCore.VCode.Sim.Base.Assembly.BB.ArmLands (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst (Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image) wordOf ι (λ {s} {x} {y₀} {tp} {L} {L′} → o-op {s} {x} {y₀} {tp} {L} {L′}) (λ {s} {x} {tp} {L} {L′} → o-opend {s} {x} {tp} {L} {L′}) (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VCode.Apex.Instance.I.m₀ Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VCode.Apex.Instance.I.fP Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VCode.Apex.Instance.I.fL Mach bw ds f k ro entry-frame entry-regs image)
    by-keyW wa (rec-key e)   inv C b = rec-lands e inv C b
    by-keyW wa (list-key l)  inv C b = list-lands l inv C b
    by-keyW wa (walk-key w)  inv C b = Once.LinCore.VCode.Shape.WalkLands.WL.Lands.walk-lands Mach bw ds f k ro entry-frame entry-regs image (λ {s} {x} {y₀} → oV {s} {x} {y₀}) arm-lands-owed w inv C b
    by-keyW wa (lfree-key t l) inv C b = Once.LinCore.VCode.Shape.ListFreeLands.LFLs.Lands.lfree-lands Mach bw ds f k ro entry-frame entry-regs image t l inv C b
    by-keyW wa (store-key q) inv C b = by (Data.List.Relation.Unary.All.lookup wa (proj₁ C))
      where
        by : Once.LinCore.VCode.Shape.NoArm.WalkArm (fs-numerics Mach) (fs-ffi Mach) bw _ → _
        by (inj₁ (inj₁ ra)) = ⊥-elim (refute (store-key q) tt ra)
        by (inj₁ (inj₂ l))  = ⊥-elim (store-list q l)
        by (inj₂ (inj₁ w))  = ⊥-elim (store-walk q w)
        by (inj₂ (inj₂ fo)) = ⊥-elim (store-free q fo)
    by-keyW wa (tree-key q)  inv C b =
      Once.LinCore.VCode.Shape.FreeLands.FLs.Lands.free-lands Mach bw ds f k ro entry-frame entry-regs image arm-lands-owed q inv C b
    by-keyW wa (copy-key q)  inv C b =
      Once.LinCore.VCode.Shape.CopyLands.CLs.Lands.copy-lands Mach bw ds f k ro entry-frame entry-regs image (λ {s} {x} {y₀} → oV {s} {x} {y₀})
        arm-lands-owed q inv C b

    byWalk : Dec (Once.LinCore.VCode.Shape.NoArm.WalkArms (fs-numerics Mach) (fs-ffi Mach) bw (Program.U ds f)) → Once.LinCore.VCode.Sim.Base.Assembly.BB.ArmLands (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst (Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image) wordOf ι (λ {s} {x} {y₀} {tp} {L} {L′} → o-op {s} {x} {y₀} {tp} {L} {L′}) (λ {s} {x} {tp} {L} {L′} → o-opend {s} {x} {tp} {L} {L′}) (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VCode.Apex.Instance.I.m₀ Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VCode.Apex.Instance.I.fP Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VCode.Apex.Instance.I.fL Mach bw ds f k ro entry-frame entry-regs image)
    byWalk (yes wa) = by-keyW wa
    byWalk (no _)   = by-key

    byList : Dec (Once.LinCore.VCode.Shape.NoArm.ListArms (fs-numerics Mach) (fs-ffi Mach) bw (Program.U ds f)) → Once.LinCore.VCode.Sim.Base.Assembly.BB.ArmLands (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst (Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image) wordOf ι (λ {s} {x} {y₀} {tp} {L} {L′} → o-op {s} {x} {y₀} {tp} {L} {L′}) (λ {s} {x} {tp} {L} {L′} → o-opend {s} {x} {tp} {L} {L′}) (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VCode.Apex.Instance.I.m₀ Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VCode.Apex.Instance.I.fP Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VCode.Apex.Instance.I.fL Mach bw ds f k ro entry-frame entry-regs image)
    byList (yes la) = by-keyL la
    byList (no _)   = byWalk (Once.LinCore.VCode.Shape.NoArm.walkArms? (fs-numerics Mach) (fs-ffi Mach) bw (Program.U ds f))

    byRec (yes ra) = by-keyR ra
    byRec (no _)   = byList (Once.LinCore.VCode.Shape.NoArm.listArms? (fs-numerics Mach) (fs-ffi Mach) bw (Program.U ds f))

    -- (the narrowing) with no arm key, a call of one is never made: its key is the universe's (`CIn`)
    byArm : Dec (Once.LinCore.VCode.Shape.NoArm.NoArm (fs-numerics Mach) (fs-ffi Mach) bw (Program.U ds f)) → Once.LinCore.VCode.Sim.Base.Assembly.BB.ArmLands (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst (Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image) wordOf ι (λ {s} {x} {y₀} {tp} {L} {L′} → o-op {s} {x} {y₀} {tp} {L} {L′}) (λ {s} {x} {tp} {L} {L′} → o-opend {s} {x} {tp} {L} {L′}) (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VCode.Apex.Instance.I.m₀ Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VCode.Apex.Instance.I.fP Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VCode.Apex.Instance.I.fL Mach bw ds f k ro entry-frame entry-regs image)
    byArm (yes na) a _ c _ = ⊥-elim (Once.LinCore.VCode.Shape.NoArm.no-arm (fs-numerics Mach) (fs-ffi Mach) bw {Program.U ds f} na (proj₁ c) a)
    byArm (no ¬na) = byRec (Once.LinCore.VCode.Shape.NoArm.recArms? (fs-numerics Mach) (fs-ffi Mach) bw (Program.U ds f))

  -- ★ the calls of arm keys land: proved for a program with none (list-sum), the recursion's from R2–R4, owed for
  -- the others
  arm-lands : Once.LinCore.VCode.Sim.Base.Assembly.BB.ArmLands (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst (Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image) wordOf ι (λ {s} {x} {y₀} {tp} {L} {L′} → o-op {s} {x} {y₀} {tp} {L} {L′}) (λ {s} {x} {tp} {L} {L′} → o-opend {s} {x} {tp} {L} {L′}) (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VCode.Apex.Instance.I.m₀ Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VCode.Apex.Instance.I.fP Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VCode.Apex.Instance.I.fL Mach bw ds f k ro entry-frame entry-regs image)
  arm-lands = byArm (Once.LinCore.VCode.Shape.NoArm.noArm? (fs-numerics Mach) (fs-ffi Mach) bw (Program.U ds f))
