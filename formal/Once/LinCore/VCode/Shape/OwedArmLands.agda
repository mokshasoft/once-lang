-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Shape.OwedArmLands — plan 0.159 (P2–P11): ★ WHAT THE LOOPS NOT YET PROVED OWE THE LOWERING'S
-- SIMULATION, as one postulate — for the programs that have such a key (`Shape.NoArm.noArm?`; list-sum has none).
--
-- A call of a key whose block is its own loop (`VCode.Sim.Base.WhichCall.ArmKey`: a store map, a tree's walk) lands
-- (`VCode.Sim.Base.Assembly.BB.ArmLands`), at the apex's instance (`VCode.Apex.Instance`): the lowering's program and
-- sizing, never an arbitrary one. Each shape's proof (one invariant per walk) discharges its keys; the module goes with
-- the last, before the branch lands on master.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Bool.Base using (true)
open import Data.Unit.Base using (tt)
import Data.Nat
open import Data.List.Base using ([]; _∷_)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
open import Once.IR.Semantics.Trace using (Interp)
open import Once.LinCore.Core.FlatTypes using (Base; int)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi)
open import Once.CCC.Machine.SMCore using (LocState; Registers; AbstractTrace; RegOps)
open import Once.CCC.Machine.Flat using (module FlatMachine)

module Once.LinCore.VCode.Shape.OwedArmLands (Mach : FrameSemantics) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax (fs-numerics Mach) using (One; Defs; LTm; Sig; sdom; scod; ⌜_⌝; toF; Tm; LF∙; μt; lcata; owns; _⊗t_; shapeF; lentOn; Bt; Kone; _⊕f_)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Image.Machine (fs-numerics Mach) bw using (Codeᴵ; _⨾_; call; Key; BSig; _⊳_; kbody1; kbodyω; kfold; kbfold; kobs; kcopy; kfree; ktr1; ktrω; ktro; ktrc; ktrf; bsig)
open import Once.LinCore.Lower (fs-numerics Mach) bw using (nameOf; idx)
open import Data.Maybe.Base using (just)
open BSig using (top; dom; cod)
open import Once.LinCore.Image.Run (fs-numerics Mach) (fs-ffi Mach) bw using (Ret; StepI)
open import Once.LinCore.Image.Configurations (fs-numerics Mach) bw using (_∣_; _∥_; Slots; Stk; _∷ˢ_; see)
open import Once.LinCore.Image.HoldsImage (fs-numerics Mach) (fs-ffi Mach) bw using (InvI; InvH)
open import Once.LinCore.VCode.Sim.TopOperandOwned (fs-numerics Mach) (fs-ffi Mach) bw using (Inj)
open import Once.LinCore.Image.PlainRuns (fs-numerics Mach) (fs-ffi Mach) bw using (Plain)
open import Once.LinCore.VCode.Syntax (fs-numerics Mach) using (module Machine; module Step)
open import Once.LinCore.VCode.Compile.Lower (fs-numerics Mach) bw using (recOn)
open import Once.LinCore.VCode.Sim.Base.WhichCall (fs-numerics Mach) (fs-ffi Mach) bw using (ArmKey; store-key; tree-key; rec-key; NonRec)
open import Once.LinCore.VCode.Arm.Recursion.Step (fs-numerics Mach) (fs-ffi Mach) bw using (RecOut; module RecOut)
open import Once.LinCore.VCode.Arm.Recursion.Words (fs-numerics Mach) (fs-ffi Mach) bw using (rec-words; rec-of)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun (fs-numerics Mach) (fs-ffi Mach) bw using (rec-run; rec-inv; RecInv; rinv; layered; w-bt; Flat)
import Once.LinCore.VCode.Arm.Recursion.Call
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Base.Relation
import Once.LinCore.VCode.Sim.Base.Recursion
import Once.LinCore.VCode.Trace.Residue
open import Once.LinCore.Core.Meaning (fs-numerics Mach) (fs-ffi Mach) using (opF)
open import Once.LinCore.Image.Universe (fs-numerics Mach) bw using (module Univ; module Program; module In; allK)
open import Once.LinCore.Core.Values (fs-numerics Mach) bw using (MV; mvF)
open import Once.LinCore.Events.Semantics (fs-numerics Mach) (fs-ffi Mach) bw using (er; OpPath; halted; Run; gives; cnt; ios)
open import Once.LinCore.Events.Total (fs-numerics Mach) (fs-ffi Mach) bw using (WTr)
open import Once.LinCore.Machine.OpStep (fs-numerics Mach) (fs-ffi Mach) bw using (module Agree; evsOf)
open import Once.LinCore.Machine.Literals Mach bw using (ldConst; wordOf)
import Once.LinCore.Events.BudgetSound
import Once.LinCore.VCode.Sim.Base.Assembly
import Once.LinCore.VCode.Apex.Instance
import Once.LinCore.VCode.Shape.NoArm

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
    module VR = Once.LinCore.VCode.Sim.Relation.R (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst (Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image) wordOf
    module BR = Once.LinCore.VCode.Sim.Base.Relation.BR (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst (Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image) wordOf
    module MM = Machine {Mach} {ℕ} Data.Nat._≟_ ldConst (Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image)
    module SM = Step {Mach} {ℕ} Data.Nat._≟_ ldConst
    module TR = Once.LinCore.VCode.Trace.Residue.VR (fs-numerics Mach) {Mach} ldConst (Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image)
    U = Program.U ds f
    module RC = Once.LinCore.VCode.Arm.Recursion.Call.RC (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst (Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image) wordOf (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image)

  -- ★★ what the loops not yet proved owe: a call of an arm key other than the recursion's lands
  postulate
    arm-lands-owed : ∀ {σ′ : BSig} {Es S U′} {κ : Key σ′} {kc : Codeᴵ (top σ′ ⊳ Es ∣ cod σ′ ∷ S) U′} {r : Ret U′ VR.T₀}
                       {es : Slots (top σ′ ⊳ Es)} {a : MV (dom σ′)} {os : Stk S} {n σ h k₀}
                   → (ak : ArmKey κ) → NonRec ak → InvI (es ∥ a ∷ˢ os) r n h → In.CIn U (call κ ⨾ kc) → BR.BaseR (call κ ⨾ kc) r (es ∥ a ∷ˢ os) n σ k₀
                   → BR.L.Land (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image) (StepI.i-call {κ = κ} {k = kc} {r = r} {es = es} {a = a} {os = os} {n = n}) σ k₀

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
    -- (R4b/R4c) an `Int` answer's: the fold function's machine run
    fn-run-owed : ∀ {Γ′} {ds′ : Defs Γ′} {G E} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (Bt int)) (Bt int)}
                → recOn (kfold {at = pa} ds′ (Kone ⊕f G) alg) ≡ true → (fG : Flat G) (I : RecInv ds′ (Kone ⊕f G) alg)
                → (p : (bsig (just E) (μt (Kone ⊕f G)) (Bt int) , kfold {at = pa} ds′ (Kone ⊕f G) alg) ∈ allK U)
                → RC.FnRun ds′ fG pa alg I (nameOf (idx p))
    rec-lent-owed : ∀ {Γ′} {ds′ : Defs Γ′} {F E Es S U′ A} {pa : SrcPath} {p : lentOn ≡ true}
                      {alg : Tm Γ′ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A}
                      {kc : Codeᴵ ((μt F ⊗t E) ∷ Es ∣ A ∷ S) U′} {r : Ret U′ VR.T₀}
                      {es : Slots ((μt F ⊗t E) ∷ Es)} {a : MV One} {os : Stk S} {n σ h k₀}
                  → recOn (kbfold {at = pa} ds′ F p alg) ≡ true
                  → InvI (es ∥ a ∷ˢ os) r n h → In.CIn U (call (kbfold {at = pa} ds′ F p alg) ⨾ kc)
                  → BR.BaseR (call (kbfold {at = pa} ds′ F p alg) ⨾ kc) r (es ∥ a ∷ˢ os) n σ k₀
                  → BR.L.Land (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image) (StepI.i-call {κ = kbfold {at = pa} ds′ F p alg} {k = kc} {r = r} {es = es} {a = a} {os = os} {n = n}) σ k₀

  private
    open Once.LinCore.VCode.Sim.Base.Recursion.SR (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst (Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image) wordOf (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image) using (land-rec)

    -- an owned fold's: R3's run, the machine's call (R4a) at an `Int` answer, else owed
    rec-own : ∀ {Γ′} {ds′ : Defs Γ′} {F E Es S U′ A} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ F A) A}
                {kc : Codeᴵ (E ∷ Es ∣ A ∷ S) U′} {r : Ret U′ VR.T₀}
                {es : Slots (E ∷ Es)} {v : MV (μt F)} {os : Stk S} {n σ h k₀}
            → recOn (kfold {at = pa} ds′ F alg) ≡ true → RecInv ds′ F alg
            → InvI (es ∥ v ∷ˢ os) r n h → In.CIn U (call (kfold {at = pa} ds′ F alg) ⨾ kc)
            → BR.BaseR (call (kfold {at = pa} ds′ F alg) ⨾ kc) r (es ∥ v ∷ˢ os) n σ k₀
            → BR.L.Land (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image) (StepI.i-call {κ = kfold {at = pa} ds′ F alg} {k = kc} {r = r} {es = es} {a = v} {os = os} {n = n}) σ k₀
    rec-own {ds′ = ds′} {pa = pa} {alg = alg} {es = es} {v = v} {n = n} e I@(rinv (layered fG kids) (w-bt {int}) nilS nodeS) inv C b =
      land-rec StepI.i-call inv C b (rec-words {ds′ = ds′} {pa = pa} {alg = alg} e) (rec-run ds′ pa alg I (see es) v n)
               (λ V iv ij → RC.rec-call fG I (fn-run-owed e fG I) V iv ij)
    {-# CATCHALL #-}
    rec-own {ds′ = ds′} {F = F} {pa = pa} {alg = alg} {es = es} {v = v} {n = n} e I inv C b =
      land-rec StepI.i-call inv C b (rec-words {ds′ = ds′} {F = F} {pa = pa} {alg = alg} e) (rec-run ds′ pa alg I (see es) v n)
               (λ V iv ij → rec-call-owed {ds′ = ds′} {F = F} {pa = pa} {alg = alg} e V iv ij (rec-run ds′ pa alg I (see es) v n))

    -- the recursion's: an owned fold's from R2–R4, a lent fold's owed whole; no other key is taken
    rec-lands : ∀ {σ′ : BSig} {Es S U′} {κ : Key σ′} {kc : Codeᴵ (top σ′ ⊳ Es ∣ cod σ′ ∷ S) U′} {r : Ret U′ VR.T₀}
                  {es : Slots (top σ′ ⊳ Es)} {a : MV (dom σ′)} {os : Stk S} {n σ h k₀}
              → recOn κ ≡ true → InvI (es ∥ a ∷ˢ os) r n h → In.CIn U (call κ ⨾ kc) → BR.BaseR (call κ ⨾ kc) r (es ∥ a ∷ˢ os) n σ k₀
              → BR.L.Land (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image) (StepI.i-call {κ = κ} {k = kc} {r = r} {es = es} {a = a} {os = os} {n = n}) σ k₀
    rec-lands {κ = kfold {at = pa} ds′ F alg} e inv C b =
      rec-own e (rec-inv ds′ F alg (proj₂ (rec-of {ds′ = ds′} {F = F} {pa = pa} {alg = alg} e))) inv C b
    rec-lands {κ = kbfold {at = pa} ds′ F p alg} e inv C b = rec-lent-owed {ds′ = ds′} {F = F} {pa = pa} {p = p} {alg = alg} e inv C b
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

    by-key : Once.LinCore.VCode.Sim.Base.Assembly.BB.ArmLands (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst (Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image) wordOf ι (λ {s} {x} {y₀} {tp} {L} {L′} → o-op {s} {x} {y₀} {tp} {L} {L′}) (λ {s} {x} {tp} {L} {L′} → o-opend {s} {x} {tp} {L} {L′}) (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VCode.Apex.Instance.I.m₀ Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VCode.Apex.Instance.I.fP Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VCode.Apex.Instance.I.fL Mach bw ds f k ro entry-frame entry-regs image)
    by-key (rec-key e)     inv C b = rec-lands e inv C b
    by-key (store-key q)   inv C b = arm-lands-owed (store-key q) tt inv C b
    by-key (tree-key q)    inv C b = arm-lands-owed (tree-key q) tt inv C b

    -- (the narrowing) with no arm key, a call of one is never made: its key is the universe's (`CIn`)
    byArm : Dec (Once.LinCore.VCode.Shape.NoArm.NoArm (fs-numerics Mach) (fs-ffi Mach) bw (Program.U ds f)) → Once.LinCore.VCode.Sim.Base.Assembly.BB.ArmLands (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst (Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image) wordOf ι (λ {s} {x} {y₀} {tp} {L} {L′} → o-op {s} {x} {y₀} {tp} {L} {L′}) (λ {s} {x} {tp} {L} {L′} → o-opend {s} {x} {tp} {L} {L′}) (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VCode.Apex.Instance.I.m₀ Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VCode.Apex.Instance.I.fP Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VCode.Apex.Instance.I.fL Mach bw ds f k ro entry-frame entry-regs image)
    byArm (yes na) a _ c _ = ⊥-elim (Once.LinCore.VCode.Shape.NoArm.no-arm (fs-numerics Mach) (fs-ffi Mach) bw {Program.U ds f} na (proj₁ c) a)
    byArm (no ¬na) = by-key

  -- ★ the calls of arm keys land: proved for a program with none (list-sum), the recursion's from R2–R4, owed for
  -- the others
  arm-lands : Once.LinCore.VCode.Sim.Base.Assembly.BB.ArmLands (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst (Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image) wordOf ι (λ {s} {x} {y₀} {tp} {L} {L′} → o-op {s} {x} {y₀} {tp} {L} {L′}) (λ {s} {x} {tp} {L} {L′} → o-opend {s} {x} {tp} {L} {L′}) (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VCode.Apex.Instance.I.m₀ Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VCode.Apex.Instance.I.fP Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VCode.Apex.Instance.I.fL Mach bw ds f k ro entry-frame entry-regs image)
  arm-lands = byArm (Once.LinCore.VCode.Shape.NoArm.noArm? (fs-numerics Mach) (fs-ffi Mach) bw (Program.U ds f))
