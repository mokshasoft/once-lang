-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Shape.WalkLands — plan 0.159, the other tree walks W6: ★ A TREE WALK'S CALL LANDS AS THE TREE
-- RECURSION'S, at the apex's instance (`VCode.Apex.Instance`). A walk's key (`Compile.Lower.walkOn`) whose algebra the
-- recursion's reader reads (`Recognise.Recursion.recursion?`) at an `Int` answer lands by `Sim.Base.Recursion.land-rec`:
-- its answer words (`Arm.Recursion.Words.width-cnt`), the core's run R3's (`CoreRun.rec-run`, `runB-at`), the machine's
-- call R4a's (`Call.rec-call`, `CallB.rec-callB`) over the walk function's run at its name (`walk-fn-owed`,
-- `walk-fn-owedB`, owed until the walk's loop is proved). Elsewhere the caller's `owed` (`Shape.OwedArmLands`'s
-- `arm-lands-owed`). (Its own module: `Shape.OwedArmLands` is past the module time cap.)
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Bool.Base using (true)
open import Data.Unit.Base using (tt)
open import Data.Maybe.Base using (just; nothing)
open import Data.List.Base using (_∷_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Once.LinCore.Core.FlatTypes using (Base; int)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi)
open import Once.CCC.Machine.SMCore using (Registers; AbstractTrace; RegOps)
open import Once.SourcePath using (SrcPath)

module Once.LinCore.VCode.Shape.WalkLands (Mach : FrameSemantics) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax (fs-numerics Mach) using (One; Defs; LTm; Tm; LF∙; μt; borrows; _⊗t_; shapeF; lentOn; Bt; Kone; _⊕f_)
open import Once.LinCore.Image.Machine (fs-numerics Mach) bw using (Codeᴵ; _⨾_; call; Key; BSig; _⊳_; kbody1; kbodyω; kfold; kbfold; kobs; kcopy; kfree; ktr1; ktrω; ktro; ktrc; ktrf; bsig)
open import Once.LinCore.Lower (fs-numerics Mach) bw using (nameOf; idx)
open BSig using (top; dom; cod)
open import Once.LinCore.Image.Run (fs-numerics Mach) (fs-ffi Mach) bw using (Ret; StepI)
open import Once.LinCore.Image.Configurations (fs-numerics Mach) bw using (_∣_; _∥_; Slots; Stk; _∷ˢ_; see)
open import Once.LinCore.Image.HoldsImage (fs-numerics Mach) (fs-ffi Mach) bw using (InvI; module InvI)
open import Once.LinCore.VCode.Compile.Lower (fs-numerics Mach) bw using (walkOn)
open import Once.LinCore.VCode.Sim.Base.WhichCall (fs-numerics Mach) (fs-ffi Mach) bw using (ArmKey; walk-key; NonRec)
open import Once.LinCore.VCode.Arm.Recursion.Words (fs-numerics Mach) (fs-ffi Mach) bw using (width-cnt; recursion-width)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun (fs-numerics Mach) (fs-ffi Mach) bw using (rec-run; runB-at; rec-inv; RecInv; rinv; layered; w-bt; Flat)
open import Once.LinCore.CoreOpt.Recognise.Recursion (fs-numerics Mach) using (Recursion; recursion?)
open import Once.LinCore.Image.Pointwise (fs-numerics Mach) (fs-ffi Mach) bw using (pw-see)
open import Once.LinCore.Image.Worded (fs-numerics Mach) (fs-ffi Mach) bw using (wordAt)
open import Once.LinCore.VCode.Arm.Recursion.Worded (fs-numerics Mach) (fs-ffi Mach) bw using (Worded)
open import Once.LinCore.Image.Universe (fs-numerics Mach) bw using (module Program; module In; allK)
open import Once.LinCore.Core.Values (fs-numerics Mach) bw using (MV)
open import Once.LinCore.Events.Semantics (fs-numerics Mach) (fs-ffi Mach) bw using (cnt)
open import Once.LinCore.Machine.Literals Mach bw using (ldConst; wordOf)
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Base.Relation
import Once.LinCore.VCode.Sim.Base.Recursion
import Once.LinCore.VCode.Arm.Recursion.Call
import Once.LinCore.VCode.Arm.Recursion.CallB
import Once.LinCore.VCode.Apex.Instance

module WL {Γ} (ds : Defs Γ) (f : LTm Γ One One) (k : ℕ) (ro : RegOps)
          (entry-frame : FrameSemantics.Frame Mach) (entry-regs : Registers Mach) (image : AbstractTrace) where
  private
    U = Program.U ds f
    module VR = Once.LinCore.VCode.Sim.Relation.R (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst (Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image) wordOf
    module BR = Once.LinCore.VCode.Sim.Base.Relation.BR (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst (Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image) wordOf
    module RC = Once.LinCore.VCode.Arm.Recursion.Call.RC (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst (Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image) wordOf (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image)
    module RCB = Once.LinCore.VCode.Arm.Recursion.CallB.RCB (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst (Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image) wordOf (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image)
    open Once.LinCore.VCode.Sim.Base.Recursion.SR (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst (Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image) wordOf (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image) using (land-rec)

    -- a tree a configuration holds is worded (`Shape.OwedArmLands`'s `worded-of`)
    worded-of : ∀ {Es S U′ A} {es : Slots Es} {v : MV A} {os : Stk S} {r : Ret U′ VR.T₀} {n h}
              → InvI (es ∥ v ∷ˢ os) r n h → Worded v
    worded-of inv = proj₁ (proj₂ (proj₁ (InvI.i-wd inv)))

  -- what lands a walk the recursion's reader does not read: the caller's
  Owed : Set
  Owed = ∀ {σ′ : BSig} {Es S U′} {κ : Key σ′} {kc : Codeᴵ (top σ′ ⊳ Es ∣ cod σ′ ∷ S) U′} {r : Ret U′ VR.T₀}
           {es : Slots (top σ′ ⊳ Es)} {a : MV (dom σ′)} {os : Stk S} {n σ h k₀}
         → (ak : ArmKey κ) → NonRec ak → InvI (es ∥ a ∷ˢ os) r n h → In.CIn U (call κ ⨾ kc) → BR.BaseR (call κ ⨾ kc) r (es ∥ a ∷ˢ os) n σ k₀
         → BR.L.Land (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image) (StepI.i-call {κ = κ} {k = kc} {r = r} {es = es} {a = a} {os = os} {n = n}) σ k₀

  module Lands (arm-lands-owed : Owed) where
    -- ★★ (W6) the walk function's run at its name, the recursion's contract (`Call.FnRun`, `CallB.FnRunB`): owed until the
    -- walk's loop is proved
    postulate
      walk-fn-owed : ∀ {Γ′} {ds′ : Defs Γ′} {G E} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (Bt int)) (Bt int)}
                   → walkOn (kfold {at = pa} ds′ (Kone ⊕f G) alg) ≡ true → (fG : Flat G) (I : RecInv ds′ (Kone ⊕f G) alg)
                   → (q : (bsig (just E) (μt (Kone ⊕f G)) (Bt int) , kfold {at = pa} ds′ (Kone ⊕f G) alg) ∈ allK U)
                   → RC.FnRun ds′ fG pa alg I (nameOf (idx q))
      walk-fn-owedB : ∀ {Γ′} {ds′ : Defs Γ′} {G E} {pa : SrcPath} {p : lentOn ≡ true}
                        {alg : Tm Γ′ (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E) (LF∙ (shapeF (Kone ⊕f G)) (Bt int)) (Bt int)}
                    → walkOn (kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ≡ true → (fG : Flat G) (I : RecInv ds′ (Kone ⊕f G) alg)
                    → (q : (bsig (just (μt (Kone ⊕f G) ⊗t E)) One (Bt int) , kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ∈ allK U)
                    → RCB.FnRunB ds′ fG pa {p} alg I (nameOf (idx q))

    -- a fold the recogniser read as a recursion: its answer holds no cell
    walk-words : ∀ {Γ′} {ds′ : Defs Γ′} {F E X A} {alg : Tm Γ′ E X A} {rc : Recursion} → recursion? ds′ F alg ≡ just rc
               → ∀ (w : MV A) i → cnt w i ≡ 0
    walk-words {ds′ = ds′} {F = F} {A = A} {alg = alg} er = width-cnt A (proj₂ (recursion-width ds′ F alg er))

    walk-own : ∀ {Γ′} {ds′ : Defs Γ′} {F E Es S U′ A} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ F A) A}
                 {kc : Codeᴵ (E ∷ Es ∣ A ∷ S) U′} {r : Ret U′ VR.T₀}
                 {es : Slots (E ∷ Es)} {v : MV (μt F)} {os : Stk S} {n σ h k₀}
             → walkOn (kfold {at = pa} ds′ F alg) ≡ true → (∀ (w : MV A) i → cnt w i ≡ 0) → RecInv ds′ F alg
             → InvI (es ∥ v ∷ˢ os) r n h → In.CIn U (call (kfold {at = pa} ds′ F alg) ⨾ kc)
             → BR.BaseR (call (kfold {at = pa} ds′ F alg) ⨾ kc) r (es ∥ v ∷ˢ os) n σ k₀
             → BR.L.Land (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image) (StepI.i-call {κ = kfold {at = pa} ds′ F alg} {k = kc} {r = r} {es = es} {a = v} {os = os} {n = n}) σ k₀
    walk-own {ds′ = ds′} {pa = pa} {alg = alg} {es = es} {v = v} {n = n} w er I@(rinv (layered fG kids) (w-bt {int}) nilS nodeS) inv C b =
      land-rec StepI.i-call inv C b er (rec-run ds′ pa alg I (see es) v n)
               (λ V iv ij → RC.rec-call fG I (walk-fn-owed w fG I) V iv ij (worded-of inv))
    {-# CATCHALL #-}
    walk-own w er I inv C b = arm-lands-owed (walk-key w) tt inv C b

    walk-ownR : ∀ {Γ′} {ds′ : Defs Γ′} {F E Es S U′ A} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ F A) A}
                  {kc : Codeᴵ (E ∷ Es ∣ A ∷ S) U′} {r : Ret U′ VR.T₀}
                  {es : Slots (E ∷ Es)} {v : MV (μt F)} {os : Stk S} {n σ h k₀}
              → walkOn (kfold {at = pa} ds′ F alg) ≡ true → ∀ m → recursion? ds′ F alg ≡ m
              → InvI (es ∥ v ∷ˢ os) r n h → In.CIn U (call (kfold {at = pa} ds′ F alg) ⨾ kc)
              → BR.BaseR (call (kfold {at = pa} ds′ F alg) ⨾ kc) r (es ∥ v ∷ˢ os) n σ k₀
              → BR.L.Land (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image) (StepI.i-call {κ = kfold {at = pa} ds′ F alg} {k = kc} {r = r} {es = es} {a = v} {os = os} {n = n}) σ k₀
    walk-ownR {ds′ = ds′} {F = F} {alg = alg} w (just rc) er inv C b = walk-own w (walk-words {ds′ = ds′} {F = F} {alg = alg} er) (rec-inv ds′ F alg er) inv C b
    walk-ownR w nothing er inv C b = arm-lands-owed (walk-key w) tt inv C b

    walk-lent : ∀ {Γ′} {ds′ : Defs Γ′} {F E Es S U′ A} {pa : SrcPath} {p : lentOn ≡ true}
                  {alg : Tm Γ′ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A}
                  {kc : Codeᴵ ((μt F ⊗t E) ∷ Es ∣ A ∷ S) U′} {r : Ret U′ VR.T₀}
                  {es : Slots ((μt F ⊗t E) ∷ Es)} {a : MV One} {os : Stk S} {n σ h k₀}
              → walkOn (kbfold {at = pa} ds′ F p alg) ≡ true → (∀ (w : MV A) i → cnt w i ≡ 0) → RecInv ds′ F alg
              → InvI (es ∥ a ∷ˢ os) r n h → In.CIn U (call (kbfold {at = pa} ds′ F p alg) ⨾ kc)
              → BR.BaseR (call (kbfold {at = pa} ds′ F p alg) ⨾ kc) r (es ∥ a ∷ˢ os) n σ k₀
              → BR.L.Land (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image) (StepI.i-call {κ = kbfold {at = pa} ds′ F p alg} {k = kc} {r = r} {es = es} {a = a} {os = os} {n = n}) σ k₀
    walk-lent {ds′ = ds′} {pa = pa} {p = p} {alg = alg} {es = es} {a = a} {n = n} w er I@(rinv (layered fG kids) (w-bt {int}) nilS nodeS) inv C b =
      land-rec {w = borrows p} StepI.i-call inv C b er (runB-at ds′ pa {p} alg I (see es) a n)
               (λ V iv ij → RCB.rec-callB fG I (walk-fn-owedB w fG I) V (pw-see wordAt es (proj₁ (proj₁ (InvI.i-wd inv)))))
    {-# CATCHALL #-}
    walk-lent w er I inv C b = arm-lands-owed (walk-key w) tt inv C b

    walk-lentR : ∀ {Γ′} {ds′ : Defs Γ′} {F E Es S U′ A} {pa : SrcPath} {p : lentOn ≡ true}
                   {alg : Tm Γ′ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A}
                   {kc : Codeᴵ ((μt F ⊗t E) ∷ Es ∣ A ∷ S) U′} {r : Ret U′ VR.T₀}
                   {es : Slots ((μt F ⊗t E) ∷ Es)} {a : MV One} {os : Stk S} {n σ h k₀}
               → walkOn (kbfold {at = pa} ds′ F p alg) ≡ true → ∀ m → recursion? ds′ F alg ≡ m
               → InvI (es ∥ a ∷ˢ os) r n h → In.CIn U (call (kbfold {at = pa} ds′ F p alg) ⨾ kc)
               → BR.BaseR (call (kbfold {at = pa} ds′ F p alg) ⨾ kc) r (es ∥ a ∷ˢ os) n σ k₀
               → BR.L.Land (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image) (StepI.i-call {κ = kbfold {at = pa} ds′ F p alg} {k = kc} {r = r} {es = es} {a = a} {os = os} {n = n}) σ k₀
    walk-lentR {ds′ = ds′} {F = F} {alg = alg} w (just rc) er inv C b = walk-lent w (walk-words {ds′ = ds′} {F = F} {alg = alg} er) (rec-inv ds′ F alg er) inv C b
    walk-lentR w nothing er inv C b = arm-lands-owed (walk-key w) tt inv C b

    -- a tree walk's call: owned or lent, as above; no other key is taken
    walk-lands : ∀ {σ′ : BSig} {Es S U′} {κ : Key σ′} {kc : Codeᴵ (top σ′ ⊳ Es ∣ cod σ′ ∷ S) U′} {r : Ret U′ VR.T₀}
                   {es : Slots (top σ′ ⊳ Es)} {a : MV (dom σ′)} {os : Stk S} {n σ h k₀}
               → walkOn κ ≡ true → InvI (es ∥ a ∷ˢ os) r n h → In.CIn U (call κ ⨾ kc) → BR.BaseR (call κ ⨾ kc) r (es ∥ a ∷ˢ os) n σ k₀
               → BR.L.Land (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image) (StepI.i-call {κ = κ} {k = kc} {r = r} {es = es} {a = a} {os = os} {n = n}) σ k₀
    walk-lands {κ = kfold {at = pa} ds′ F alg} w inv C b = walk-ownR w (recursion? ds′ F alg) refl inv C b
    walk-lands {κ = kbfold {at = pa} ds′ F p alg} w inv C b = walk-lentR w (recursion? ds′ F alg) refl inv C b
    walk-lands {κ = kbody1 _ _ _} () inv C b
    walk-lands {κ = kbodyω _ _ _} () inv C b
    walk-lands {κ = kobs _ _ _}   () inv C b
    walk-lands {κ = kcopy _}      () inv C b
    walk-lands {κ = kfree _}      () inv C b
    walk-lands {κ = ktr1 _ _ _}   () inv C b
    walk-lands {κ = ktrω _ _ _}   () inv C b
    walk-lands {κ = ktro _ _ _}   () inv C b
    walk-lands {κ = ktrc _ _}     () inv C b
    walk-lands {κ = ktrf _ _}     () inv C b
