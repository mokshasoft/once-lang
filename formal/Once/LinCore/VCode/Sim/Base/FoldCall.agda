-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Base.FoldCall (was `VBaseSum`, T4b) — plan 0.159 R2b (D706/D707): ★★ THE BASE
-- RELATION'S STEP AT A FOLD CALL. At a recognised list fold's call
-- (`monoidFold? ≡ just …`) the machine runs the arm whole
-- (`VCode.Arm.Monoid.Step.sum-step`), the image is left on the predicted path's rest,
-- the base holds at its end (the continuation halted-free: the call's
-- code's tail; the placement one-to-one: `SumStep.inj′`), the log is the
-- step's (none), and the credit is the rest's loop entries, none (D704).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _+_; _≤_; z≤n)
open import Data.List.Base using (List; _∷_; _++_; map)
open import Data.List.Properties using (++-identityʳ)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe.Base using (just)
open import Data.Bool.Base using (true)
open import Data.Product.Base using (_,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Function.Base using (case_of_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit; int)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState)

module Once.LinCore.VCode.Sim.Base.FoldCall
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; Tm; LF∙; μt; Bt; _⊗t_; shapeF; lentOn)
open import Once.LinCore.CoreOpt.Recognise.Monoid fmt using (monoidFold?; mfold; mcase)
open import Once.LinCore.Image.Machine fmt bw using (Codeᴵ; _⨾_; call; kfold; kbfold; bsig; Key; BSig; _⊳_)
open import Once.SourcePath using (SrcPath)
open BSig using (top; dom; cod)
open import Once.LinCore.VCode.Sim.Base.WhichCall fmt ans bw using (SumKey; NotSum; sk; ck; sn; lk; lo; ln; sum?; ArmKey; NotArm; arm?)
open import Once.LinCore.CoreOpt.Recognise.Verdict fmt using (lentRead)
open import Once.LinCore.Image.Run fmt ans bw using (Ret; StepI)
open import Once.LinCore.Image.Simulation fmt ans bw using (loops)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; _∥_; Slots; Stk; _∷ˢ_)
open import Once.LinCore.Image.Universe fmt bw using (allK; univ; module In; module ProgramW)
open import Once.LinCore.Core.Values fmt bw using (MV; wsz)
open import Once.LinCore.Image.HoldsImage fmt ans bw using (InvI; module InvI)
open import Once.LinCore.Machine.OpStep fmt ans bw using (ioEvent)
open import Once.LinCore.VCode.Layers fmt ans bw using (locOf)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module Machine)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; cellW; muLay)
open import Once.LinCore.Lower fmt bw using (nameOf; idx)
open import Once.LinCore.CoreOpt.Recognise.MonoidInversion fmt using (LIST; BLIST; BOOL; NAT)
open import Once.LinCore.VCode.Arm.Monoid.CaseForm fmt ans bw using (tagMV)
open import Once.LinCore.VCode.Sim.Base.Relation fmt ans bw using (hf-nh)
open import Once.CCC.Label using (e-fn)
import Data.Nat
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Base.Relation
import Once.LinCore.VCode.Sim.Step.FoldCall
import Once.LinCore.VCode.Arm.Monoid.Step
import Once.LinCore.VCode.Arm.Monoid.StepCase
import Once.LinCore.VCode.Arm.Monoid.StepLentCase
import Once.LinCore.VCode.Arm.Monoid.StepLentOp

module SM {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
          (Pv : List (VFun ℕ))
          (fP : ∀ {Γ′} (ds′ : Defs Γ′) F {E A} {pa : SrcPath} (alg : Tm Γ′ E (LF∙ F A) A)
                  (p : (bsig (just E) (μt F) A , kfold {at = pa} ds′ F alg) ∈ allK (univ ds f)) {r}
              → monoidFold? ds′ F alg ≡ just r
              → Machine.findFn {FS} {ℕ} Data.Nat._≟_ ldConst fr Pv (e-fn (nameOf (idx p)))
                ≡ just (Lowering.monoidFoldFun (univ ds f) (ProgramW.ncty ds f (univ ds f) refl) (idx p) (wsz E)
                          (cellW (muLay F) (wsz (LF∙ F (μt F)))) r))
          (fL : ∀ {Γ′} (ds′ : Defs Γ′) F {E A} {pa : SrcPath} (p : lentOn ≡ true) (alg : Tm Γ′ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A)
                  (q : (bsig (just (μt F ⊗t E)) One A , kbfold {at = pa} ds′ F p alg) ∈ allK (univ ds f)) {r}
              → lentRead ds′ F alg ≡ just r
              → Machine.findFn {FS} {ℕ} Data.Nat._≟_ ldConst fr Pv (e-fn (nameOf (idx q)))
                ≡ just (Lowering.lentFoldFun (univ ds f) (ProgramW.ncty ds f (univ ds f) refl) (idx q) (wsz E) r)) where
  open ProgramW ds f (univ ds f) refl using (U)
  open In U using (CIn)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf using (T₀; frame-keep)
  open Once.LinCore.VCode.Sim.Base.Relation.BR fmt ans bw {FS} ds f ldConst fr wordOf using (BaseR; base; module L)
  open L Pv using (Land; land)
  open Once.LinCore.VCode.Sim.Step.FoldCall.SS fmt ans bw {FS} ds f ldConst fr wordOf Pv fP using (MonoidArch)
  open Once.LinCore.VCode.Arm.Monoid.Step.ST fmt ans bw {FS} ds f ldConst fr wordOf Pv fP using (module SumStep; sum-step; nat-step)
  open Once.LinCore.VCode.Arm.Monoid.StepCase.STC fmt ans bw {FS} ds f ldConst fr wordOf Pv fP using (module CaseStep; case-step)
  open Once.LinCore.VCode.Arm.Monoid.StepLentCase.STL fmt ans bw {FS} ds f ldConst fr wordOf Pv fP fL using (lent-step)
  open Once.LinCore.VCode.Arm.Monoid.StepLentOp.STO fmt ans bw {FS} ds f ldConst fr wordOf Pv fP fL using (lent-op-step; lent-nat-step)

  module _ (A : MonoidArch) where
    land-sum : ∀ {Γ′} {ds′ : Defs Γ′} {E Es S U′ b} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ (LIST b) (Bt int)) (Bt int)}
                 {k : Codeᴵ (E ∷ Es ∣ Bt int ∷ S) U′} {r : Ret U′ T₀}
                 {es : Slots (E ∷ Es)} {v : MV (μt (LIST b))} {os : Stk S} {n σ h k₀} {c g s hf}
                 {sh′ U″} {c′ : Codeᴵ sh′ U″} {r′ : Ret U″ T₀} {m′ n′ t}
             → monoidFold? ds′ (LIST b) alg ≡ just (mfold c g s hf)
             → (st : StepI (call (kfold {at = pa} ds′ (LIST b) alg) ⨾ k) r (es ∥ v ∷ˢ os) n t c′ r′ m′ n′)
             → InvI (es ∥ v ∷ˢ os) r n h → CIn (call (kfold {at = pa} ds′ (LIST b) alg) ⨾ k)
             → BaseR (call (kfold {at = pa} ds′ (LIST b) alg) ⨾ k) r (es ∥ v ∷ˢ os) n σ k₀
             → Land st σ k₀
    land-sum {σ = σ} {k₀ = k₀} {t = t} sf st inv C (base V (_ , hfk) inj hfr fok) =
      case sum-step A V (InvI.i-h inv) (inj (InvI.i-h inv)) sf C (hf-nh hfk) st of λ where
        S → land (SumStep.N S) (loops (SumStep.rest S) + 0) (SumStep.rest S) (SumStep.nio S)
                 (base (SumStep.base S) hfk (SumStep.inj′ S) hfr (frame-keep {σ = σ} {τ = Machine.stepsS {FS} {ℕ} Data.Nat._≟_ ldConst fr Pv (SumStep.N S) σ} (SumStep.keep S) fok)) refl
                 (trans (SumStep.log S) (sym (trans (cong (λ z → LocState.ev-log (locOf {FS} ldConst fr σ) ++ map ioEvent z) (SumStep.iot S)) (++-identityʳ _))))
                 (subst (λ z → z + 0 ≤ _) (sym (SumStep.zl S)) z≤n)
                 (SumStep.tr S)

    -- (D798) a counter's: the forward loop, its successor cells freed
    land-snat : ∀ {Γ′} {ds′ : Defs Γ′} {E Es S U′} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ NAT (Bt int)) (Bt int)}
                  {k : Codeᴵ (E ∷ Es ∣ Bt int ∷ S) U′} {r : Ret U′ T₀}
                  {es : Slots (E ∷ Es)} {v : MV (μt NAT)} {os : Stk S} {n σ h k₀} {c g s hf}
                  {sh′ U″} {c′ : Codeᴵ sh′ U″} {r′ : Ret U″ T₀} {m′ n′ t}
              → monoidFold? ds′ NAT alg ≡ just (mfold c g s hf)
              → (st : StepI (call (kfold {at = pa} ds′ NAT alg) ⨾ k) r (es ∥ v ∷ˢ os) n t c′ r′ m′ n′)
              → InvI (es ∥ v ∷ˢ os) r n h → CIn (call (kfold {at = pa} ds′ NAT alg) ⨾ k)
              → BaseR (call (kfold {at = pa} ds′ NAT alg) ⨾ k) r (es ∥ v ∷ˢ os) n σ k₀
              → Land st σ k₀
    land-snat {σ = σ} {k₀ = k₀} {t = t} sf st inv C (base V (_ , hfk) inj hfr fok) =
      case nat-step A V (InvI.i-h inv) (inj (InvI.i-h inv)) sf C (hf-nh hfk) st of λ where
        S → land (SumStep.N S) (loops (SumStep.rest S) + 0) (SumStep.rest S) (SumStep.nio S)
                 (base (SumStep.base S) hfk (SumStep.inj′ S) hfr (frame-keep {σ = σ} {τ = Machine.stepsS {FS} {ℕ} Data.Nat._≟_ ldConst fr Pv (SumStep.N S) σ} (SumStep.keep S) fok)) refl
                 (trans (SumStep.log S) (sym (trans (cong (λ z → LocState.ev-log (locOf {FS} ldConst fr σ) ++ map ioEvent z) (SumStep.iot S)) (++-identityʳ _))))
                 (subst (λ z → z + 0 ≤ _) (sym (SumStep.zl S)) z≤n)
                 (SumStep.tr S)

    -- (T3b S6b) the lent op form's: the read-only loop, nothing freed
    land-lop : ∀ {Γ′} {ds′ : Defs Γ′} {E Es S U′ b} {pa : SrcPath} {p : lentOn ≡ true}
                 {alg : Tm Γ′ (LF∙ (LIST b) (μt (LIST b)) ⊗t E) (LF∙ (LIST b) (Bt int)) (Bt int)}
                 {k : Codeᴵ ((μt (LIST b) ⊗t E) ∷ Es ∣ Bt int ∷ S) U′} {r : Ret U′ T₀}
                 {es : Slots ((μt (LIST b) ⊗t E) ∷ Es)} {v : MV One} {os : Stk S} {n σ h k₀} {c g s hf}
                 {sh′ U″} {c′ : Codeᴵ sh′ U″} {r′ : Ret U″ T₀} {m′ n′ t}
             → lentRead ds′ (LIST b) alg ≡ just (mfold c g s hf)
             → (st : StepI (call (kbfold {at = pa} ds′ (LIST b) p alg) ⨾ k) r (es ∥ v ∷ˢ os) n t c′ r′ m′ n′)
             → InvI (es ∥ v ∷ˢ os) r n h → CIn (call (kbfold {at = pa} ds′ (LIST b) p alg) ⨾ k)
             → BaseR (call (kbfold {at = pa} ds′ (LIST b) p alg) ⨾ k) r (es ∥ v ∷ˢ os) n σ k₀
             → Land st σ k₀
    land-lop {σ = σ} {k₀ = k₀} {t = t} sf st inv C (base V (_ , hfk) inj hfr fok) =
      case lent-op-step A V (InvI.i-h inv) (inj (InvI.i-h inv)) sf C (hf-nh hfk) st of λ where
        S → land (SumStep.N S) (loops (SumStep.rest S) + 0) (SumStep.rest S) (SumStep.nio S)
                 (base (SumStep.base S) hfk (SumStep.inj′ S) hfr (frame-keep {σ = σ} {τ = Machine.stepsS {FS} {ℕ} Data.Nat._≟_ ldConst fr Pv (SumStep.N S) σ} (SumStep.keep S) fok)) refl
                 (trans (SumStep.log S) (sym (trans (cong (λ z → LocState.ev-log (locOf {FS} ldConst fr σ) ++ map ioEvent z) (SumStep.iot S)) (++-identityʳ _))))
                 (subst (λ z → z + 0 ≤ _) (sym (SumStep.zl S)) z≤n)
                 (SumStep.tr S)

    -- (D798) the lent counter's: the list's read-only loop, its operand a literal
    land-lnat : ∀ {Γ′} {ds′ : Defs Γ′} {E Es S U′} {pa : SrcPath} {p : lentOn ≡ true}
                  {alg : Tm Γ′ (LF∙ NAT (μt NAT) ⊗t E) (LF∙ NAT (Bt int)) (Bt int)}
                  {k : Codeᴵ ((μt NAT ⊗t E) ∷ Es ∣ Bt int ∷ S) U′} {r : Ret U′ T₀}
                  {es : Slots ((μt NAT ⊗t E) ∷ Es)} {v : MV One} {os : Stk S} {n σ h k₀} {c g s hf}
                  {sh′ U″} {c′ : Codeᴵ sh′ U″} {r′ : Ret U″ T₀} {m′ n′ t}
              → lentRead ds′ NAT alg ≡ just (mfold c g s hf)
              → (st : StepI (call (kbfold {at = pa} ds′ NAT p alg) ⨾ k) r (es ∥ v ∷ˢ os) n t c′ r′ m′ n′)
              → InvI (es ∥ v ∷ˢ os) r n h → CIn (call (kbfold {at = pa} ds′ NAT p alg) ⨾ k)
              → BaseR (call (kbfold {at = pa} ds′ NAT p alg) ⨾ k) r (es ∥ v ∷ˢ os) n σ k₀
              → Land st σ k₀
    land-lnat {σ = σ} {k₀ = k₀} {t = t} sf st inv C (base V (_ , hfk) inj hfr fok) =
      case lent-nat-step A V (InvI.i-h inv) (inj (InvI.i-h inv)) sf C (hf-nh hfk) st of λ where
        S → land (SumStep.N S) (loops (SumStep.rest S) + 0) (SumStep.rest S) (SumStep.nio S)
                 (base (SumStep.base S) hfk (SumStep.inj′ S) hfr (frame-keep {σ = σ} {τ = Machine.stepsS {FS} {ℕ} Data.Nat._≟_ ldConst fr Pv (SumStep.N S) σ} (SumStep.keep S) fok)) refl
                 (trans (SumStep.log S) (sym (trans (cong (λ z → LocState.ev-log (locOf {FS} ldConst fr σ) ++ map ioEvent z) (SumStep.iot S)) (++-identityʳ _))))
                 (subst (λ z → z + 0 ≤ _) (sym (SumStep.zl S)) z≤n)
                 (SumStep.tr S)

    -- (T3b S6a) the case form's: the drain arm
    land-case : ∀ {Γ′} {ds′ : Defs Γ′} {E Es S U′} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ BLIST BOOL) BOOL}
                  {k : Codeᴵ (E ∷ Es ∣ BOOL ∷ S) U′} {r : Ret U′ T₀}
                  {es : Slots (E ∷ Es)} {v : MV (μt BLIST)} {os : Stk S} {n σ h k₀} {c z}
                  {sh′ U″} {c′ : Codeᴵ sh′ U″} {r′ : Ret U″ T₀} {m′ n′ t}
              → monoidFold? ds′ BLIST alg ≡ just (mcase c z)
              → (st : StepI (call (kfold {at = pa} ds′ BLIST alg) ⨾ k) r (es ∥ v ∷ˢ os) n t c′ r′ m′ n′)
              → InvI (es ∥ v ∷ˢ os) r n h → CIn (call (kfold {at = pa} ds′ BLIST alg) ⨾ k)
              → BaseR (call (kfold {at = pa} ds′ BLIST alg) ⨾ k) r (es ∥ v ∷ˢ os) n σ k₀
              → Land st σ k₀
    land-case {σ = σ} {k₀ = k₀} {t = t} sf st inv C (base V (_ , hfk) inj hfr fok) =
      case case-step V (InvI.i-h inv) (inj (InvI.i-h inv)) sf C (hf-nh hfk) st of λ where
        S → land (CaseStep.N S) (loops (CaseStep.rest S) + 0) (CaseStep.rest S) (CaseStep.nio S)
                 (base (CaseStep.base S) hfk (CaseStep.inj′ S) hfr (frame-keep {σ = σ} {τ = Machine.stepsS {FS} {ℕ} Data.Nat._≟_ ldConst fr Pv (CaseStep.N S) σ} (CaseStep.keep S) fok)) refl
                 (trans (CaseStep.log S) (sym (trans (cong (λ z → LocState.ev-log (locOf {FS} ldConst fr σ) ++ map ioEvent z) (CaseStep.iot S)) (++-identityʳ _))))
                 (subst (λ z → z + 0 ≤ _) (sym (CaseStep.zl S)) z≤n)
                 (CaseStep.tr S)

    -- (T3b S6b) the lent case form's: the read-only loop, out at the zero
    land-lent : ∀ {Γ′} {ds′ : Defs Γ′} {E Es S U′} {pa : SrcPath} {p : lentOn ≡ true}
                  {alg : Tm Γ′ (LF∙ BLIST (μt BLIST) ⊗t E) (LF∙ BLIST BOOL) BOOL}
                  {k : Codeᴵ ((μt BLIST ⊗t E) ∷ Es ∣ BOOL ∷ S) U′} {r : Ret U′ T₀}
                  {es : Slots ((μt BLIST ⊗t E) ∷ Es)} {v : MV One} {os : Stk S} {n σ h k₀} {c z}
                  {sh′ U″} {c′ : Codeᴵ sh′ U″} {r′ : Ret U″ T₀} {m′ n′ t}
              → lentRead ds′ BLIST alg ≡ just (mcase c z)
              → (st : StepI (call (kbfold {at = pa} ds′ BLIST p alg) ⨾ k) r (es ∥ v ∷ˢ os) n t c′ r′ m′ n′)
              → InvI (es ∥ v ∷ˢ os) r n h → CIn (call (kbfold {at = pa} ds′ BLIST p alg) ⨾ k)
              → BaseR (call (kbfold {at = pa} ds′ BLIST p alg) ⨾ k) r (es ∥ v ∷ˢ os) n σ k₀
              → Land st σ k₀
    land-lent {σ = σ} {k₀ = k₀} {t = t} sf st inv C (base V (_ , hfk) inj hfr fok) =
      case lent-step V (InvI.i-h inv) (inj (InvI.i-h inv)) sf C (hf-nh hfk) st of λ where
        S → land (CaseStep.N S) (loops (CaseStep.rest S) + 0) (CaseStep.rest S) (CaseStep.nio S)
                 (base (CaseStep.base S) hfk (CaseStep.inj′ S) hfr (frame-keep {σ = σ} {τ = Machine.stepsS {FS} {ℕ} Data.Nat._≟_ ldConst fr Pv (CaseStep.N S) σ} (CaseStep.keep S) fok)) refl
                 (trans (CaseStep.log S) (sym (trans (cong (λ z → LocState.ev-log (locOf {FS} ldConst fr σ) ++ map ioEvent z) (CaseStep.iot S)) (++-identityʳ _))))
                 (subst (λ z → z + 0 ≤ _) (sym (CaseStep.zl S)) z≤n)
                 (CaseStep.tr S)

    private
      call-dec : ∀ {σ′ : BSig} {Es S U′} {κ : Key σ′} {k : Codeᴵ (top σ′ ⊳ Es ∣ cod σ′ ∷ S) U′} {r : Ret U′ T₀}
                   {es : Slots (top σ′ ⊳ Es)} {a : MV (dom σ′)} {os : Stk S} {n σ h k₀}
               → SumKey κ ⊎ NotSum κ
               → (ArmKey κ → Land (StepI.i-call {κ = κ} {k = k} {r = r} {es = es} {a = a} {os = os} {n = n}) σ k₀) → (NotSum κ → NotArm κ → Land (StepI.i-call {κ = κ} {k = k} {r = r} {es = es} {a = a} {os = os} {n = n}) σ k₀)
               → InvI (es ∥ a ∷ˢ os) r n h → CIn (call κ ⨾ k) → BaseR (call κ ⨾ k) r (es ∥ a ∷ˢ os) n σ k₀
               → Land (StepI.i-call {κ = κ} {k = k} {r = r} {es = es} {a = a} {os = os} {n = n}) σ k₀
      call-dec (inj₁ (sk q)) arm owe inv C b = land-sum q StepI.i-call inv C b
      call-dec (inj₁ (ck q)) arm owe inv C b = land-case q StepI.i-call inv C b
      call-dec (inj₁ (sn q)) arm owe inv C b = land-snat q StepI.i-call inv C b
      call-dec (inj₁ (lk q)) arm owe inv C b = land-lent q StepI.i-call inv C b
      call-dec (inj₁ (lo q)) arm owe inv C b = land-lop q StepI.i-call inv C b
      call-dec (inj₁ (ln q)) arm owe inv C b = land-lnat q StepI.i-call inv C b
      call-dec {κ = κ} (inj₂ ns) arm owe inv C b = by (arm? κ)
        where
          by : ArmKey κ ⊎ NotArm κ → _
          by (inj₁ a)  = arm a
          by (inj₂ na) = owe ns na

    -- ★ step₀'s case at any call: a recognised sum fold's runs the arm, another arm's and any other call's owed
    land-call : ∀ {σ′ : BSig} {Es S U′} {κ : Key σ′} {k : Codeᴵ (top σ′ ⊳ Es ∣ cod σ′ ∷ S) U′} {r : Ret U′ T₀}
                  {es : Slots (top σ′ ⊳ Es)} {a : MV (dom σ′)} {os : Stk S} {n σ h k₀}
              → (ArmKey κ → Land (StepI.i-call {κ = κ} {k = k} {r = r} {es = es} {a = a} {os = os} {n = n}) σ k₀) → (NotSum κ → NotArm κ → Land (StepI.i-call {κ = κ} {k = k} {r = r} {es = es} {a = a} {os = os} {n = n}) σ k₀)
              → InvI (es ∥ a ∷ˢ os) r n h → CIn (call κ ⨾ k) → BaseR (call κ ⨾ k) r (es ∥ a ∷ˢ os) n σ k₀
              → Land (StepI.i-call {κ = κ} {k = k} {r = r} {es = es} {a = a} {os = os} {n = n}) σ k₀
    land-call {κ = κ} = call-dec (sum? κ)
