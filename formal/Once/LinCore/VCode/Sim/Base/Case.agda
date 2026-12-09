-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Base.Case (was `VBaseC`, T4b) — plan 0.159 R2b (D711): ★ THE BASE RELATION'S STEP
-- AT A CASE AND AN ENVIRONMENT CASE. The machine branches once
-- (`VCode.Sim.Step.Case`), the placement is kept and stays one-to-one (the step's
-- trace is empty: `VCode.Sim.Base.Relation.inj-keep`), the arm is halted-free (the case's
-- halted-freedom is its arms'); nothing shown, no loop entered, the credit
-- kept. A case at a loop's dispatch (`vp-disp`) is owed (`Disp`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ)
open import Data.Nat.Properties using (m≤n+m)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Properties using (++-identityʳ)
open import Data.List.Relation.Unary.All using ([])
open import Data.Product.Base using (_,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥)
open import Function.Base using (case_of_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr)

module Once.LinCore.VCode.Sim.Base.Case
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; _⊕t_)
open import Once.LinCore.Image.Machine fmt bw using (Codeᴵ; case; ecase)
open import Once.LinCore.Image.Run fmt ans bw using (Ret; StepI)
open import Once.LinCore.Image.Simulation fmt ans bw using (done)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; _∥_; Slots; Stk; _∷ˢ_; see)
open import Once.LinCore.Core.Values fmt bw using (MV; minl; minr)
open import Once.LinCore.Image.HoldsImage fmt ans bw using (InvI; module InvI)
open import Once.LinCore.VCode.Syntax fmt using (VFun)
open import Once.LinCore.VCode.Sim.TopOperandOwned fmt ans bw using (Inj)
open import Once.LinCore.VCode.Sim.Base.Relation fmt ans bw using (inj-keep)
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Base.Relation
import Once.LinCore.VCode.Sim.Step.Case
import Once.LinCore.VCode.Trace.Case

module CB {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (Pv : List (VFun ℕ)) where
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf using (VRelated; module VRelated; T₀; frame-keep)
  open Once.LinCore.VCode.Sim.Base.Relation.BR fmt ans bw {FS} ds f ldConst fr wordOf using (BaseR; base; module BaseR; module L)
  open L Pv using (Land; land)
  open Once.LinCore.VCode.Sim.Step.Case.SC fmt ans bw {FS} ds f ldConst fr wordOf Pv
    using (LowPt; low?; step-case₁; step-case₂; step-ecase₁; step-ecase₂)
  open Once.LinCore.VCode.Trace.Case.TC fmt ans bw {FS} ds f ldConst fr wordOf Pv using (case-tr; ecase-tr)

  -- a case at a loop's dispatch (owed)
  Disp : ∀ {sh U′} {c : Codeᴵ sh U′} {r : Ret U′ T₀} {m n σ k₀} → BaseR c r m n σ k₀ → Set
  Disp b = LowPt (VRelated.v-pt (BaseR.rel b)) → ⊥

  private
    case₁-dec : ∀ {Es A B S U′} {c₁ : Codeᴵ (Es ∣ A ∷ S) U′} {c₂ : Codeᴵ (Es ∣ B ∷ S) U′} {r : Ret U′ T₀}
                  {es : Slots Es} {a : MV A} {os : Stk S} {n σ h k₀}
              → InvI (es ∥ minl a ∷ˢ os) r n h → (b : BaseR (case c₁ c₂) r (es ∥ minl a ∷ˢ os) n σ k₀)
              → (Disp b → Land (StepI.i-case₁ {c₁ = c₁} {c₂ = c₂} {r = r} {es = es} {a = a} {os = os} {n = n}) σ k₀)
              → LowPt (VRelated.v-pt (BaseR.rel b)) ⊎ Disp b
              → Land (StepI.i-case₁ {c₁ = c₁} {c₂ = c₂} {r = r} {es = es} {a = a} {os = os} {n = n}) σ k₀
    case₁-dec {c₁ = c₁} {c₂} {r} {es} {a} {os} {n} {k₀ = k₀} inv (base V (hf₁ , _) inj hfr fok) owe (inj₁ lp) =
      case step-case₁ V lp of λ where
        (W , θW , LOG , K) →
          land 1 k₀ done refl
               (base W hf₁ (λ {h′} inv′ → subst (λ θ → Inj θ h′) (sym θW)
                  (inj-keep (StepI.i-case₁ {c₁ = c₁} {c₂ = c₂} {r = r} {es = es} {a = a} {os = os} {n = n})
                            (InvI.i-h inv) [] (inj (InvI.i-h inv)) inv′)) hfr (frame-keep K fok))
               refl (trans LOG (sym (++-identityʳ _))) (m≤n+m k₀ _) (case-tr V lp)
    case₁-dec inv b owe (inj₂ d) = owe d

    case₂-dec : ∀ {Es A B S U′} {c₁ : Codeᴵ (Es ∣ A ∷ S) U′} {c₂ : Codeᴵ (Es ∣ B ∷ S) U′} {r : Ret U′ T₀}
                  {es : Slots Es} {b′ : MV B} {os : Stk S} {n σ h k₀}
              → InvI (es ∥ minr b′ ∷ˢ os) r n h → (b : BaseR (case c₁ c₂) r (es ∥ minr b′ ∷ˢ os) n σ k₀)
              → (Disp b → Land (StepI.i-case₂ {c₁ = c₁} {c₂ = c₂} {r = r} {es = es} {b = b′} {os = os} {n = n}) σ k₀)
              → LowPt (VRelated.v-pt (BaseR.rel b)) ⊎ Disp b
              → Land (StepI.i-case₂ {c₁ = c₁} {c₂ = c₂} {r = r} {es = es} {b = b′} {os = os} {n = n}) σ k₀
    case₂-dec {c₁ = c₁} {c₂} {r} {es} {b′} {os} {n} {k₀ = k₀} inv (base V (_ , hf₂) inj hfr fok) owe (inj₁ lp) =
      case step-case₂ V lp of λ where
        (W , θW , LOG , K) →
          land 1 k₀ done refl
               (base W hf₂ (λ {h′} inv′ → subst (λ θ → Inj θ h′) (sym θW)
                  (inj-keep (StepI.i-case₂ {c₁ = c₁} {c₂ = c₂} {r = r} {es = es} {b = b′} {os = os} {n = n})
                            (InvI.i-h inv) [] (inj (InvI.i-h inv)) inv′)) hfr (frame-keep K fok))
               refl (trans LOG (sym (++-identityʳ _))) (m≤n+m k₀ _) (case-tr V lp)
    case₂-dec inv b owe (inj₂ d) = owe d

  -- ★ step₀'s cases at a case: a lowered point's here, a dispatch's owed
  land-case₁ : ∀ {Es A B S U′} {c₁ : Codeᴵ (Es ∣ A ∷ S) U′} {c₂ : Codeᴵ (Es ∣ B ∷ S) U′} {r : Ret U′ T₀}
                 {es : Slots Es} {a : MV A} {os : Stk S} {n σ h k₀}
             → InvI (es ∥ minl a ∷ˢ os) r n h → (b : BaseR (case c₁ c₂) r (es ∥ minl a ∷ˢ os) n σ k₀)
             → (Disp b → Land (StepI.i-case₁ {c₁ = c₁} {c₂ = c₂} {r = r} {es = es} {a = a} {os = os} {n = n}) σ k₀)
             → Land (StepI.i-case₁ {c₁ = c₁} {c₂ = c₂} {r = r} {es = es} {a = a} {os = os} {n = n}) σ k₀
  land-case₁ inv b owe = case₁-dec inv b owe (low? (VRelated.v-pt (BaseR.rel b)))

  land-case₂ : ∀ {Es A B S U′} {c₁ : Codeᴵ (Es ∣ A ∷ S) U′} {c₂ : Codeᴵ (Es ∣ B ∷ S) U′} {r : Ret U′ T₀}
                 {es : Slots Es} {b′ : MV B} {os : Stk S} {n σ h k₀}
             → InvI (es ∥ minr b′ ∷ˢ os) r n h → (b : BaseR (case c₁ c₂) r (es ∥ minr b′ ∷ˢ os) n σ k₀)
             → (Disp b → Land (StepI.i-case₂ {c₁ = c₁} {c₂ = c₂} {r = r} {es = es} {b = b′} {os = os} {n = n}) σ k₀)
             → Land (StepI.i-case₂ {c₁ = c₁} {c₂ = c₂} {r = r} {es = es} {b = b′} {os = os} {n = n}) σ k₀
  land-case₂ inv b owe = case₂-dec inv b owe (low? (VRelated.v-pt (BaseR.rel b)))

  -- ★ step₀'s cases at an environment case (always a lowered point)
  land-ecase₁ : ∀ {E₁ E₂ Es S U′} {c₁ : Codeᴵ (E₁ ∷ (E₁ ⊕t E₂) ∷ Es ∣ S) U′} {c₂ : Codeᴵ (E₂ ∷ (E₁ ⊕t E₂) ∷ Es ∣ S) U′}
                  {r : Ret U′ T₀} {e es} {os : Stk S} {n σ h k₀}
              → (q : see es ≡ minl e) → InvI (es ∥ os) r n h → BaseR (ecase c₁ c₂) r (es ∥ os) n σ k₀
              → Land (StepI.i-ecase₁ {c₁ = c₁} {c₂ = c₂} {r = r} {es = es} {os = os} {n = n} q) σ k₀
  land-ecase₁ {c₁ = c₁} {c₂} {r} {es = es} {os} {n} {k₀ = k₀} q inv (base V (hf₁ , _) inj hfr fok) =
    case step-ecase₁ q V of λ where
      (W , θW , LOG , K) →
        land 1 k₀ done refl
             (base W hf₁ (λ {h′} inv′ → subst (λ θ → Inj θ h′) (sym θW)
                (inj-keep (StepI.i-ecase₁ {c₁ = c₁} {c₂ = c₂} {r = r} {es = es} {os = os} {n = n} q)
                          (InvI.i-h inv) [] (inj (InvI.i-h inv)) inv′)) hfr (frame-keep K fok))
             refl (trans LOG (sym (++-identityʳ _))) (m≤n+m k₀ _) (ecase-tr V)

  land-ecase₂ : ∀ {E₁ E₂ Es S U′} {c₁ : Codeᴵ (E₁ ∷ (E₁ ⊕t E₂) ∷ Es ∣ S) U′} {c₂ : Codeᴵ (E₂ ∷ (E₁ ⊕t E₂) ∷ Es ∣ S) U′}
                  {r : Ret U′ T₀} {e es} {os : Stk S} {n σ h k₀}
              → (q : see es ≡ minr e) → InvI (es ∥ os) r n h → BaseR (ecase c₁ c₂) r (es ∥ os) n σ k₀
              → Land (StepI.i-ecase₂ {c₁ = c₁} {c₂ = c₂} {r = r} {es = es} {os = os} {n = n} q) σ k₀
  land-ecase₂ {c₁ = c₁} {c₂} {r} {es = es} {os} {n} {k₀ = k₀} q inv (base V (_ , hf₂) inj hfr fok) =
    case step-ecase₂ q V of λ where
      (W , θW , LOG , K) →
        land 1 k₀ done refl
             (base W hf₂ (λ {h′} inv′ → subst (λ θ → Inj θ h′) (sym θW)
                (inj-keep (StepI.i-ecase₂ {c₁ = c₁} {c₂ = c₂} {r = r} {es = es} {os = os} {n = n} q)
                          (InvI.i-h inv) [] (inj (InvI.i-h inv)) inv′)) hfr (frame-keep K fok))
             refl (trans LOG (sym (++-identityʳ _))) (m≤n+m k₀ _) (ecase-tr V)
