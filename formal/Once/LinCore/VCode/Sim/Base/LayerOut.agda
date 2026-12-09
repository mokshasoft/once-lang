-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Base.LayerOut (was `VBaseO`, T4b) — plan 0.159 R2b (D709): ★ THE BASE RELATION'S STEP
-- AT A LAYER-OUT (`eout`, `eoutq`) of a cell-laid `μ` (`lay-cell`). The
-- machine loads the layer's words (`VCode.Sim.Step.LayerOut.step-eout`, its `N` steps,
-- the log kept), the placement is the same and stays one-to-one (the read
-- allocates nothing: `VCode.Sim.Base.Relation.inj-keep`), the code's tail is halted-free;
-- the read shows nothing, enters no loop, and the credit is kept. (A
-- `lay-null` layer's read is lowered by a join: plan item (iv).)
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ)
open import Data.Nat.Properties using (m≤n+m)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Properties using (++-identityʳ)
open import Data.List.Relation.Unary.All using ([]; _∷_)
open import Data.Product.Base using (Σ; _,_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr)

module Once.LinCore.VCode.Sim.Base.LayerOut
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; LF∙; μt)
open import Once.LinCore.Image.Machine fmt bw using (Codeᴵ; _⨾_; eout; eoutq)
open import Once.LinCore.Image.Run fmt ans bw using (Ret; StepI; sh-eout; sh-eoutq)
open import Once.LinCore.Image.Simulation fmt ans bw using (done)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; _∥_; Slots; Stk; see)
open import Once.LinCore.Core.Values fmt bw using (mmu)
open import Once.LinCore.Image.HoldsImage fmt ans bw using (InvI; module InvI)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module Machine)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (MuLay; muLay; lay-cell; lay-null)
open import Once.LinCore.VCode.Sim.TopOperandOwned fmt ans bw using (Inj)
open import Once.LinCore.VCode.Sim.Base.Relation fmt ans bw using (inj-keep)
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Base.Relation
import Once.LinCore.VCode.Sim.Step.LayerOut
import Once.LinCore.VCode.Sim.Step.LayerOutNullNil
import Once.LinCore.VCode.Trace.Residue
import Once.LinCore.VCode.Trace.LayerOut
open import Data.Product.Base using (proj₁)

module OB {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (Pv : List (VFun ℕ)) where
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf using (VRelated; module VRelated; T₀; frame-keep)
  open Once.LinCore.VCode.Sim.Base.Relation.BR fmt ans bw {FS} ds f ldConst fr wordOf using (BaseR; base; module L)
  open L Pv using (Land; land)
  open Once.LinCore.VCode.Sim.Step.LayerOut.SO fmt ans bw {FS} ds f ldConst fr wordOf Pv using (step-eout; step-eoutq)
  open Once.LinCore.VCode.Sim.Step.LayerOutNullNil.SN fmt ans bw {FS} ds f ldConst fr wordOf Pv using (step-eout-null; step-eoutq-null)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr Pv using (Tr)
  open Once.LinCore.VCode.Trace.LayerOut.TO fmt ans bw {FS} ds f ldConst fr wordOf Pv using (tr-eout; tr-eoutq; tr-eout-null; tr-eoutq-null)

  private
    -- a step's result and its run's trace, taken apart together
    with-tr : ∀ {σ} {A : ℕ → Set} {C : Set} (X : Σ ℕ A) → Tr (proj₁ X) σ → ((N : ℕ) → A N → Tr N σ → C) → C
    with-tr (N , a) t k = k N a t

  -- ★ step₀'s case at a layer-out
  land-eout : ∀ {F₁ Es S U′} {k : Codeᴵ (LF∙ F₁ (μt F₁) ∷ μt F₁ ∷ Es ∣ S) U′} {r : Ret U′ T₀}
                {es : Slots (μt F₁ ∷ Es)} {os : Stk S} {i v n σ h k₀}
            → muLay F₁ ≡ lay-cell → (eq : see es ≡ mmu i v) → InvI (es ∥ os) r n h
            → BaseR (eout ⨾ k) r (es ∥ os) n σ k₀
            → Land (StepI.i-shuffle {k = k} {r = r} {n = n} (sh-eout eq)) σ k₀
  land-eout {k = k} {r = r} {n = n} {σ = σ} {k₀ = k₀} lc eq inv (base V (_ , hfk) inj hfr fok) =
    with-tr (step-eout lc eq V) (tr-eout lc eq V) λ where
      N ((W , θW) , LOG , K) T →
        land N k₀ done refl
             (base W hfk (λ {h′} inv′ → subst (λ θ → Inj θ h′) (sym θW)
                (inj-keep (StepI.i-shuffle {k = k} {r = r} {n = n} (sh-eout eq)) (InvI.i-h inv) (tt ∷ []) (inj (InvI.i-h inv)) inv′)) hfr (frame-keep K fok))
             refl (trans LOG (sym (++-identityʳ _))) (m≤n+m k₀ _) T

  land-eoutq : ∀ {F₁ Es S U′} {k : Codeᴵ (LF∙ F₁ (μt F₁) ∷ μt F₁ ∷ Es ∣ S) U′} {r : Ret U′ T₀}
                 {es : Slots (μt F₁ ∷ Es)} {os : Stk S} {i v n σ h k₀}
             → muLay F₁ ≡ lay-cell → (eq : see es ≡ mmu i v) → InvI (es ∥ os) r n h
             → BaseR (eoutq ⨾ k) r (es ∥ os) n σ k₀
             → Land (StepI.i-shuffle {k = k} {r = r} {n = n} (sh-eoutq eq)) σ k₀
  land-eoutq {k = k} {r = r} {n = n} {σ = σ} {k₀ = k₀} lc eq inv (base V (_ , hfk) inj hfr fok) =
    with-tr (step-eoutq lc eq V) (tr-eoutq lc eq V) λ where
      N ((W , θW) , LOG , K) T →
        land N k₀ done refl
             (base W hfk (λ {h′} inv′ → subst (λ θ → Inj θ h′) (sym θW)
                (inj-keep (StepI.i-shuffle {k = k} {r = r} {n = n} (sh-eoutq eq)) (InvI.i-h inv) [] (inj (InvI.i-h inv)) inv′)) hfr (frame-keep K fok))
             refl (trans LOG (sym (++-identityʳ _))) (m≤n+m k₀ _) T

  -- ★ (D725) at a null-nil layout: a join
  land-eout-null : ∀ {F₁ Es S U′} {k : Codeᴵ (LF∙ F₁ (μt F₁) ∷ μt F₁ ∷ Es ∣ S) U′} {r : Ret U′ T₀}
                     {es : Slots (μt F₁ ∷ Es)} {os : Stk S} {i v n σ h k₀}
                 → muLay F₁ ≡ lay-null → (eq : see es ≡ mmu i v) → InvI (es ∥ os) r n h
                 → BaseR (eout ⨾ k) r (es ∥ os) n σ k₀
                 → Land (StepI.i-shuffle {k = k} {r = r} {n = n} (sh-eout eq)) σ k₀
  land-eout-null {k = k} {r = r} {n = n} {σ = σ} {k₀ = k₀} ln eq inv (base V (_ , hfk) inj hfr fok) =
    with-tr (step-eout-null ln eq V) (tr-eout-null ln eq V) λ where
      N ((W , θW) , LOG , K) T →
        land N k₀ done refl
             (base W hfk (λ {h′} inv′ → subst (λ θ → Inj θ h′) (sym θW)
                (inj-keep (StepI.i-shuffle {k = k} {r = r} {n = n} (sh-eout eq)) (InvI.i-h inv) (tt ∷ []) (inj (InvI.i-h inv)) inv′)) hfr (frame-keep K fok))
             refl (trans LOG (sym (++-identityʳ _))) (m≤n+m k₀ _) T

  land-eoutq-null : ∀ {F₁ Es S U′} {k : Codeᴵ (LF∙ F₁ (μt F₁) ∷ μt F₁ ∷ Es ∣ S) U′} {r : Ret U′ T₀}
                      {es : Slots (μt F₁ ∷ Es)} {os : Stk S} {i v n σ h k₀}
                  → muLay F₁ ≡ lay-null → (eq : see es ≡ mmu i v) → InvI (es ∥ os) r n h
                  → BaseR (eoutq ⨾ k) r (es ∥ os) n σ k₀
                  → Land (StepI.i-shuffle {k = k} {r = r} {n = n} (sh-eoutq eq)) σ k₀
  land-eoutq-null {k = k} {r = r} {n = n} {σ = σ} {k₀ = k₀} ln eq inv (base V (_ , hfk) inj hfr fok) =
    with-tr (step-eoutq-null ln eq V) (tr-eoutq-null ln eq V) λ where
      N ((W , θW) , LOG , K) T →
        land N k₀ done refl
             (base W hfk (λ {h′} inv′ → subst (λ θ → Inj θ h′) (sym θW)
                (inj-keep (StepI.i-shuffle {k = k} {r = r} {n = n} (sh-eoutq eq)) (InvI.i-h inv) [] (inj (InvI.i-h inv)) inv′)) hfr (frame-keep K fok))
             refl (trans LOG (sym (++-identityʳ _))) (m≤n+m k₀ _) T

  private
    eout-dec : ∀ {F₁ Es S U′} {k : Codeᴵ (LF∙ F₁ (μt F₁) ∷ μt F₁ ∷ Es ∣ S) U′} {r : Ret U′ T₀}
                 {es : Slots (μt F₁ ∷ Es)} {os : Stk S} {i v n σ h k₀}
             → (eq : see es ≡ mmu i v) → InvI (es ∥ os) r n h → BaseR (eout ⨾ k) r (es ∥ os) n σ k₀
             → (l : MuLay) → muLay F₁ ≡ l → Land (StepI.i-shuffle {k = k} {r = r} {n = n} (sh-eout {es = es} {os = os} eq)) σ k₀
    eout-dec eq inv b lay-cell q = land-eout q eq inv b
    eout-dec eq inv b lay-null q = land-eout-null q eq inv b

    eoutq-dec : ∀ {F₁ Es S U′} {k : Codeᴵ (LF∙ F₁ (μt F₁) ∷ μt F₁ ∷ Es ∣ S) U′} {r : Ret U′ T₀}
                  {es : Slots (μt F₁ ∷ Es)} {os : Stk S} {i v n σ h k₀}
              → (eq : see es ≡ mmu i v) → InvI (es ∥ os) r n h → BaseR (eoutq ⨾ k) r (es ∥ os) n σ k₀
              → (l : MuLay) → muLay F₁ ≡ l → Land (StepI.i-shuffle {k = k} {r = r} {n = n} (sh-eoutq {es = es} {os = os} eq)) σ k₀
    eoutq-dec eq inv b lay-cell q = land-eoutq q eq inv b
    eoutq-dec eq inv b lay-null q = land-eoutq-null q eq inv b

  -- ★ step₀'s case at any layer-out: a cell's, a null layer's (a join, D725)
  land-eout-any : ∀ {F₁ Es S U′} {k : Codeᴵ (LF∙ F₁ (μt F₁) ∷ μt F₁ ∷ Es ∣ S) U′} {r : Ret U′ T₀}
                    {es : Slots (μt F₁ ∷ Es)} {os : Stk S} {i v n σ h k₀}
                → (eq : see es ≡ mmu i v) → InvI (es ∥ os) r n h → BaseR (eout ⨾ k) r (es ∥ os) n σ k₀
                → Land (StepI.i-shuffle {k = k} {r = r} {n = n} (sh-eout {es = es} {os = os} eq)) σ k₀
  land-eout-any {F₁ = F₁} eq inv b = eout-dec eq inv b (muLay F₁) refl

  land-eoutq-any : ∀ {F₁ Es S U′} {k : Codeᴵ (LF∙ F₁ (μt F₁) ∷ μt F₁ ∷ Es ∣ S) U′} {r : Ret U′ T₀}
                     {es : Slots (μt F₁ ∷ Es)} {os : Stk S} {i v n σ h k₀}
                 → (eq : see es ≡ mmu i v) → InvI (es ∥ os) r n h → BaseR (eoutq ⨾ k) r (es ∥ os) n σ k₀
                 → Land (StepI.i-shuffle {k = k} {r = r} {n = n} (sh-eoutq {es = es} {os = os} eq)) σ k₀
  land-eoutq-any {F₁ = F₁} eq inv b = eoutq-dec eq inv b (muLay F₁) refl
