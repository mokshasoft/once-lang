-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.CoreOpt.KnownSelectLaws — plan 0.159 bool L1: ★ THE LAW OF `CoreOpt.KnownSelect`. An arm that
-- injects after event-free structure returns its tag (`inj-ret`), so a case of two such arms over a distributed
-- test is, at each value of the test, the tag its select gives (`selT-at`): the same event, the test's alone.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)

module Once.LinCore.CoreOpt.KnownSelectLaws (fmt : TargetNum) (ans : FFIAnswers) where

open import Data.Bool.Base using (Bool; true; false)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (_×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Once.IR.Semantics.Iterative using (T∞; return∞; _>>=∞_)
open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.Core.Meaning fmt ans
open Sem using (Lᶜ)
open import Once.LinCore.Core.BoolSwap fmt using (bswap; isBool)
open import Once.LinCore.Events.Bisimilarity fmt ans using (_≈_; ≈-refl; ≈-trans; ≈-sym; >>=-cong; ret-bind; bind-assoc)
open import Once.LinCore.CoreOpt.KnownClosure fmt using (flatL)
open import Once.LinCore.CoreOpt.KnownSelect fmt
open import Once.LinCore.CoreOpt.MaybeLaws fmt using (OkM)
open import Once.LinCore.CoreOpt.StructuralLaws fmt ans using (puV; pu-ret)

-- a tag
tagOf : Bool → ⊤ ⊎ ⊤
tagOf false = inj₁ tt
tagOf true  = inj₂ tt

module _ {Γ : Cx} (ρ : Env Γ) where

  inj-ret : ∀ {E A b} {t : Tm Γ E A (One ⊕t One)} → Inj b t → ∀ e x → Lᶜ ρ t e x ≈ return∞ (tagOf b)
  inj-ret in-l e x       = ≈-refl
  inj-ret in-r e x       = ≈-refl
  inj-ret (in-∘ i p) e x = ≈-trans (>>=-cong (pu-ret ρ p e x) (λ _ → ≈-refl)) (≈-trans ret-bind (inj-ret i e (puV ρ p x)))
  inj-ret (in-b i) e x   = inj-ret i tt x

  -- the arms' tags at a test
  armTag : ∀ {X : Set} → Bool → Bool → X × (⊤ ⊎ ⊤) → ⊤ ⊎ ⊤
  armTag a b (x , inj₁ _) = tagOf a
  armTag a b (x , inj₂ _) = tagOf b

  private
    -- two steps after a run, one step
    step₂ : ∀ {X Y Z : Set} (M : T∞ X) (g : X → T∞ Y) (f : Y → T∞ Z) (h : X → Z) → (∀ x → (g x >>=∞ f) ≈ return∞ (h x))
          → ((M >>=∞ g) >>=∞ f) ≈ (M >>=∞ λ x → return∞ (h x))
    step₂ M g f h hh = ≈-trans (bind-assoc M g f) (>>=-cong ≈-refl hh)

    -- the test alone
    testV : ∀ {E X} e (y : ⟦ X ⟧ × (⊤ ⊎ ⊤)) → (Lᶜ ρ (drop {A = X} {E = E} ⊗l lid {A = One ⊕t One}) e y >>=∞ Lᶜ ρ (lul {A = One ⊕t One} {E = E}) e) ≈ return∞ (armTag false true y)
    testV e (x , inj₁ tt) = ≈-trans (>>=-cong (≈-trans ret-bind ret-bind) (λ _ → ≈-refl)) ret-bind
    testV e (x , inj₂ tt) = ≈-trans (>>=-cong (≈-trans ret-bind ret-bind) (λ _ → ≈-refl)) ret-bind

    swapV : ∀ {E} {X : Set} (e : ⟦ E ⟧) (y : X × (⊤ ⊎ ⊤)) → Lᶜ ρ (bswap {E = E}) e (armTag false true y) ≈ return∞ (armTag true false y)
    swapV e (x , inj₁ tt) = ≈-refl
    swapV e (x , inj₂ tt) = ≈-refl

    const-l : ∀ {X : Set} (y : X × (⊤ ⊎ ⊤)) → return∞ (inj₁ tt) ≈ return∞ (armTag false false y)
    const-l (x , inj₁ _) = ≈-refl
    const-l (x , inj₂ _) = ≈-refl

    const-r : ∀ {X : Set} (y : X × (⊤ ⊎ ⊤)) → return∞ (inj₂ tt) ≈ return∞ (armTag true true y)
    const-r (x , inj₁ _) = ≈-refl
    const-r (x , inj₂ _) = ≈-refl

  -- ★ the select returns, at each test, its arm's tag
  selT-at : ∀ {E S X} a b (r : Tm Γ E S (X ⊗t (One ⊕t One))) e x → Lᶜ ρ (selT a b r) e x ≈ (Lᶜ ρ r e x >>=∞ λ y → return∞ (armTag a b y))
  selT-at {E} {X = X} false true r e x = step₂ (Lᶜ ρ r e x) _ _ (armTag false true) (testV {E} {X} e)
  selT-at {E} true false r e x  =
    ≈-trans (>>=-cong (selT-at false true r e x) (λ _ → ≈-refl))
      (step₂ (Lᶜ ρ r e x) (λ y → return∞ (armTag false true y)) _ (armTag true false) (λ y → ≈-trans ret-bind (swapV {E} e y)))
  selT-at false false r e x = step₂ (Lᶜ ρ r e x) _ _ (armTag false false) (λ y → ≈-trans ret-bind (const-l y))
  selT-at true true r e x   = step₂ (Lᶜ ρ r e x) _ _ (armTag true true) (λ y → ≈-trans ret-bind (const-r y))

  -- ★ … and so does the case
  case-at : ∀ {E S X a b} {f g : Tm Γ E (X ⊗t One) (One ⊕t One)} → Inj a f → Inj b g → (r : Tm Γ E S (X ⊗t (One ⊕t One))) → ∀ e x
          → Lᶜ ρ (lcase f g ∘l (ldist ∘l r)) e x ≈ (Lᶜ ρ r e x >>=∞ λ y → return∞ (armTag a b y))
  case-at {a = a} {b} i j r e x = step₂ (Lᶜ ρ r e x) _ _ (armTag a b)
    (λ { (z , inj₁ tt) → ≈-trans ret-bind (inj-ret i e (z , tt)) ; (z , inj₂ tt) → ≈-trans ret-bind (inj-ret j e (z , tt)) })

  private
    selS-s : ∀ {E S X} (f g : Tm Γ E (X ⊗t One) (One ⊕t One)) (mf : Maybe (InjT f)) (mg : Maybe (InjT g)) (r : Tm Γ E S (X ⊗t (One ⊕t One)))
           → OkM (λ t → ∀ e x → Lᶜ ρ (lcase f g ∘l (ldist ∘l r)) e x ≈ Lᶜ ρ t e x) (selS mf mg r)
    selS-s f g (just (a , i)) (just (b , j)) r = λ e x → ≈-trans (case-at i j r e x) (≈-sym (selT-at a b r e x))
    selS-s f g (just _)       nothing        r = tt
    selS-s f g nothing        m              r = tt

    selR-s : ∀ {E S X C} fl (f g : Tm Γ E (X ⊗t One) C) (r : Tm Γ E S (X ⊗t (One ⊕t One))) m
           → OkM (λ t → ∀ e x → Lᶜ ρ (lcase f g ∘l (ldist ∘l r)) e x ≈ Lᶜ ρ t e x) (selR fl f g r m)
    selR-s true  f g r (just refl) = selS-s f g (injOf f) (injOf g) r
    selR-s true  f g r nothing     = tt
    selR-s false f g r m           = tt

    pickT-s : ∀ {E S C} (m : Maybe (Tm Γ E S C)) (u : Tm Γ E S C) → OkM (λ t → ∀ e x → Lᶜ ρ u e x ≈ Lᶜ ρ t e x) m → ∀ e x → Lᶜ ρ u e x ≈ Lᶜ ρ (pickT m u) e x
    pickT-s (just t) u h = h
    pickT-s nothing  u h = λ e x → ≈-refl

  -- ★ THE LAW
  selC-sound : ∀ {E S A B C} (f : Tm Γ E A C) (g : Tm Γ E B C) (q : Tm Γ E S (A ⊕t B)) (v : SelV q)
             → ∀ e x → Lᶜ ρ (lcase f g ∘l q) e x ≈ Lᶜ ρ (selC f g q v) e x
  selC-sound {C = C} f g _ (sv {X} r) = pickT-s (selR (flatL X) f g r (isBool C)) (lcase f g ∘l (ldist ∘l r)) (selR-s (flatL X) f g r (isBool C))
  selC-sound f g q nsv                = λ e x → ≈-refl
