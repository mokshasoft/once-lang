-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.CoreOpt.StructuralLaws — plan 0.159: ★ A TERM THAT IS STRUCTURE (`CoreOpt.Structural`) RETURNS A
-- VALUE AT ONCE, a function of its input alone: `sm-ret` (the symmetric monoidal maps), `pu-ret` (with drops,
-- injections and constants), `still-ret` (with a copy of the lent environment: a function of that and the input).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)

module Once.LinCore.CoreOpt.StructuralLaws (fmt : TargetNum) (ans : FFIAnswers) where

open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Once.IR.Semantics.Iterative using (return∞)
open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.Core.Meaning fmt ans
open Sem using (Lᶜ)
open import Once.LinCore.Events.Bisimilarity fmt ans using (_≈_; ≈-refl; ≈-trans; >>=-cong; ret-bind)
open import Once.LinCore.CoreOpt.Structural fmt

module _ {Γ : Cx} (ρ : Env Γ) where

  -- a structural map's value
  smV : ∀ {E A B} {t : Tm Γ E A B} → Smc t → ⟦ A ⟧ → ⟦ B ⟧
  smV s-id x              = x
  smV (s-∘ f g) x         = smV f (smV g x)
  smV (s-⊗ f g) (a , b)   = smV f a , smV g b
  smV s-a ((a , b) , c)   = a , (b , c)
  smV s-a⁻ (a , (b , c))  = (a , b) , c
  smV s-sw (a , b)        = b , a
  smV s-ρ (a , tt)        = a
  smV s-ρ⁻ a              = a , tt
  smV s-λ (tt , a)        = a
  smV s-λ⁻ a              = tt , a
  smV (s-b f) x           = smV f x

  sm-ret : ∀ {E A B} {t : Tm Γ E A B} (s : Smc t) e x → Lᶜ ρ t e x ≈ return∞ (smV s x)
  sm-ret s-id e x             = ≈-refl
  sm-ret (s-∘ f g) e x        = ≈-trans (>>=-cong (sm-ret g e x) (λ _ → ≈-refl)) (≈-trans ret-bind (sm-ret f e (smV g x)))
  sm-ret (s-⊗ f g) e (a , b)  =
    ≈-trans (>>=-cong (sm-ret f e a) (λ _ → ≈-refl)) (≈-trans ret-bind (≈-trans (>>=-cong (sm-ret g e b) (λ _ → ≈-refl)) ret-bind))
  sm-ret s-a e x              = ≈-refl
  sm-ret s-a⁻ e x             = ≈-refl
  sm-ret s-sw e x             = ≈-refl
  sm-ret s-ρ e x              = ≈-refl
  sm-ret s-ρ⁻ e x             = ≈-refl
  sm-ret s-λ e x              = ≈-refl
  sm-ret s-λ⁻ e x             = ≈-refl
  sm-ret (s-b f) e x          = sm-ret f tt x

  puV : ∀ {E A B} {t : Tm Γ E A B} → Pure t → ⟦ A ⟧ → ⟦ B ⟧
  puV (p-smc s) x         = smV s x
  puV (p-∘ f g) x         = puV f (puV g x)
  puV (p-⊗ f g) (a , b)   = puV f a , puV g b
  puV p-drop x            = tt
  puV p-inl x             = inj₁ x
  puV p-inr x             = inj₂ x
  puV (p-con v) x         = lit v
  puV (p-b f) x           = puV f x
  puV (p-fst f) x         = puV f x
  puV (p-snd f) x         = puV f x

  pu-ret : ∀ {E A B} {t : Tm Γ E A B} (s : Pure t) e x → Lᶜ ρ t e x ≈ return∞ (puV s x)
  pu-ret (p-smc s) e x       = sm-ret s e x
  pu-ret (p-∘ f g) e x       = ≈-trans (>>=-cong (pu-ret g e x) (λ _ → ≈-refl)) (≈-trans ret-bind (pu-ret f e (puV g x)))
  pu-ret (p-⊗ f g) e (a , b) =
    ≈-trans (>>=-cong (pu-ret f e a) (λ _ → ≈-refl)) (≈-trans ret-bind (≈-trans (>>=-cong (pu-ret g e b) (λ _ → ≈-refl)) ret-bind))
  pu-ret p-drop e x          = ≈-refl
  pu-ret p-inl e x           = ≈-refl
  pu-ret p-inr e x           = ≈-refl
  pu-ret (p-con v) e x       = ≈-refl
  pu-ret (p-b f) e x         = pu-ret f tt x
  pu-ret (p-fst f) e x       = pu-ret f (proj₁ e) x
  pu-ret (p-snd f) e x       = pu-ret f (proj₂ e) x

  -- a still map's value: its parts may read the lent environment, by copying it
  stillV : ∀ {E A B} {t : Tm Γ E A B} → Still t → ⟦ E ⟧ → ⟦ A ⟧ → ⟦ B ⟧
  stillV (t-pure p) e x       = puV p x
  stillV t-copy e x           = e
  stillV (t-∘ f g) e x        = stillV f e (stillV g e x)
  stillV (t-⊗ f g) e (a , b)  = stillV f e a , stillV g e b
  stillV (t-b f) e x          = stillV f tt x
  stillV (t-fst f) e x        = stillV f (proj₁ e) x
  stillV (t-snd f) e x        = stillV f (proj₂ e) x

  still-ret : ∀ {E A B} {t : Tm Γ E A B} (s : Still t) e x → Lᶜ ρ t e x ≈ return∞ (stillV s e x)
  still-ret (t-pure p) e x      = pu-ret p e x
  still-ret t-copy e x          = ≈-refl
  still-ret (t-∘ f g) e x       = ≈-trans (>>=-cong (still-ret g e x) (λ _ → ≈-refl)) (≈-trans ret-bind (still-ret f e (stillV g e x)))
  still-ret (t-⊗ f g) e (a , b) =
    ≈-trans (>>=-cong (still-ret f e a) (λ _ → ≈-refl)) (≈-trans ret-bind (≈-trans (>>=-cong (still-ret g e b) (λ _ → ≈-refl)) ret-bind))
  still-ret (t-b f) e x         = still-ret f tt x
  still-ret (t-fst f) e x       = still-ret f (proj₁ e) x
  still-ret (t-snd f) e x       = still-ret f (proj₂ e) x

-- the parts of a still map are still
still-∘ : ∀ {Γ E A B C} {f : Tm Γ E B C} {g : Tm Γ E A B} → Still (f ∘l g) → Still f × Still g
still-∘ (t-pure (p-smc (s-∘ f g))) = t-pure (p-smc f) , t-pure (p-smc g)
still-∘ (t-pure (p-∘ f g))         = t-pure f , t-pure g
still-∘ (t-∘ f g)                  = f , g

still-⊗ : ∀ {Γ E A B C D} {f : Tm Γ E A B} {g : Tm Γ E C D} → Still (f ⊗l g) → Still f × Still g
still-⊗ (t-pure (p-smc (s-⊗ f g))) = t-pure (p-smc f) , t-pure (p-smc g)
still-⊗ (t-pure (p-⊗ f g))         = t-pure f , t-pure g
still-⊗ (t-⊗ f g)                  = f , g

still-b : ∀ {Γ E A B} {f : Tm Γ One A B} → Still (blift {E = E} f) → Still f
still-b (t-pure (p-smc (s-b f))) = t-pure (p-smc f)
still-b (t-pure (p-b f))         = t-pure f
still-b (t-b f)                  = f
