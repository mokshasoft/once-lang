-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.CoreOpt.Structural — plan 0.159: ★ THE TERMS THAT EMIT NO EVENT BY THEIR FORM, as evidence.
--
--   * `Smc`: the symmetric monoidal structure alone (identity, composite, ⊗, associators, braiding, unitors,
--     lifts), every part of it.
--   * `Pure`: that, and what drops, injects or is a constant, over any part of the lent environment. An arm of
--     a select is such a term (`CoreOpt.KnownSelect`).
--   * `Still`: that, and a copy of the lent environment. What `CoreOpt.AccLoop` moves a call or an arm past: an
--     arm's closure is built over a copy of the algebra's environment, and the environment is dropped after.
--
-- Each returns a value at once; `Smc` and `Pure` read no lent value, `Still` may copy one (the same at every
-- round of a loop, whose environment is lent). Laws of the first two: `CoreOpt.StructuralLaws`.
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.CoreOpt.Structural (fmt : TargetNum) where

open import Data.Maybe.Base using (Maybe; just; nothing)
open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.CoreOpt.Rewrite fmt using (m1; m2)

data Smc {Γ : Cx} : ∀ {E T U} → Tm Γ E T U → Set where
  s-id : ∀ {E A} → Smc (lid {A = A} {E = E})
  s-∘  : ∀ {E A B C} {f : Tm Γ E B C} {g : Tm Γ E A B} → Smc f → Smc g → Smc (f ∘l g)
  s-⊗  : ∀ {E A B C D} {f : Tm Γ E A B} {g : Tm Γ E C D} → Smc f → Smc g → Smc (f ⊗l g)
  s-a  : ∀ {E A B C} → Smc (lassoc {A = A} {B} {C} {E = E})
  s-a⁻ : ∀ {E A B C} → Smc (lassoc⁻ {A = A} {B} {C} {E = E})
  s-sw : ∀ {E A B} → Smc (lswap {A = A} {B} {E = E})
  s-ρ  : ∀ {E A} → Smc (ρl {A = A} {E = E})
  s-ρ⁻ : ∀ {E A} → Smc (ρl⁻ {A = A} {E = E})
  s-λ  : ∀ {E A} → Smc (lul {A = A} {E = E})
  s-λ⁻ : ∀ {E A} → Smc (lul⁻ {A = A} {E = E})
  s-b  : ∀ {E A B} {f : Tm Γ One A B} → Smc f → Smc (blift {E = E} f)

smc? : ∀ {Γ E T U} (t : Tm Γ E T U) → Maybe (Smc t)
smc? lid       = just s-id
smc? (f ∘l g)  = m2 s-∘ (smc? f) (smc? g)
smc? (f ⊗l g)  = m2 s-⊗ (smc? f) (smc? g)
smc? lassoc    = just s-a
smc? lassoc⁻   = just s-a⁻
smc? lswap     = just s-sw
smc? ρl        = just s-ρ
smc? ρl⁻       = just s-ρ⁻
smc? lul       = just s-λ
smc? lul⁻      = just s-λ⁻
smc? (blift f) = m1 s-b (smc? f)
{-# CATCHALL #-}
smc? t         = nothing

data Pure {Γ : Cx} : ∀ {E A B} → Tm Γ E A B → Set where
  p-smc  : ∀ {E A B} {t : Tm Γ E A B} → Smc t → Pure t
  p-∘    : ∀ {E A B C} {f : Tm Γ E B C} {g : Tm Γ E A B} → Pure f → Pure g → Pure (f ∘l g)
  p-⊗    : ∀ {E A B C D} {f : Tm Γ E A B} {g : Tm Γ E C D} → Pure f → Pure g → Pure (f ⊗l g)
  p-drop : ∀ {E A} → Pure (drop {A = A} {E = E})
  p-inl  : ∀ {E A B} → Pure (linl {A = A} {B} {E = E})
  p-inr  : ∀ {E A B} → Pure (linr {A = A} {B} {E = E})
  p-con  : ∀ {E b} v → Pure (lconst {b = b} {E = E} v)
  p-b    : ∀ {E A B} {f : Tm Γ One A B} → Pure f → Pure (blift {E = E} f)
  p-fst  : ∀ {E₁ E₂ A B} {f : Tm Γ E₁ A B} → Pure f → Pure (bfst {E₂ = E₂} f)
  p-snd  : ∀ {E₁ E₂ A B} {f : Tm Γ E₂ A B} → Pure f → Pure (bsnd {E₁ = E₁} f)

pure? : ∀ {Γ E A B} (t : Tm Γ E A B) → Maybe (Pure t)
pure? lid        = just (p-smc s-id)
pure? (f ∘l g)   = m2 p-∘ (pure? f) (pure? g)
pure? (f ⊗l g)   = m2 p-⊗ (pure? f) (pure? g)
pure? ρl         = just (p-smc s-ρ)
pure? ρl⁻        = just (p-smc s-ρ⁻)
pure? lul        = just (p-smc s-λ)
pure? lul⁻       = just (p-smc s-λ⁻)
pure? lassoc     = just (p-smc s-a)
pure? lassoc⁻    = just (p-smc s-a⁻)
pure? lswap      = just (p-smc s-sw)
pure? drop       = just p-drop
pure? linl       = just p-inl
pure? linr       = just p-inr
pure? (lconst v) = just (p-con v)
pure? (blift t)  = m1 p-b (pure? t)
pure? (bfst t)   = m1 p-fst (pure? t)
pure? (bsnd t)   = m1 p-snd (pure? t)
{-# CATCHALL #-}
pure? t          = nothing

data Still {Γ : Cx} : ∀ {E A B} → Tm Γ E A B → Set where
  t-pure : ∀ {E A B} {t : Tm Γ E A B} → Pure t → Still t
  t-copy : ∀ {E} → Still (bcopy {E = E})
  t-∘    : ∀ {E A B C} {f : Tm Γ E B C} {g : Tm Γ E A B} → Still f → Still g → Still (f ∘l g)
  t-⊗    : ∀ {E A B C D} {f : Tm Γ E A B} {g : Tm Γ E C D} → Still f → Still g → Still (f ⊗l g)
  t-b    : ∀ {E A B} {f : Tm Γ One A B} → Still f → Still (blift {E = E} f)
  t-fst  : ∀ {E₁ E₂ A B} {f : Tm Γ E₁ A B} → Still f → Still (bfst {E₂ = E₂} f)
  t-snd  : ∀ {E₁ E₂ A B} {f : Tm Γ E₂ A B} → Still f → Still (bsnd {E₁ = E₁} f)

still? : ∀ {Γ E A B} (t : Tm Γ E A B) → Maybe (Still t)
still? bcopy     = just t-copy
still? (f ∘l g)  = m2 t-∘ (still? f) (still? g)
still? (f ⊗l g)  = m2 t-⊗ (still? f) (still? g)
still? (blift f) = m1 t-b (still? f)
still? (bfst f)  = m1 t-fst (still? f)
still? (bsnd f)  = m1 t-snd (still? f)
{-# CATCHALL #-}
still? t         = m1 t-pure (pure? t)
