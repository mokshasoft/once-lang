-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.Core.BoolSwap — plan 0.159 bool L1, PROTOTYPE (unproved): THE BRAIDING OF `Bool`.
--
-- `[inr , inl] : One ⊕ One → One ⊕ One`, the coproduct's symmetry on `Bool` (negation). A case, but no
-- branch: its value is its argument's tag flipped. The image compiles it as one step (`Image.Machine`'s
-- `compᴵ`, a `prim`; no continuation copied into two arms), the lowering as `vz` (`out-z`), and a body
-- with it is still branch-free (`CoreOpt.KnownClosure.branchFree`). One view, read by the three.
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.Core.BoolSwap (fmt : TargetNum) where

open import Data.Bool using (Bool; true; false; _∧_)
open import Data.Maybe using (Maybe; just; nothing)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Once.LinCore.Core.Syntax fmt

-- whether a case's arms are `inr`, `inl` on `Bool` (a view: the types, the arms tested by `isInr`/`isInl`;
-- a constant type in a constructor's index trips the split on `Tm`)
data SwapV {Γ : Cx} {E : LTy} : ∀ {A B C} → Tm Γ E A C → Tm Γ E B C → Set where
  sw  : ∀ {f : Tm Γ E One (One ⊕t One)} {g : Tm Γ E One (One ⊕t One)} → SwapV f g
  nsw : ∀ {A B C} {f : Tm Γ E A C} {g : Tm Γ E B C} → SwapV f g

isInr isInl : ∀ {Γ E A C} → Tm Γ E A C → Bool
isInr linr = true
{-# CATCHALL #-}
isInr t    = false
isInl linl = true
{-# CATCHALL #-}
isInl t    = false

isOne : (X : LTy) → Maybe (X ≡ One)
isOne One = just refl
{-# CATCHALL #-}
isOne X   = nothing

isBool : (X : LTy) → Maybe (X ≡ (One ⊕t One))
isBool (One ⊕t One) = just refl
{-# CATCHALL #-}
isBool X            = nothing

swT : ∀ {Γ E A B C} {f : Tm Γ E A C} {g : Tm Γ E B C} → Bool → Maybe (A ≡ One) → Maybe (B ≡ One) → Maybe (C ≡ (One ⊕t One)) → SwapV f g
swT true (just refl) (just refl) (just refl) = sw
{-# CATCHALL #-}
swT b a b′ c = nsw

swapV : ∀ {Γ E A B C} (f : Tm Γ E A C) (g : Tm Γ E B C) → SwapV f g
swapV {A = A} {B} {C} f g = swT (isInr f ∧ isInl g) (isOne A) (isOne B) (isBool C)

isSwap : ∀ {Γ E A B C} {f : Tm Γ E A C} {g : Tm Γ E B C} → SwapV f g → Bool
isSwap sw  = true
isSwap nsw = false

-- the braiding, at any lent context
bswap : ∀ {Γ E} → Tm Γ E (One ⊕t One) (One ⊕t One)
bswap = lcase linr linl
