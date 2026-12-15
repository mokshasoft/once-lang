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

open import Data.Bool using (Bool; true; false)
open import Data.Maybe using (Maybe; just; nothing)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Once.LinCore.Core.Syntax fmt

-- an arm that is `inr` / `inl` (a view: matching it gives the arm; a `Tm` is split at generic indices only —
-- a constant type in a constructor's index trips the split)
data IsInr {Γ : Cx} {E : LTy} : ∀ {A C} → Tm Γ E A C → Set where
  is-inr : ∀ {A B} → IsInr (linr {A = A} {B = B} {E = E})

data IsInl {Γ : Cx} {E : LTy} : ∀ {A C} → Tm Γ E A C → Set where
  is-inl : ∀ {A B} → IsInl (linl {A = A} {B = B} {E = E})

-- whether a case's arms are `inr`, `inl` on `Bool`: the types, and the arms' views
data SwapV {Γ : Cx} {E : LTy} : ∀ {A B C} → Tm Γ E A C → Tm Γ E B C → Set where
  sw  : ∀ {f : Tm Γ E One (One ⊕t One)} {g : Tm Γ E One (One ⊕t One)} → IsInr f → IsInl g → SwapV f g
  nsw : ∀ {A B C} {f : Tm Γ E A C} {g : Tm Γ E B C} → SwapV f g

isInr? : ∀ {Γ E A C} (t : Tm Γ E A C) → Maybe (IsInr t)
isInr? linr = just is-inr
{-# CATCHALL #-}
isInr? t    = nothing

isInl? : ∀ {Γ E A C} (t : Tm Γ E A C) → Maybe (IsInl t)
isInl? linl = just is-inl
{-# CATCHALL #-}
isInl? t    = nothing

isOne : (X : LTy) → Maybe (X ≡ One)
isOne One = just refl
{-# CATCHALL #-}
isOne X   = nothing

isBool : (X : LTy) → Maybe (X ≡ (One ⊕t One))
isBool (One ⊕t One) = just refl
{-# CATCHALL #-}
isBool X            = nothing

swT : ∀ {Γ E A B C} {f : Tm Γ E A C} {g : Tm Γ E B C} → Maybe (IsInr f) → Maybe (IsInl g)
    → Maybe (A ≡ One) → Maybe (B ≡ One) → Maybe (C ≡ (One ⊕t One)) → SwapV f g
swT (just i) (just j) (just refl) (just refl) (just refl) = sw i j
{-# CATCHALL #-}
swT i j a b c = nsw

swapV : ∀ {Γ E A B C} (f : Tm Γ E A C) (g : Tm Γ E B C) → SwapV f g
swapV {A = A} {B} {C} f g = swT (isInr? f) (isInl? g) (isOne A) (isOne B) (isBool C)

isSwap : ∀ {Γ E A B C} {f : Tm Γ E A C} {g : Tm Γ E B C} → SwapV f g → Bool
isSwap (sw _ _) = true
isSwap nsw = false

-- the braiding, at any lent context
bswap : ∀ {Γ E} → Tm Γ E (One ⊕t One) (One ⊕t One)
bswap = lcase linr linl
