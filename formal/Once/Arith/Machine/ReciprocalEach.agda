-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Arith.Machine.ReciprocalEach — plan 0.159 P1: every instruction of a division by a literal is one of the
-- arch record's (for a property of the arch's instructions: "no label", "no symbol"), as `TwoAddr.Only`.
------------------------------------------------------------------------

open import Once.Arith.Machine.Reciprocal using (ReciprocalArch; module Divide; reciprocal)

module Once.Arith.Machine.ReciprocalEach (A : ReciprocalArch) (P : ReciprocalArch.Ins A → Set) where

open import Data.Nat.Base using (ℕ; zero; suc; _^_; _∸_; _≤ᵇ_)
open import Data.Bool.Base using (Bool; true; false; if_then_else_; _∨_)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.All.Properties using (++⁺)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open ReciprocalArch A
open Divide A

record Each : Set where
  field
    mr : ∀ d s → P (movR d s)
    mn : ∀ d n → P (movN d n)
    mh : ∀ a → P (mulHi a)
    sb : ∀ d s → P (subR d s)
    ad : ∀ d a b → P (addR d a b)
    sr : ∀ d n → P (sarN d n)
    ml : ∀ d a n → P (mulN d a n)

module Only (E : Each) where
  open Each E

  private
    either : ∀ b {xs ys} → All P xs → All P ys → All P (if b then xs else ys)
    either true  x y = x
    either false x y = y

    mvR-all : ∀ d s → All P (mvR d s)
    mvR-all d s = either (eqR d s) [] (mr d s ∷ [])

    sarS-all : ∀ r s → All P (sarS r s)
    sarS-all r zero    = []
    sarS-all r (suc s) = sr r (suc s) ∷ []

    signed-all : ∀ q o a s → All P (signed q o a s)
    signed-all q o a s = mr o a ∷ sr o (bits ∸ 1) ∷ ++⁺ (sarS-all q s) (sb q o ∷ [])

    answer-all : ∀ t q o a n r → All P (answer t q o a n r)
    answer-all t q o a n false = mvR-all t q
    answer-all t q o a n true  = ml o q n ∷ either (eqR t o) (sb a o ∷ mvR-all t a) (++⁺ (mvR-all t a) (sb t o ∷ []))

    quotient-all : ∀ t a n r M s → All P (quotient t a n r (M , s))
    quotient-all t a n r M s = mn lo M ∷ mh a ∷
      either (2 ^ (bits ∸ 1) ≤ᵇ M) (ad lo hi a ∷ ++⁺ (signed-all lo hi a s) (answer-all t lo hi a n r))
                                   (++⁺ (signed-all hi lo a s) (answer-all t hi lo a n r))

  divide-all : ∀ t a n r → All P (divide t a n r)
  divide-all t a zero          r     = []
  divide-all t a (suc zero)    false = mvR-all t a
  divide-all t a (suc zero)    true  = mn t 0 ∷ []
  divide-all t a (suc (suc m)) r     =
    let M = proj₁ (reciprocal bits (suc m)) ; s = proj₂ (reciprocal bits (suc m)) ; n = suc (suc m)
    in either (eqR a lo ∨ eqR a hi ∨ eqR t lo ∨ eqR t hi) (++⁺ (mvR-all tmp a) (quotient-all t tmp n r M s)) (quotient-all t a n r M s)
