-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Arith.Machine.Reciprocal — plan 0.159 C11: a signed word divided by a literal `n` without a divide: the
-- high word of its product with `n`'s reciprocal `M = 2^(W+s) / n + 1`, shifted right by `s`, plus 1 for a
-- negative dividend (`W` the word's bits). `s` is the least shift whose error `M·n − 2^(W+s)` is at most
-- `2^(s+1)`: then `|a| ≤ 2^(W−1)` keeps the error below one `n`-th and the quotient is exact. A `M` of `2^(W−1)`
-- or more is negative as a signed word: the dividend is added back to the product's high word.
-- The remainder is `a − q·n`.
------------------------------------------------------------------------

module Once.Arith.Machine.Reciprocal where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _∸_; _^_; _/_; _≤ᵇ_)
open import Data.Bool.Base using (Bool; true; false; if_then_else_; _∨_)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Product.Base using (_×_; _,_)

-- the reciprocal of `suc m` at `bits` and the shift `s`
recipAt : ℕ → ℕ → ℕ → ℕ
recipAt bits m s = suc (2 ^ (bits + s) / suc m)

-- the least shift from `s` on whose error is small enough (the rounds: the shift is below the divisor's bits)
recipFrom : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
recipFrom bits m zero    s = recipAt bits m s , s
recipFrom bits m (suc r) s =
  if (recipAt bits m s * suc m ∸ 2 ^ (bits + s)) ≤ᵇ 2 ^ suc s then (recipAt bits m s , s) else recipFrom bits m r (suc s)

-- the reciprocal of `suc m` at `bits` and its shift
reciprocal : ℕ → ℕ → ℕ × ℕ
reciprocal bits m = recipFrom bits m bits 0

-- what a target supplies: its word's bits; the product's registers (`mulHi a`: `hi:lo := lo · a`, signed), one
-- more it may write; and its instructions
record ReciprocalArch : Set₁ where
  field
    Reg Ins  : Set
    eqR      : Reg → Reg → Bool
    bits     : ℕ
    lo hi tmp : Reg
    movR     : Reg → Reg → Ins             -- `d := s`
    movN     : Reg → ℕ → Ins
    mulHi    : Reg → Ins
    subR     : Reg → Reg → Ins             -- `d := d − s`
    addR     : Reg → Reg → Reg → Ins       -- `d := a + b`
    sarN     : Reg → ℕ → Ins               -- `d := d >> n`, signed
    -- `d := a · n`
    mulN     : Reg → Reg → ℕ → Ins

module Divide (A : ReciprocalArch) where
  open ReciprocalArch A

  mvR : Reg → Reg → List Ins
  mvR d s = if eqR d s then [] else movR d s ∷ []

  sarS : Reg → ℕ → List Ins
  sarS r zero    = []
  sarS r (suc s) = sarN r (suc s) ∷ []

  -- `q := (the high word >> s) + (a < 0)`, over `o`
  signed : Reg → Reg → Reg → ℕ → List Ins
  signed q o a s = movR o a ∷ sarN o (bits ∸ 1) ∷ sarS q s ++ subR q o ∷ []

  -- `t := q`, or the remainder `a − q·n` (`o` the product's other register; where `t` is it, formed in `a`, then the copy)
  answer : Reg → Reg → Reg → Reg → ℕ → Bool → List Ins
  answer t q o a n false = mvR t q
  answer t q o a n true  = mulN o q n ∷ (if eqR t o then subR a o ∷ mvR t a else mvR t a ++ subR t o ∷ [])

  quotient : Reg → Reg → ℕ → Bool → ℕ × ℕ → List Ins
  quotient t a n rem (M , s) = movN lo M ∷ mulHi a ∷
    (if 2 ^ (bits ∸ 1) ≤ᵇ M
     then addR lo hi a ∷ signed lo hi a s ++ answer t lo hi a n rem
     else signed hi lo a s ++ answer t hi lo a n rem)

  -- ★ `t := a / n` or `a % n` (`n ≥ 1`; `a` is copied where the product's registers hold it or take `t`)
  divide : Reg → Reg → ℕ → Bool → List Ins
  divide t a zero          rem   = []
  divide t a (suc zero)    false = mvR t a
  divide t a (suc zero)    true  = movN t 0 ∷ []
  divide t a (suc (suc m)) rem   =
    if eqR a lo ∨ eqR a hi ∨ eqR t lo ∨ eqR t hi
    then mvR tmp a ++ quotient t tmp (suc (suc m)) rem (reciprocal bits (suc m))
    else quotient t a (suc (suc m)) rem (reciprocal bits (suc m))
