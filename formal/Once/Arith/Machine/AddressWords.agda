-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Arith.Machine.AddressWords — plan 0.159 P1: the word an address form (x86's `lea k(b,i,s)`:
-- `b + i·s + k`) computes, as the sum or the product it is emitted for.
------------------------------------------------------------------------

open import Data.Nat.Base using (ℕ; suc; _+_; _*_; _<_)

module Once.Arith.Machine.AddressWords (bits : ℕ) where

open import Data.Nat.Properties using (+-identityʳ; *-identityʳ; *-suc)
open import Data.Nat.DivMod using (%-distribˡ-*; m%n%n≡m%n)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; sym; trans)
open import Once.Spec.Word using (module Width)
import Once.Word

open Width bits

private
  module L = Once.Word.WidthLaws bits

⊗-normʳ : ∀ x y → x ⊗ norm y ≡ norm (x * y)
⊗-normʳ x y = trans (%-distribˡ-* x (norm y) modulus)
                (trans (cong (λ z → norm (norm x * z)) (m%n%n≡m%n y modulus)) (sym (%-distribˡ-* x y modulus)))

-- a word and nothing
⊕-0 : ∀ w → w < modulus → w ⊕ norm 0 ≡ w
⊕-0 w lt = trans (L.⊕-normʳ w 0) (trans (cong norm (+-identityʳ w)) (L.norm-id lt))

-- `b + i·1`
sum-1 : ∀ x y → x ⊕ y ⊗ norm 1 ≡ x ⊕ y
sum-1 x y = trans (cong (x ⊕_) (trans (⊗-normʳ y 1) (cong norm (*-identityʳ y)))) (L.⊕-normʳ x y)

-- `b + i·1 + 0`
sum-form : ∀ x y → x ⊕ y ⊗ norm 1 ⊕ norm 0 ≡ x ⊕ y
sum-form x y = trans (⊕-0 (x ⊕ y ⊗ norm 1) (L.norm-range (x + y ⊗ norm 1))) (sum-1 x y)

-- `b + i·1 + k`
sum-k-form : ∀ x y k → x ⊕ y ⊗ norm 1 ⊕ norm k ≡ x ⊕ y ⊕ norm k
sum-k-form x y k = cong (_⊕ norm k) (sum-1 x y)

-- `a + a·p` is `a·(1+p)`
scale-form : ∀ x p → x ⊕ x ⊗ norm p ≡ x ⊗ norm (suc p)
scale-form x p = trans (cong (x ⊕_) (⊗-normʳ x p))
                   (trans (L.⊕-normʳ x (x * p)) (trans (cong norm (sym (*-suc x p))) (sym (⊗-normʳ x (suc p)))))
