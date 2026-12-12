-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Compile.FrameSize — a frame rounded up, so that the
-- stack pointer inside it is aligned (plan 0.111 S2.4b, D772).
--
-- A function is entered `l` words below an aligned address (a call's return
-- word: 1; `main`, which the Host starts: 0). `round a l n` is the least frame
-- of at least `n` words with `l + frame` a multiple of `suc a` words. `suc a`
-- is what the target's external calls need (`Convention.sp-align-words`).
-- Opaque: its readers use the two facts, never its digits.
------------------------------------------------------------------------

module Once.LinCore.VCode.Compile.FrameSize where

open import Data.Nat.Base using (ℕ; suc; _+_; _*_; _∸_; _≤_; s≤s⁻¹)
open import Data.Nat.DivMod using (_/_; _%_; m≡m%n+[m/n]*n; m%n<n)
open import Data.Nat.Properties
  using (≤-trans; ≤-reflexive; +-monoˡ-≤; +-comm; +-cancelˡ-≤; m≤m+n; m+[n∸m]≡n)
open import Data.Product.Base using (Σ; _,_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)

private
  -- the multiple of `suc a` at or above `m`
  up : ℕ → ℕ → ℕ
  up a m = (m + a) / suc a * suc a

  up-≥ : ∀ a m → m ≤ up a m
  up-≥ a m = +-cancelˡ-≤ a m (up a m)
    (≤-trans (≤-reflexive (trans (+-comm a m) (m≡m%n+[m/n]*n (m + a) (suc a))))
             (+-monoˡ-≤ (up a m) (s≤s⁻¹ (m%n<n (m + a) (suc a)))))

opaque
  round : (a l n : ℕ) → ℕ
  round a l n = up a (l + n) ∸ l

  -- it holds what it must
  round-≥ : ∀ a l n → n ≤ round a l n
  round-≥ a l n = +-cancelˡ-≤ l n (round a l n)
    (subst (l + n ≤_) (sym (m+[n∸m]≡n (≤-trans (m≤m+n l n) (up-≥ a (l + n))))) (up-≥ a (l + n)))

  -- and it is aligned
  round-aligned : ∀ a l n → Σ ℕ (λ k → l + round a l n ≡ k * suc a)
  round-aligned a l n = (l + n + a) / suc a , m+[n∸m]≡n (≤-trans (m≤m+n l n) (up-≥ a (l + n)))
