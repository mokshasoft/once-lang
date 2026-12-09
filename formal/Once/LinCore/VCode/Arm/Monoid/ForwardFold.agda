-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Monoid.ForwardFold (was `FoldMonoid`, T4b) — plan 0.159 R2b (D685): ★ A RIGHT FOLD IS A
-- FORWARD LOOP, IN ANY MONOID. The image folds a list right, `x₁ ∙ (x₂ ∙
-- (… ∙ c))` (the cata's algebra on the way back); a forward loop folds it
-- left from the unit and adds the constant last, `((ε ∙ x₁) ∙ x₂ …) ∙ c`.
-- They agree by associativity and the unit alone: no commutativity. The
-- algebra with the accumulator first (`rest ∙ x`) is the same fold in the
-- opposite monoid. Instances: the target's wrapping words under `⊕` (equal
-- after `norm`), and any other associative block a recogniser accepts.
------------------------------------------------------------------------

open import Level using (Level)
open import Data.List using (List; []; _∷_)
open import Algebra.Bundles using (Monoid)
import Relation.Binary.Reasoning.Setoid

module Once.LinCore.VCode.Arm.Monoid.ForwardFold {c ℓ : Level} (M : Monoid c ℓ) where

open Monoid M

-- the image's right fold: each element added to the rest's fold, the constant at the end
rfold : Carrier → List Carrier → Carrier
rfold k []       = k
rfold k (x ∷ xs) = x ∙ rfold k xs

-- the loop's left fold: the accumulator, then each element added on its right
lfold : Carrier → List Carrier → Carrier
lfold a []       = a
lfold a (x ∷ xs) = lfold (a ∙ x) xs

open Relation.Binary.Reasoning.Setoid setoid

-- the loop from any accumulator: the accumulator times the right fold
lfold-rfold : ∀ a k xs → lfold a xs ∙ k ≈ a ∙ rfold k xs
lfold-rfold a k []       = refl
lfold-rfold a k (x ∷ xs) = begin
  lfold (a ∙ x) xs ∙ k   ≈⟨ lfold-rfold (a ∙ x) k xs ⟩
  (a ∙ x) ∙ rfold k xs   ≈⟨ assoc a x (rfold k xs) ⟩
  a ∙ (x ∙ rfold k xs)   ∎

-- ★★ THE REASSOCIATION: the loop from the unit, then the constant, is the right fold
reassoc : ∀ k xs → lfold ε xs ∙ k ≈ rfold k xs
reassoc k xs = begin
  lfold ε xs ∙ k   ≈⟨ lfold-rfold ε k xs ⟩
  ε ∙ rfold k xs   ≈⟨ identityˡ (rfold k xs) ⟩
  rfold k xs       ∎
