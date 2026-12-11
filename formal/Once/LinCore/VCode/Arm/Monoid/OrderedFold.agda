-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Monoid.OrderedFold — plan 0.159 T3b S4 (D768): ★ THE ARM'S REASSOCIATION, at the
-- operand order its op is written in (`hFirst`: the head first).
--
-- The image folds a list right, the op at each cell on the head and the rest's fold (`rfold`); the
-- arm's loop folds it left from the unit, the op at each cell on the head and the accumulator, in
-- the SAME operand order, and takes the constant the same way at the end (`lfold`, `addO`). With
-- the head first that is the loop of the opposite op, so the arm needs the op commutative as well
-- as associative: a `CommutativeMonoid`. Then both are `ForwardFold`'s.
------------------------------------------------------------------------

open import Level using (Level)
open import Data.Bool.Base using (Bool; true; false)
open import Data.List.Base using (List; []; _∷_)
open import Algebra.Bundles using (CommutativeMonoid)
import Once.LinCore.VCode.Arm.Monoid.ForwardFold
import Relation.Binary.Reasoning.Setoid

module Once.LinCore.VCode.Arm.Monoid.OrderedFold {c ℓ : Level} (M : CommutativeMonoid c ℓ) where

open CommutativeMonoid M
module F = Once.LinCore.VCode.Arm.Monoid.ForwardFold monoid
open Relation.Binary.Reasoning.Setoid setoid

-- the op, its operands in the algebra's order
addO : Bool → Carrier → Carrier → Carrier
addO true  h a = h ∙ a
addO false h a = a ∙ h

addO-∙ : ∀ hf h a → addO hf h a ≈ h ∙ a
addO-∙ true  h a = refl
addO-∙ false h a = comm a h

-- ★ the loop's left fold: the accumulator, then each head taken
lfold : Bool → Carrier → List Carrier → Carrier
lfold hf a []       = a
lfold hf a (h ∷ hs) = lfold hf (addO hf h a) hs

-- ★ the image's right fold: each head taken to the rest's fold, the constant at nil
rfold : Bool → Carrier → List Carrier → Carrier
rfold hf k []       = k
rfold hf k (h ∷ hs) = addO hf h (rfold hf k hs)

lfold-F : ∀ hf {a b} hs → a ≈ b → lfold hf a hs ≈ F.lfold b hs
lfold-F hf []       e = e
lfold-F hf {a} {b} (h ∷ hs) e = lfold-F hf hs (trans (addO-∙ hf h a) (trans (comm h a) (∙-congʳ e)))

rfold-F : ∀ hf k hs → rfold hf k hs ≈ F.rfold k hs
rfold-F hf k []       = refl
rfold-F hf k (h ∷ hs) = trans (addO-∙ hf h (rfold hf k hs)) (∙-congˡ (rfold-F hf k hs))

-- the order the fold is written in does not change it
rfold-hf : ∀ hf hf′ k hs → rfold hf k hs ≈ rfold hf′ k hs
rfold-hf hf hf′ k hs = trans (rfold-F hf k hs) (sym (rfold-F hf′ k hs))

-- ★★ THE REASSOCIATION: the loop from the unit, then the constant, is the image's fold
reassoc : ∀ hf k hs → addO hf k (lfold hf ε hs) ≈ rfold hf k hs
reassoc hf k hs = begin
  addO hf k (lfold hf ε hs)  ≈⟨ addO-∙ hf k _ ⟩
  k ∙ lfold hf ε hs          ≈⟨ ∙-congˡ (lfold-F hf hs refl) ⟩
  k ∙ F.lfold ε hs           ≈⟨ comm k _ ⟩
  F.lfold ε hs ∙ k           ≈⟨ F.reassoc k hs ⟩
  F.rfold k hs               ≈⟨ rfold-F hf k hs ⟨
  rfold hf k hs              ∎

-- … and at a constant that is the unit, the loop's accumulator itself
reassoc-unit : ∀ hf hs → lfold hf ε hs ≈ rfold hf ε hs
reassoc-unit hf hs = begin
  lfold hf ε hs              ≈⟨ identityˡ _ ⟨
  ε ∙ lfold hf ε hs          ≈⟨ addO-∙ hf ε _ ⟨
  addO hf ε (lfold hf ε hs)  ≈⟨ reassoc hf ε hs ⟩
  rfold hf ε hs              ∎
