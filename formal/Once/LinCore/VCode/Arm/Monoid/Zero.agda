-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Monoid.Zero — plan 0.159 T3b S6b (D768; docs/design/t3b/design.md §5):
-- ★ THE EARLY EXIT AT A LEFT ZERO. A borrowed fold's loop may stop where its accumulator is a
-- left zero `z` of the monoid (stdlib `Algebra.Definitions.LeftZero`): whatever the rest of the
-- list is, the right fold the image computes is `z`. The op form's loop holds the accumulator
-- (`zero-exit`); the case form's holds none, its invariant being that the prefix walked is all
-- units (`All (_≈ ε) pre`), so the head that is `z` decides (`zero-at`). Owned folds do not exit
-- (the rest is freed anyway, the user 2026-12-09): this is the borrowed loops' one extra case.
------------------------------------------------------------------------

open import Level using (Level)
open import Data.List using (List; []; _∷_; _++_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Algebra.Bundles using (Monoid)
open import Algebra.Definitions using (LeftZero)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; cong)
import Relation.Binary.PropositionalEquality.Core
import Relation.Binary.Reasoning.Setoid

module Once.LinCore.VCode.Arm.Monoid.Zero {c ℓ : Level} (M : Monoid c ℓ) where

open Monoid M
open import Once.LinCore.VCode.Arm.Monoid.ForwardFold M using (rfold; lfold; reassoc)

open Relation.Binary.Reasoning.Setoid setoid

-- the right fold of a concatenation: the prefix folded onto the rest's fold
rfold-++ : ∀ k pre rest → rfold k (pre ++ rest) ≡ rfold (rfold k rest) pre
rfold-++ k []        rest = Relation.Binary.PropositionalEquality.Core.refl
rfold-++ k (x ∷ pre) rest = cong (x ∙_) (rfold-++ k pre rest)

-- ★ the op form: the loop's accumulator after `pre` is the zero, so the whole fold is
zero-exit : ∀ {z} → LeftZero _≈_ z _∙_ → ∀ k pre rest → lfold ε pre ≈ z → rfold k (pre ++ rest) ≈ z
zero-exit {z} lz k pre rest acc = begin
  rfold k (pre ++ rest)        ≡⟨ rfold-++ k pre rest ⟩
  rfold (rfold k rest) pre     ≈⟨ sym (reassoc (rfold k rest) pre) ⟩
  lfold ε pre ∙ rfold k rest   ≈⟨ ∙-congʳ acc ⟩
  z ∙ rfold k rest             ≈⟨ lz (rfold k rest) ⟩
  z                            ∎

-- a prefix of units folds to the unit
units-ε : ∀ {pre} → All (_≈ ε) pre → ∀ a → lfold a pre ≈ a
units-ε []         a = refl
units-ε {x ∷ xs} (u ∷ us) a = begin
  lfold (a ∙ x) xs ≈⟨ units-ε us (a ∙ x) ⟩
  a ∙ x           ≈⟨ ∙-congˡ u ⟩
  a ∙ ε           ≈⟨ identityʳ a ⟩
  a               ∎

-- ★ the case form: every element walked was the unit and the head is the zero
zero-at : ∀ {z} → LeftZero _≈_ z _∙_ → ∀ k {pre} → All (_≈ ε) pre → ∀ rest → rfold k (pre ++ z ∷ rest) ≈ z
zero-at {z} lz k {pre} us rest = begin
  rfold k (pre ++ z ∷ rest)            ≡⟨ rfold-++ k pre (z ∷ rest) ⟩
  rfold (z ∙ rfold k rest) pre         ≈⟨ sym (reassoc (z ∙ rfold k rest) pre) ⟩
  lfold ε pre ∙ (z ∙ rfold k rest)     ≈⟨ ∙-congʳ (units-ε us ε) ⟩
  ε ∙ (z ∙ rfold k rest)               ≈⟨ identityˡ _ ⟩
  z ∙ rfold k rest                     ≈⟨ lz (rfold k rest) ⟩
  z                                    ∎
