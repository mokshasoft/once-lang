-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.ArchCorrectness.FlatCore.ExternalMove (plan 0.111 S4 (c))
--
-- THE STATE AT AN EXTERNAL CALL: the caller's, past the move of a block
-- answer's destination into the convention's `dst` register.
------------------------------------------------------------------------

open import Once.Spec.ABI using (Machine; Convention; module Machine; module Convention)
open import Once.Adequacy.ArchCorrectness.FlatCore.RegRoles using (RegRoles; module RegRoles)

module Once.Adequacy.ArchCorrectness.FlatCore.ExternalMove
  {Reg : Set} (M : Machine Reg) (κ : Convention Reg) (roles : RegRoles Reg) where

open import Relation.Nullary.Negation.Core using (¬_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
open import Once.Spec.Signature using (BTy)
open import Once.Spec.ABI using (place; by-ref)
open Machine M using (State; reg; load)
open Convention κ using (dst)
open RegRoles roles using (out-reg)

record Moved (b : BTy) (s s₁ : State) : Set where
  field
    mo-reg : ∀ r → ¬ (r ≡ dst) → reg s₁ r ≡ reg s r
    mo-mem : ∀ x → load s₁ x ≡ load s x
    mo-dst : place b ≡ by-ref → reg s₁ dst ≡ reg s out-reg
