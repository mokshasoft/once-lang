-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.ArchCorrectness.FlatCore.ExternalMove (plan 0.111 S4 (c))
--
-- THE STATE AT AN EXTERNAL CALL: the caller's, past the move of a block
-- answer's destination into the convention's `dst` register (and of the
-- argument into its `arg`, where the correspondence has it elsewhere). `P` are
-- the correspondence's registers (`xreg` reads them), `Reg` the convention's.
------------------------------------------------------------------------

open import Data.Nat.Base using (ℕ)
open import Once.Spec.ABI using (Machine; Convention; module Machine; module Convention)
open import Once.Adequacy.ArchCorrectness.FlatCore.RegRoles using (RegRoles; module RegRoles; role-out; role-in1; Clob)

module Once.Adequacy.ArchCorrectness.FlatCore.ExternalMove
  {Reg P : Set} (M : Machine Reg) (κ : Convention Reg) (roles : RegRoles P) (xreg : Machine.State M → P → ℕ) where

open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product.Base using (Σ; _×_)
open import Relation.Nullary.Negation.Core using (¬_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
open import Once.Spec.Signature using (BTy)
open import Once.Spec.ABI using (place; by-ref)
open Machine M using (State; reg; load)
open Convention κ using (arg; dst; preserved)
open RegRoles roles using (reg-of; Realised; in1-reg; out-reg)

-- the roles a call keeps are read off registers a callee saves; not the caller-saved block's `Gp` (`Clob n`, D790)
-- a register of the lowering's is one of the convention's preserved registers
SavedReg : P → Set
SavedReg q = Σ Reg λ r → (r ∈ preserved) × (∀ s → xreg s q ≡ reg s r)

Saved : ℕ → Set
Saved n = ∀ ρ → Realised ρ → ¬ (ρ ≡ role-out) → ¬ (ρ ≡ role-in1) → ¬ Clob n ρ → SavedReg (reg-of ρ)

record Moved (b : BTy) (s s₁ : State) : Set where
  field
    mo-reg : ∀ {r} → r ∈ preserved → reg s₁ r ≡ reg s r
    mo-arg : reg s₁ arg ≡ xreg s in1-reg
    mo-mem : ∀ x → load s₁ x ≡ load s x
    mo-dst : place b ≡ by-ref → reg s₁ dst ≡ xreg s out-reg
