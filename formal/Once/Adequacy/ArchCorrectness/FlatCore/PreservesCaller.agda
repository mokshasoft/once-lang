-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.ArchCorrectness.FlatCore.PreservesCaller (plan 0.111 S4 (c))
--
-- WHAT THE GENERATED CODE NEEDS OF A CALL THAT RETURNED: its role registers
-- kept (all but the two the call uses), and every word of its memory that it may
-- read again. `CalleeFrame` has it from the contract (`Spec.ABI.Call.Frame`);
-- `ExternalCall` needs no more than it.
------------------------------------------------------------------------

open import Data.Nat.Base using (ℕ; _*_; _<_; _≤_)
open import Data.Bool.Base using (Bool)
open import Data.Maybe.Base using (Maybe)
open import Once.Adequacy.ArchCorrectness.FlatCore.RegRoles using (RegRoles; module RegRoles; role-out; role-in1; Clob)

module Once.Adequacy.ArchCorrectness.FlatCore.PreservesCaller
  (slot-size : ℕ) (Reg : Set) (roles : RegRoles Reg)
  (State : Set) (rreg : State → Reg → ℕ) (memory : State → (ℕ → Maybe ℕ)) (xhalted : State → Bool)
  (sclob : ℕ)   -- the caller-saved block: its `Gp` need not be kept (D790)
  where

open import Data.Product.Base using (Σ; _×_)
open import Data.Sum.Base using (_⊎_)
open import Relation.Nullary.Negation.Core using (¬_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
open RegRoles roles using (reg-of; sp-reg; Realised)

-- the words the caller may read again after a call made with the stack pointer
-- at `sp`: the heap's, below `front`, and the stack's from `sp` to the loader's `top`
CallerWord : ℕ → ℕ → ℕ → ℕ → Set
CallerWord front sp top a = Σ ℕ (λ k → a ≡ k * slot-size) × ((a < front) ⊎ ((sp ≤ a) × (a ≤ top)))

-- `D`: the words the call may write besides its own window (a block answer's)
record PreservesCaller (front top : ℕ) (D : ℕ → Set) (s s′ : State) : Set where
  field
    pv-role : ∀ ρ → {Realised ρ} → ¬ (ρ ≡ role-out) → ¬ (ρ ≡ role-in1) → ¬ Clob sclob ρ → rreg s′ (reg-of ρ) ≡ rreg s (reg-of ρ)
    pv-mem  : ∀ a → CallerWord front (rreg s sp-reg) top a → ¬ D a → memory s′ a ≡ memory s a
