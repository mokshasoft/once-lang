-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Memory.StackSlots
--
-- Stack slot addressing derived from StackGrowth interface.
--
-- This module is PARAMETERIZED over:
--   - MemoryLayout: for StackPointer (which needs InStack)
--   - StackGrowth: for slot address computation
--
-- Provides:
--   - slot-addr: compute address of slot k in frame
--   - Distinctness lemmas for slots and frames
------------------------------------------------------------------------

open import Once.Memory.MemoryLayoutSemantics
  using (MemoryLayout; StackGrowth; Addr)

module Once.Memory.StackSlots
  (layout : MemoryLayout)
  (sg : StackGrowth)
  where

open import Data.Nat.Base using (ℕ; zero)
open import Data.Nat.Properties using (≤-irrelevant)
open import Data.Product.Base using (_,_)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; sym; subst; refl; cong₂)
open import Relation.Nullary using (yes; no)
import Data.Nat.Properties as ℕP

-- Import Regions for InStack and StackAddr
import Once.Memory.Regions
module Regions = Once.Memory.Regions layout
  using (InStack)
open Regions
  using (InStack)

------------------------------------------------------------------------
-- Stack Address Type (bundled with region proof)
------------------------------------------------------------------------

-- | Stack address: in stack region by construction
record StackAddr : Set where
  constructor stack-addr
  field
    addr : Addr
    in-stack : InStack addr

open StackAddr

-- | StackPointer is an alias for StackAddr
StackPointer : Set
StackPointer = StackAddr

-- | The region proof carries no information: two stack addresses are equal
-- when their addresses are.
InStack-irrelevant : ∀ {a} (p q : InStack a) → p ≡ q
InStack-irrelevant (p₁ , p₂) (q₁ , q₂) = cong₂ _,_ (≤-irrelevant p₁ q₁) (≤-irrelevant p₂ q₂)

stack-addr-inj : ∀ {f₁ f₂ : StackAddr} → addr f₁ ≡ addr f₂ → f₁ ≡ f₂
stack-addr-inj {f₁} {f₂} refl with InStack-irrelevant (in-stack f₁) (in-stack f₂)
... | refl = refl

_≟SP_ : DecidableEquality StackPointer
f₁ ≟SP f₂ with addr f₁ ℕP.≟ addr f₂
... | no  a≢a = no λ { refl → a≢a refl }
... | yes a≡a = yes (stack-addr-inj a≡a)

------------------------------------------------------------------------
-- Stack Growth Interface (from parameter)
------------------------------------------------------------------------

module StackGrowth′ = StackGrowth sg
  using (grow; grow-addr-injective; grow-identity; grow-injective)
open StackGrowth′
  using (grow; grow-identity; grow-injective; grow-addr-injective)

------------------------------------------------------------------------
-- Slot Address Computation
------------------------------------------------------------------------

-- | Compute address of slot k in stack frame at sp
slot-addr : StackPointer → ℕ → Addr
slot-addr sp k = grow (addr sp) k

-- | Initial slot is at the stack pointer base (from grow-identity)
init-slot-at-base : ∀ sp → slot-addr sp zero ≡ addr sp
init-slot-at-base sp = grow-identity (addr sp)

-- | Different offsets give different addresses (from grow-injective)
offset-distinct : ∀ sp k₁ k₂ → k₁ ≢ k₂ → slot-addr sp k₁ ≢ slot-addr sp k₂
offset-distinct sp k₁ k₂ k₁≢k₂ = grow-injective (addr sp) k₁ k₂ k₁≢k₂

-- | Different stack pointers give different slot addresses (same offset)
sp-distinct : ∀ sp₁ sp₂ k → addr sp₁ ≢ addr sp₂ → slot-addr sp₁ k ≢ slot-addr sp₂ k
sp-distinct sp₁ sp₂ k addr≢ = grow-addr-injective (addr sp₁) (addr sp₂) k addr≢

------------------------------------------------------------------------
-- Slot Region Membership
------------------------------------------------------------------------

-- | Slot 0 is in stack region (trivial: slot-addr sp 0 = addr sp)
slot-in-stack-0 : ∀ sp → InStack (slot-addr sp 0)
slot-in-stack-0 sp = subst InStack (sym (grow-identity (addr sp))) (in-stack sp)

-- (D267: the general `slot-in-stack : ∀ sp k → InStack (slot-addr sp k)` was a
-- postulate of ⊥ — `grow` is injective and the stack finite, so pigeonhole
-- refutes it. Slots past 0 need capacity evidence: `StackCapacity`.)

------------------------------------------------------------------------
-- Address Type Conversions
------------------------------------------------------------------------

from-raw-stack : (a : Addr) → InStack a → StackAddr
from-raw-stack a proof = stack-addr a proof

to-raw-stack : StackAddr → Addr
to-raw-stack sa = StackAddr.addr sa