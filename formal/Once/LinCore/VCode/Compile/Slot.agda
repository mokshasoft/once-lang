-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Compile.Slot — a name's frame slot (plan 0.166, D792).
--
-- A function's frame: the buffer (slots `0 … B-1`), the save slot `B`, then
-- one word per SLOT colour. The colours below `k` are registers (`Gp`), the
-- colours from `k` on slots, so colour `c ≥ k` is slot `suc (B + (c ∸ k))`:
-- a register colour takes no word of the frame. With `N` colours the names
-- need `N ∸ k` words past the save slot.
--
-- Opaque: its readers use the facts below, never its digits. A slot is
-- apart from another slot colour's (`slot-apart`), from the buffer and the
-- save slot (`slot-past`), and inside the frame (`slot-fit`).
------------------------------------------------------------------------

module Once.LinCore.VCode.Compile.Slot where

open import Data.Bool.Base using (T; false)
open import Data.Nat.Base using (ℕ; suc; _+_; _∸_; _<_; _≤_; _<ᵇ_; _≡ᵇ_; s≤s)
open import Data.Nat.Properties
  using (<⇒<ᵇ; ≮⇒≥; +-cancelˡ-≡; suc-injective; ∸-cancelʳ-≡; ∸-monoˡ-<; +-monoʳ-<; <-irrefl; ≤-trans; m≤m+n)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; refl; sym; subst)

-- a slot colour is at least `k`
slot-colour : ∀ k {c} → (c <ᵇ k) ≡ false → k ≤ c
slot-colour k {c} e = ≮⇒≥ (λ lt → subst T e (<⇒<ᵇ lt))

opaque
  -- ★ slot colour `c`'s slot, in a frame whose buffer and save slot are `0 … B`
  slot : ℕ → ℕ → ℕ → ℕ
  slot k B c = suc (B + (c ∸ k))

  -- on the slot colours, the slot is injective
  slot-inj : ∀ k B {c c′} → (c <ᵇ k) ≡ false → (c′ <ᵇ k) ≡ false → slot k B c ≡ slot k B c′ → c ≡ c′
  slot-inj k B {c} {c′} e e′ eq =
    ∸-cancelʳ-≡ (slot-colour k e) (slot-colour k e′) (+-cancelˡ-≡ B (c ∸ k) (c′ ∸ k) (suc-injective eq))

  -- two slot colours' slots are apart
  slot-apart : ∀ k B {c c′} → (c <ᵇ k) ≡ false → (c′ <ᵇ k) ≡ false → c′ ≢ c → slot k B c ≢ slot k B c′
  slot-apart k B e e′ ne eq = ne (sym (slot-inj k B e e′ eq))

  -- no slot is slot 0 (the parallel move's breaker)
  slot-nz : ∀ k B c → (slot k B c ≡ᵇ 0) ≡ false
  slot-nz k B c = refl

  -- every slot lies past the buffer and the save slot
  slot-above : ∀ k B c → suc B ≤ slot k B c
  slot-above k B c = s≤s (m≤m+n B (c ∸ k))

  -- the buffer's slots and the save slot lie below every slot
  slot-past : ∀ k B c {j} → j < suc B → j ≢ slot k B c
  slot-past k B c lt refl = <-irrefl refl (≤-trans lt (slot-above k B c))

  -- a slot colour below `N` has its slot inside a frame of `suc B + (N ∸ k)` words
  slot-fit : ∀ k B {c N} → (c <ᵇ k) ≡ false → c < N → slot k B c < suc B + (N ∸ k)
  slot-fit k B {c} e lt = s≤s (+-monoʳ-< B (∸-monoˡ-< lt (slot-colour k e)))
