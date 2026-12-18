-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Machine.TagBound — D765 continued (plan 0.159, "Certified has no
-- unproved parameters"): THE TAGS AN IMAGE LOADS ARE A COPRODUCT'S.
--
-- A tag is the index of a binary coproduct's injection (`inl` 0, `inr` 1;
-- a list's nil 0 and cons 1, the copy loop's chain end 0 and link 1), so a tag
-- the compiler writes is 0 or 1. `TagW` says so, by cases, so that it REDUCES
-- to `⊤` on the two literal tags (every concrete site proves it by `tt`) and to
-- `⊥` on any other. `TagI` is the per-instruction form `RunContext.Emitted`
-- carries (`em-tags`); the arch layer reads `tag-fits` off it (`RunLow.low-tag`):
-- a tag is below 2, hence below every word modulus.
------------------------------------------------------------------------

module Once.CCC.Machine.TagBound where

open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥)
open import Data.Nat.Base using (ℕ; zero; suc; _<_; s≤s; z≤n)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Once.CCC.Machine.SMCore
  using (AbstractInstr; instr-load; instr-store; instr-call-closure; instr-sigop; instr-save-closure-reg
        ; instr-alloc-heap; instr-reg-op; instr-ctrl; instr-free-heap; instr-room; instr-free-chain; instr-list
        ; s-reg; s-word; s-addr-slot; s-addr-at; s-tag; s-const; s-code)

-- a coproduct injection's index
TagW : ℕ → Set
TagW zero          = ⊤
TagW (suc zero)    = ⊤
TagW (suc (suc _)) = ⊥

-- an instruction's tag, if it loads one, is an injection's index
TagI : AbstractInstr → Set
TagI (instr-load (s-tag n) _) = TagW n
{-# CATCHALL #-}
TagI _                        = ⊤

tagW-< : ∀ n → TagW n → n < 2
tagW-< zero          _ = s≤s z≤n
tagW-< (suc zero)    _ = s≤s (s≤s z≤n)
tagW-< (suc (suc _)) ()

-- an instruction's `TagI` from what it says at a tag load: the one place the
-- instruction set is enumerated, so every image proves `em-tags` from its own
-- per-instruction facts (`TagI` does not reduce on a variable instruction)
tag-load : ∀ (i : AbstractInstr) → (∀ n r → i ≡ instr-load (s-tag n) r → TagW n) → TagI i
tag-load (instr-load (s-tag n) r)       t = t n r refl
tag-load (instr-load (s-reg _) _)       t = tt
tag-load (instr-load (s-word _) _)      t = tt
tag-load (instr-load (s-addr-slot _) _) t = tt
tag-load (instr-load (s-addr-at _ _) _) t = tt
tag-load (instr-load (s-const _ _) _)   t = tt
tag-load (instr-load (s-code _) _)      t = tt
tag-load (instr-store _ _)              t = tt
tag-load instr-call-closure             t = tt
tag-load (instr-sigop _)                t = tt
tag-load instr-save-closure-reg         t = tt
tag-load (instr-alloc-heap ar _)           t = tt
tag-load (instr-reg-op _)               t = tt
tag-load (instr-ctrl _)                 t = tt
tag-load (instr-free-heap _)            t = tt
tag-load (instr-room _)                 t = tt
tag-load (instr-free-chain _ _ _)           t = tt
tag-load (instr-list _)                 t = tt
