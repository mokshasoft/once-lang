-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Machine.ListOpKeeps — plan 0.159 P1: WHAT A FREE-LIST INSTRUCTION LEAVES ALONE. A loop that holds its
-- free list's head (`SMCore.ListOp`) takes it, gives it back, or takes the next fresh block: of the state only the
-- registers change, of the allocator only the next block's number and the blocks' sizes. Stated once, over any reading
-- of the state (of the allocator) that those do not touch.
------------------------------------------------------------------------

open import Once.CCC.FrameSemantics using (FrameSemantics)

module Once.CCC.Machine.ListOpKeeps {FS : FrameSemantics} where

open import Data.Nat.Base using (ℕ)
open import Data.Maybe.Base using (Maybe)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Once.CCC.Machine.SMCore
open AbstractExec {FS} using (exec-abstract)

-- a reading of the state that does not read the registers
list-keeps : ∀ {X : Set} (F : LocState FS → X) → (∀ s r → F (record s { regs = r }) ≡ F s)
           → ∀ k s al → F (proj₁ (exec-abstract (instr-list k) s al)) ≡ F s
list-keeps F fr (l-take d n)  s al = fr s _
list-keeps F fr (l-give r n)  s al = refl
list-keeps F fr (l-bump r n)  s al = fr s _
list-keeps F fr (l-bumpt r n) s al = fr s _
list-keeps F fr l-fits        s al = refl
list-keeps F fr (l-room n)    s al = refl

-- a reading of the allocator that reads neither the next block's number nor the blocks' sizes
list-keepsᵃ : ∀ {X : Set} (G : AllocState {FS} → X)
            → (∀ a n b → G (record a { next-heap-ref = n ; block-size = b }) ≡ G a)
            → ∀ k s al → G (proj₂ (exec-abstract (instr-list k) s al)) ≡ G al
list-keepsᵃ G gr (l-take d n)  s al = refl
list-keepsᵃ G gr (l-give r n)  s al = refl
list-keepsᵃ G gr (l-bump r n)  s al = gr al _ _
list-keepsᵃ G gr (l-bumpt r n) s al = gr al _ _
list-keepsᵃ G gr l-fits        s al = refl
list-keepsᵃ G gr (l-room n)    s al = refl

-- nor does one read the slot frontier: run from another, it gives the same state, and the allocator with that frontier
list-slot : ∀ k s (al : AllocState {FS}) n
          → exec-abstract (instr-list k) s (record al { next-slot = n })
            ≡ (proj₁ (exec-abstract (instr-list k) s al) , record (proj₂ (exec-abstract (instr-list k) s al)) { next-slot = n })
list-slot (l-take d m)  s al n = refl
list-slot (l-give r m)  s al n = refl
list-slot (l-bump r m)  s al n = refl
list-slot (l-bumpt r m) s al n = refl
list-slot l-fits        s al n = refl
list-slot (l-room m)    s al n = refl
