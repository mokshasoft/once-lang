-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Machine.AllocTo — plan 0.159: the register an image's allocations write.
--
-- In line (`RegOps.alloc-any`, the `--inline-alloc` mode) an allocation writes the register it names; by call
-- the allocator's routine answers in Output, so every allocation of such an image names Output. The emitter
-- owes it (`VCode.Image.EmittedFields.em-to`) and the call mode's simulation reads it
-- (`ArchCorrectness.ExpandSimCall`'s `out`).
------------------------------------------------------------------------

module Once.CCC.Machine.AllocTo where

open import Data.Bool.Base using (Bool; true; false)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
open import Once.CCC.Machine.SMCore using (AbstractInstr; AbstractReg; Output; instr-alloc-heap)

AllocTo : Bool → AbstractInstr → Set
AllocTo any (instr-alloc-heap r n) = any ≡ false → r ≡ Output
{-# CATCHALL #-}
AllocTo any _                      = ⊤
