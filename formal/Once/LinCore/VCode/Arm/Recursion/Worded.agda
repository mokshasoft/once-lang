-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Recursion.Worded — plan 0.159 arm 2 B (D878): ★ EVERY INTEGER A VALUE HOLDS IS A WORD
-- (`Range.InR`). A node's run needs it of the node (`NodeRange.rs-node`); a child has it when its parent has
-- (`Worded (mmu i v) = Worded v`, pointwise), so the induction (`NodeRun.NR.Ind`) asks it once, of the tree.
------------------------------------------------------------------------

open import Data.Nat.Base using (ℕ)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.VCode.Arm.Recursion.Worded (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Values fmt bw using (MV)
open import Once.LinCore.Image.Worded fmt ans bw using (Wd)

-- (A5) the image's word predicate (`Image.Worded.Wd`, `Core.Values.Pw` of `wordAt`): it reduces as the recursion
-- over the value would (a word `InR`, a cell its contents', a pair both), and every configuration holds it (`InvI.i-wd`)
Worded : ∀ {A} → MV A → Set
Worded = Wd
