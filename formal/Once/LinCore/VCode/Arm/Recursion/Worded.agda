-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Recursion.Worded — plan 0.159 arm 2 B (D878): ★ EVERY INTEGER A VALUE HOLDS IS A WORD
-- (`Range.InR`). A node's run needs it of the node (`NodeRange.rs-node`); a child has it when its parent has
-- (`Worded (mmu i v) = Worded v`, pointwise), so the induction (`NodeRun.NR.Ind`) asks it once, of the tree.
------------------------------------------------------------------------

open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_×_)
open import Data.Unit.Base using (⊤)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; int; float)

module Once.LinCore.VCode.Arm.Recursion.Worded (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Values fmt bw using (MV; mmu; minl; minr; mpair; mbase; mone; mct; mfn; mnu)
open import Once.LinCore.VCode.Arm.Recursion.Range fmt ans using (InR)

Worded : ∀ {A} → MV A → Set
Worded mone              = ⊤
Worded (mpair a b)       = Worded a × Worded b
Worded (minl a)          = Worded a
Worded (minr b)          = Worded b
Worded (mbase {int} u)   = InR u
Worded (mbase {float} x) = ⊤
Worded (mmu i v)         = Worded v
Worded (mct x)           = Worded x
Worded (mfn i c x)       = Worded x
Worded (mnu i p)         = Worded p
