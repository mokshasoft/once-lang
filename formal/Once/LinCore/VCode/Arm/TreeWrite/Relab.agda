-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.Relab — plan 0.159, the other tree walks, map B13: ★ A TREE'S ANSWER AT THE
-- WALKED TREE'S NAMES. The core fixes a written node's children only up to their names (`Mt`'s `m-var` at an erased
-- assignment), so the owned map's answer at a subtree is read from its erased value: `relab v d` is `d`'s shape and
-- words at `v`'s names (each node `v`'s node there, each nil `v`'s nil): the lent copy's view at the answer's names
-- (`RenTree`), and `MapRen`'s agreement. Where a walk moves children, `RelabP`.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ)
open import Data.Product.Base using (_,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b)

module Once.LinCore.VCode.Arm.TreeWrite.Relab (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (LF; LF∙; LTy; μt; Kone; _⊕f_; Mu; inμ; FS)
open import Once.LinCore.Core.Values fmt bw using (MV; mmu; minl; minr; mpair; mbase)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat; f-id; f-one; f-b; f-pair)

module RL {G : LF} (fG : Flat G) where
  T : LTy
  T = μt (Kone ⊕f G)

  -- ★ `d` at `v`'s names: a node `v`'s node, its words `d`'s, its children `d`'s at `v`'s children
  relab  : MV T → Mu (Kone ⊕f G) → MV T
  relabL : ∀ {H} → Flat H → MV (LF∙ H T) → FS H (Mu (Kone ⊕f G)) → MV (LF∙ H T)
  relab (mmu i (minl a)) d                = mmu i (minl a)
  relab (mmu i (minr p)) (inμ (inj₁ _))   = mmu i (minr p)
  relab (mmu i (minr p)) (inμ (inj₂ d))   = mmu i (minr (relabL fG p d))
  relabL f-id v d                         = relab v d
  relabL f-one v d                        = v
  relabL f-b (mbase h) d                  = mbase d
  relabL (f-pair fa fb) (mpair x y) (a , b) = mpair (relabL fa x a) (relabL fb y b)
