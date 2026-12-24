-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.Relab — plan 0.159, the other tree walks, map B13: ★ A TREE'S ANSWER AT THE
-- WALKED TREE'S NAMES. The core fixes a written node's children only up to their names (`Mt`'s `m-var` at an erased
-- assignment), so the owned map's answer at a subtree is read from its erased value: `relab v d` is `d`'s shape and
-- words at `v`'s names (each node `v`'s node there, each nil `v`'s nil). Its names are `v`'s (`cs-relab`,
-- `cnt-relab`), whatever `d` is.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _+_)
open import Data.List using (List; []; _∷_; _++_)
open import Data.Product.Base using (_,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; cong₂)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.VCode.Arm.TreeWrite.Relab (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (LF; LF∙; LTy; μt; Kone; _⊕f_; Mu; inμ; FS)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mmu; minl; minr; mpair; mbase; mone)
open import Once.LinCore.Events.Semantics fmt ans bw using (cnt; δ)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat; f-id; f-one; f-b; f-pair)
open import Once.LinCore.VCode.Arm.TreeWalk.Visited fmt ans bw using (module TCs)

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

  -- ★ its cells are the walked tree's
  cs-relab  : ∀ v d → TCs.cs fG (relab v d) ≡ TCs.cs fG v
  csL-relab : ∀ {H} (fH : Flat H) v d → TCs.csL fG fH (relabL fH v d) ≡ TCs.csL fG fH v
  cs-relab (mmu i (minl a)) d              = refl
  cs-relab (mmu i (minr p)) (inμ (inj₁ _)) = refl
  cs-relab (mmu i (minr p)) (inμ (inj₂ d)) = cong (i ∷_) (csL-relab fG p d)
  csL-relab f-id v d                       = cs-relab v d
  csL-relab f-one v d                      = refl
  csL-relab f-b (mbase h) d                = refl
  csL-relab (f-pair fa fb) (mpair x y) (a , b) = cong₂ _++_ (csL-relab fa x a) (csL-relab fb y b)

  -- ★ and so are its names, each as often
  cnt-relab  : ∀ v d j → cnt (relab v d) j ≡ cnt v j
  cntL-relab : ∀ {H} (fH : Flat H) v d j → cnt (relabL fH v d) j ≡ cnt v j
  cnt-relab (mmu i (minl a)) d j              = refl
  cnt-relab (mmu i (minr p)) (inμ (inj₁ _)) j = refl
  cnt-relab (mmu i (minr p)) (inμ (inj₂ d)) j = cong (δ i j +_) (cntL-relab fG p d j)
  cntL-relab f-id v d j                       = cnt-relab v d j
  cntL-relab f-one v d j                      = refl
  cntL-relab f-b (mbase h) d j                = refl
  cntL-relab (f-pair fa fb) (mpair x y) (a , b) j = cong₂ _+_ (cntL-relab fa x a j) (cntL-relab fb y b j)
