-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.Shape — plan 0.159, the other tree walks, map B4: ★ WHAT A WRITTEN NODE'S NORMAL
-- FORM SAYS OF THE ANSWER. Where the cover read the node as built at the layer's right side (`Cover.CN.CovN.cE`), the
-- answer at a node is a node, its layer what the layer of symbols stands for (`mt-node`); an own word's expression
-- (`Recognise.Tree.own`) stands for the same wherever its own symbols do (`mt-own`, `ListMap.Pairs.mt-own0` at any
-- children and width): the machine's words at the node's own symbols alone.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.List.Base using (List)
open import Data.Bool.Base using (true; _∧_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.VCode.Arm.TreeWrite.Shape (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (LTy; LF; LF∙; μt; Kone; _⊕f_)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; sv-inr; sv-var; sv-in)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (own)
open import Once.LinCore.CoreOpt.NormaliseSound fmt ans bw using (Asg; module Asg; Mt; m-unit; m-pair; m-var; m-lit; m-op; m-in; m-inl;
  m-inr; m-hidden; m-lam1; m-lamω; m-lamωᶜ; m-ct; m-condˡ; m-condʳ; m-app)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mmu; minr)

private
  ∧-l : ∀ {a b} → a ∧ b ≡ true → a ≡ true
  ∧-l {true} _ = refl
  ∧-r : ∀ {a b} → a ∧ b ≡ true → b ≡ true
  ∧-r {true} e = e

-- ★ the answer at a node built at the layer's right side is a node, its layer the layer of symbols'
mt-node : ∀ {σ G y} {w : MV (μt (Kone ⊕f G))} → Mt σ (sv-in (sv-inr y)) (μt (Kone ⊕f G)) w
        → Σ Id λ i → Σ (MV (LF∙ G (μt (Kone ⊕f G)))) λ p → w ≡ mmu i (minr p) × Mt σ y (LF∙ G (μt (Kone ⊕f G))) p
mt-node (m-in {i = i} (m-inr {y = p} m)) = i , p , refl , m

-- ★ an own word's expression stands for the same wherever its own symbols stand for the same
mt-own : ∀ {σ σ′ : Asg} {ks : List ℕ} {n : ℕ} {h B y} → own ks n h ≡ true
       → (∀ {k A d} → own ks n (sv-var k) ≡ true → Asg.at σ k A d → Asg.at σ′ k A d) → Mt σ h B y → Mt σ′ h B y
mt-own o f m-unit            = m-unit
mt-own o f (m-pair ma mb)    = m-pair (mt-own (∧-l o) f ma) (mt-own (∧-r o) f mb)
mt-own o f (m-var q)         = m-var (f o q)
mt-own o f m-lit             = m-lit
mt-own o f (m-op eB mx ey q) = m-op eB (mt-own (∧-r o) f mx) ey q
mt-own () f (m-inl _)
mt-own () f (m-inr _)
mt-own () f m-hidden
mt-own () f (m-lam1 _)
mt-own () f (m-lamω _)
mt-own () f (m-lamωᶜ _)
mt-own () f (m-ct _)
mt-own () f (m-in _)
mt-own () f (m-condˡ _ _)
mt-own () f (m-condʳ _ _)
mt-own () f (m-app _ _ _)
