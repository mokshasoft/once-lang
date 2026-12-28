-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.PruneSplit — plan 0.159, the other tree walks, prune B P3b: ★ A PRUNE'S NODE
-- STANDS FOR ONE SIDE. What a prune's node form (`CoverPrune.condOf inr t k o`, `o` a nil) stands for is, by its
-- test's value (`m-condˡ`, `m-condʳ`): on the kept side the kept node's value (`Kept`: the test at the kept side's tag,
-- `k`'s Mt), on the other a nil (`Cut`: the test at the other tag, the value a leaf). The machine's branch on the
-- test's word reads the tag (`way`: the kept side's label at the kept tag).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Bool.Base using (Bool; true; false)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Relation.Nullary using (¬_)
import Data.Empty
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.VCode.Arm.TreeWrite.PruneSplit (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (LTy; One; LF; μt; Kone; _⊕f_; _⊕t_)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; sv-in; sv-inl; sv-inr)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (isNil)
open import Once.LinCore.CoreOpt.NormaliseSound fmt ans bw using (Asg; Mt; m-in; m-inl; m-condˡ; m-condʳ)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mmu; minl; minr; mone)
open import Once.LinCore.VCode.Arm.TreeWrite.CoverPrune fmt ans bw using (condOf)

-- ★ a test's value at a side's tag: the left's `minl`, the right's `minr`
data AtTag (σ : Asg) (t : SV) : Bool → Set where
  tag-inl : ∀ {C D} {u : MV C} → Mt σ t (C ⊕t D) (minl u) → AtTag σ t false
  tag-inr : ∀ {C D} {u : MV D} → Mt σ t (C ⊕t D) (minr u) → AtTag σ t true

-- ★★ the node's value: the kept node's, the test at the kept tag; or a leaf, the test at the other
data Split (σ : Asg) {G : LF} (inr : Bool) (t k : SV) (w : MV (μt (Kone ⊕f G))) : Set where
  Kept : AtTag σ t inr → Mt σ k (μt (Kone ⊕f G)) w → Split σ inr t k w
  Cut  : ∀ {j} → AtTag σ t (Data.Bool.Base.not inr) → w ≡ mmu j (minl mone) → Split σ inr t k w

private
  -- a nil's value is a leaf
  nil-leaf : ∀ {σ G o} {w : MV (μt (Kone ⊕f G))} → isNil o ≡ true → Mt σ o (μt (Kone ⊕f G)) w
           → Σ Id λ j → w ≡ mmu j (minl mone)
  nil-leaf {o = sv-in (sv-inl _)} _ (m-in {i = j} (m-inl {x = mone} _)) = j , refl

split : ∀ {σ G} inr {t k o} {w : MV (μt (Kone ⊕f G))} → isNil o ≡ true → Mt σ (condOf inr t k o) (μt (Kone ⊕f G)) w
      → Split σ inr t k w
split false oN (m-condˡ c m) = Kept (tag-inl c) m
split false oN (m-condʳ c m) = by (nil-leaf oN m)
  where
    by : _ → Split _ false _ _ _
    by (j , e) = Cut (tag-inr c) e
split true  oN (m-condˡ c m) = by (nil-leaf oN m)
  where
    by : _ → Split _ true _ _ _
    by (j , e) = Cut (tag-inl c) e
split true  oN (m-condʳ c m) = Kept (tag-inr c) m

-- ★ a split's side: kept, the kept one; cut, the other
side : ∀ {σ G inr t k w} → Split σ {G} inr t k w → Bool
side {inr = inr} (Kept _ _) = inr
side {inr = inr} (Cut _ _)  = Data.Bool.Base.not inr

private
  not-≢ : ∀ b → ¬ Data.Bool.Base.not b ≡ b
  not-≢ false ()
  not-≢ true  ()

-- ★ at the kept side, the kept form; at the other, a nil
keptOf : ∀ {σ G inr t k w} (s : Split σ {G} inr t k w) → side s ≡ inr → Mt σ k (μt (Kone ⊕f G)) w
keptOf (Kept _ m) _ = m
keptOf {inr = inr} (Cut _ _) q = Data.Empty.⊥-elim (not-≢ inr q)

cutOf : ∀ {σ G inr t k w} (s : Split σ {G} inr t k w) → ¬ side s ≡ inr → Σ Id λ j → w ≡ mmu j (minl mone)
cutOf (Kept _ _) n = Data.Empty.⊥-elim (n refl)
cutOf (Cut _ q)  _ = _ , q
