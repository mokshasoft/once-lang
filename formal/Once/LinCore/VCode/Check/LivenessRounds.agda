-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Check.LivenessRounds (was `VPvRounds`, T4b) — plan 0.159, D743 item 4 (`pv`): the liveness
-- rounds (`VCode.Compile.Alloc.liveIns`) as an iteration. Every property a round keeps
-- holds of the rounds' result (`rounds-ind`): a round is `stepL`, and the
-- rounds stop at a list or go on from it.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.VCode.Check.LivenessRounds (fmt : TargetNum) where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.List.Base using (List; map)
open import Data.Product.Base using (proj₁)
open import Once.LinCore.VCode.Syntax fmt using (VBlock; module VBlock)
open import Once.LinCore.VCode.Compile.Alloc fmt using (loud; module Walk; lookupL; paramsOf; liveIns)

-- ★ one round: each block's live-in names, its body walked from the round before's
stepL : List (VBlock ℕ) → List (List ℕ) → List (List ℕ)
stepL bs lis = map (λ b → proj₁ (Walk.walk loud (lookupL lis) (paramsOf bs) (VBlock.body b))) bs

-- a choice keeps what both sides have
if-sel : ∀ {A : Set} (P : A → Set) (b : Bool) {x y : A} → P x → P y → P (if b then x else y)
if-sel P true  px py = px
if-sel P false px py = py

-- ★ a property a round keeps, of the rounds' result
rounds-ind : ∀ bs (P : List (List ℕ) → Set) → (∀ lis → P lis → P (stepL bs lis)) → ∀ n lis → P lis → P (liveIns bs n lis)
rounds-ind bs P st zero    lis p = p
rounds-ind bs P st (suc n) lis p = if-sel P _ (st lis p) (rounds-ind bs P st n (stepL bs lis) (st lis p))
