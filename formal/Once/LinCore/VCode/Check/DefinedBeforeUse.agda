-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Check.DefinedBeforeUse (was `VPvDefd`, T4b) — plan 0.159, D743 item 4 (`pv`): ★ D540's
-- DEFINED-BEFORE-USE CHECK FROM THE LIVENESS. A code whose live-in names
-- are among `D` passes `Defd.codeD D` (`codeD-of`): the check's claim at
-- each point is exactly what the backward walk needs there. So a block
-- passes from the liveness fixpoint (`fixB`, its live-in names its own),
-- and a function passes (`definedL-of`) when, besides, its ENTRY's live-in
-- names are its parameters (`Closed`): no name is read before every path
-- defines it. `Closed` is the lowering's fact; the rest holds of any code.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.VCode.Check.DefinedBeforeUse (fmt : TargetNum) where

open import Data.Nat.Base using (ℕ)
open import Data.Bool.Base using (true; false; _∧_; _∨_)
open import Data.List.Base using (List)
open import Data.Product.Base using (proj₁)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun)
open import Once.LinCore.VCode.Compile.Alloc fmt using (memN; none; module Walk; paramsOf)
open import Once.LinCore.VCode.Compile.Check fmt using (module Defd)

private
  ∧-l : ∀ {a b} → a ∧ b ≡ true → a ≡ true
  ∧-l {true} _ = refl

  ∧-r : ∀ {a b} → a ∧ b ≡ true → b ≡ true
  ∧-r {true} e = e

  ∧-i : ∀ {a b} → a ≡ true → b ≡ true → a ∧ b ≡ true
  ∧-i refl e = e

  ∨-i : ∀ {a} b → a ≡ true → a ∨ b ≡ true
  ∨-i b refl = refl

  ∨-r : ∀ a {b} → b ≡ true → a ∨ b ≡ true
  ∨-r true  _ = refl
  ∨-r false e = e

-- `xs` among `D`
Sub : List ℕ → List ℕ → Set
Sub xs D = ∀ n → memN n xs ≡ true → memN n D ≡ true

module _ (LI P : ℕ → List ℕ) where
  open Walk none LI P using (walk; jlive)
  open Defd LI P using (codeD; jumpD; blocksD)

-- ★ the lowering's fact: the entry's live-in names are the function's parameters
Closed : (ℕ → List ℕ) → VFun ℕ → Set
Closed LI f = Sub (proj₁ (Walk.walk none LI (paramsOf (VFun.blocks f)) (VFun.entry f))) (VFun.params f)
