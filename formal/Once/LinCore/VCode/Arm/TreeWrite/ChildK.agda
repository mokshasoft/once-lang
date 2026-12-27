-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.ChildK — plan 0.159, the other tree walks, mirror M5: a child's word as one
-- instruction (`Lowering.TreeWrite.childK`'s): loaded from its field where it has not moved, moved from the name its
-- field was loaded into where it has. `Waits.AW.Wait` and the node runs take it as their child code.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _+_; _≡ᵇ_)
open import Data.Bool.Base using (Bool; true; false; if_then_else_; _∧_)
open import Data.Bool.ListAction using (all)
open import Data.List using (List; []; _∷_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong)
open import Once.LinCore.Core.FlatTypes using (Base)
open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.VCode.Arm.TreeWrite.ChildK (fmt : TargetNum) (bw : Base → ℕ) where

open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV)
open import Once.LinCore.VCode.Syntax fmt using (VCode; VIns; vld; vmov; _⨾_)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Data.Product.Base using (_,_)

-- (a test true over a list: true at each member)
private
  ∧-l : ∀ {a b} → a ∧ b ≡ true → a ≡ true
  ∧-l {true} _ = refl
  ∧-r : ∀ {a b} → a ∧ b ≡ true → b ≡ true
  ∧-r {true} e = e

all-∈ : ∀ (f : ℕ → Bool) {xs y} → all f xs ≡ true → y ∈ xs → f y ≡ true
all-∈ f {z ∷ xs} a (here refl) = ∧-l a
all-∈ f {z ∷ xs} a (there m) = all-∈ f (∧-r a) m

module CK (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) (x wC p : ℕ) (qs : List ℕ) (fs : List SV) where
  open Lowering U ncty using (cellOff; module TreeNames; module TreeWrite)
  open TreeNames x using (flds)
  open TreeWrite x wC p qs fs using (src; childK)

  -- ★ a child's word into `y` (`TreeWrite.childK`, one instruction): its field loaded where it has not moved, else the
  -- name its field was loaded into
  ckI : ℕ → ℕ → VIns ℕ
  ckI y q = if src q ≡ᵇ q then vld y x (cellOff wC q) else vmov y (flds + src q)

  private
    if-⨾ : ∀ b (a c : VIns ℕ) (k : VCode ℕ) → (if b then a ⨾ k else c ⨾ k) ≡ ((if b then a else c) ⨾ k)
    if-⨾ true  a c k = refl
    if-⨾ false a c k = refl

  ck-eq : ∀ y q k → childK y q k ≡ (ckI y q ⨾ k)
  ck-eq y q k = if-⨾ (src q ≡ᵇ q) _ _ k

  -- (a child not moved: its field's load)
  ck-ld : ∀ y q → (src q ≡ᵇ q) ≡ true → ckI y q ≡ vld y x (cellOff wC q)
  ck-ld y q e = cong (λ b → if b then vld y x (cellOff wC q) else vmov y (flds + src q)) e
