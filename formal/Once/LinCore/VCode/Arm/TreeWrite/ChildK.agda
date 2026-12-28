-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.ChildK — plan 0.159, the other tree walks, mirror M5: a child's word as one
-- instruction (`Lowering.TreeWrite.childK`'s): loaded from its field where it has not moved, moved from the name its
-- field was loaded into where it has. `Waits.AW.Wait` and the node runs take it as their child code.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _+_; _≡ᵇ_)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
import Data.List
open import Data.List using (List; []; _∷_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
import Data.Nat.Properties
import Data.Bool.Base
import Data.Bool.ListAction
import Data.List.Relation.Unary.Any
open import Data.Unit.Base using (tt)
open import Once.LinCore.Core.FlatTypes using (Base)
open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.VCode.Arm.TreeWrite.ChildK (fmt : TargetNum) (bw : Base → ℕ) where

open import Data.List.Membership.Propositional using (_∈_)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV)
open import Once.LinCore.VCode.Syntax fmt using (VCode; VIns; vld; vmov; _⨾_)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Data.Product.Base using (_,_)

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

  -- (a child moved: the move from its source's load name)
  ck-mv : ∀ y q → (src q ≡ᵇ q) ≡ false → ckI y q ≡ vmov y (flds + src q)
  ck-mv y q e = cong (λ b → if b then vld y x (cellOff wC q) else vmov y (flds + src q)) e

  src-id : ∀ q → (src q ≡ᵇ q) ≡ true → src q ≡ q
  src-id q e = Data.Nat.Properties.≡ᵇ⇒≡ (src q) q (subst Data.Bool.Base.T (sym e) tt)

  -- ★ the children's fields are kids
  private
    ≡ᵇ-refl : ∀ k → (k ≡ᵇ k) ≡ true
    ≡ᵇ-refl Data.Nat.zero    = refl
    ≡ᵇ-refl (Data.Nat.suc k) = ≡ᵇ-refl k

    any-∈ : ∀ (ks : List ℕ) {k} → k ∈ ks → Data.Bool.ListAction.any (k ≡ᵇ_) ks ≡ true
    any-∈ (y ∷ ys) {k} (Data.List.Relation.Unary.Any.here refl) = cong (Data.Bool.Base._∨ Data.Bool.ListAction.any (k ≡ᵇ_) ys) (≡ᵇ-refl k)
    any-∈ (y ∷ ys) {k} (Data.List.Relation.Unary.Any.there m)   = by (k ≡ᵇ y)
      where
        by : ∀ b → b Data.Bool.Base.∨ Data.Bool.ListAction.any (k ≡ᵇ_) ys ≡ true
        by true  = refl
        by false = any-∈ ys m

  kid-p : Lowering.TreeWrite.kid U ncty x wC p qs fs p ≡ true
  kid-p = any-∈ (p ∷ qs) (Data.List.Relation.Unary.Any.here refl)

  kid-q : ∀ {q} → q ∈ qs → Lowering.TreeWrite.kid U ncty x wC p qs fs q ≡ true
  kid-q m = any-∈ (p ∷ qs) (Data.List.Relation.Unary.Any.there m)
