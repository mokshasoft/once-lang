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

open import Data.Nat.Base using (ℕ; suc; _≡ᵇ_)
open import Data.Bool.Base using (true; false; _∧_; _∨_)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (proj₁)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; VBlock; module VBlock; _⨾_; jmp; brt; ret; leave)
open import Once.LinCore.VCode.Compile.Alloc fmt using (memN; unionN; minusN; useI; defI; loud; module Walk; paramsOf)
open import Once.LinCore.VCode.Compile.Check fmt using (subN; fixB; module Defd; definedL)
open import Once.LinCore.VCode.Check.Soundness fmt using (all-mem)
open import Once.LinCore.VCode.Emit.Names fmt using (mem-unionˡ; mem-unionʳ; mem-minus; refl-ᵇ)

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

subN-of : ∀ xs D → Sub xs D → subN xs D ≡ true
subN-of []       D q = refl
subN-of (x ∷ xs) D q = ∧-i (q x (∨-i _ (refl-ᵇ x))) (subN-of xs D (λ n m → q n (∨-r (n ≡ᵇ x) m)))

module _ (LI P : ℕ → List ℕ) where
  open Walk loud LI P using (walk; jlive)
  open Defd LI P using (codeD; jumpD; blocksD)

  jumpD-of : ∀ D l as → Sub (jlive l as) D → jumpD D l as ≡ true
  jumpD-of D l as q =
    ∧-i (subN-of as D (λ n m → q n (mem-unionˡ n as (minusN (LI l) (P l)) m)))
        (subN-of (minusN (LI l) (P l)) D (λ n m → q n (mem-unionʳ n as (minusN (LI l) (P l)) m)))

  -- ★ a code passes the check from any `D` holding its live-in names
  codeD-of : ∀ D c → Sub (proj₁ (walk c)) D → codeD D c ≡ true
  codeD-of D (i ⨾ c) q =
    ∧-i (subN-of (useI i) D (λ n m → q n (mem-unionˡ n (useI i) (minusN (proj₁ (walk c)) (defI i)) m)))
        (codeD-of (unionN (defI i) D) c sub′)
    where
      sub′ : Sub (proj₁ (walk c)) (unionN (defI i) D)
      sub′ n m = go (memN n (defI i)) refl
        where
          go : ∀ b → memN n (defI i) ≡ b → memN n (unionN (defI i) D) ≡ true
          go true  e = mem-unionˡ n (defI i) D e
          go false e = mem-unionʳ n (defI i) D (q n (mem-unionʳ n (useI i) (minusN (proj₁ (walk c)) (defI i)) (mem-minus n (proj₁ (walk c)) (defI i) m e)))
  codeD-of D (jmp l as) q = jumpD-of D l as q
  codeD-of D (brt t l₀ a₀ l₁ a₁) q =
    ∧-i (q t (mem-unionˡ t (t ∷ []) U (∨-i false (refl-ᵇ t))))
        (∧-i (jumpD-of D l₀ a₀ (λ n m → q n (mem-unionʳ n (t ∷ []) U (mem-unionˡ n (jlive l₀ a₀) (jlive l₁ a₁) m))))
             (jumpD-of D l₁ a₁ (λ n m → q n (mem-unionʳ n (t ∷ []) U (mem-unionʳ n (jlive l₀ a₀) (jlive l₁ a₁) m)))))
    where
      U = unionN (jlive l₀ a₀) (jlive l₁ a₁)
  codeD-of D (ret xs) q = subN-of xs D q
  codeD-of D leave    q = refl

  -- ★ every block passes, from the liveness a fixpoint
  blocksD-of : ∀ l bs → fixB LI P l bs ≡ true → blocksD l bs ≡ true
  blocksD-of l []       q = refl
  blocksD-of l (b ∷ bs) q =
    ∧-i (codeD-of (unionN (VBlock.params b) (LI l)) (VBlock.body b)
          (λ n m → mem-unionʳ n (VBlock.params b) (LI l) (all-mem (λ x → memN x (LI l)) (proj₁ (walk (VBlock.body b))) n (∧-l q) m)))
        (blocksD-of (suc l) bs (∧-r {subN (proj₁ (walk (VBlock.body b))) (LI l)} q))

-- ★ the lowering's fact: the entry's live-in names are the function's parameters
Closed : (ℕ → List ℕ) → VFun ℕ → Set
Closed LI f = Sub (proj₁ (Walk.walk loud LI (paramsOf (VFun.blocks f)) (VFun.entry f))) (VFun.params f)

-- ★★ a function defines every name before its use: the liveness a fixpoint, the entry closed
definedL-of : ∀ (f : VFun ℕ) (LI : ℕ → List ℕ) → fixB LI (paramsOf (VFun.blocks f)) 0 (VFun.blocks f) ≡ true → Closed LI f
            → definedL f LI ≡ true
definedL-of f LI fx cl =
  ∧-i (codeD-of LI (paramsOf (VFun.blocks f)) (VFun.params f) (VFun.entry f) cl) (blocksD-of LI (paramsOf (VFun.blocks f)) 0 (VFun.blocks f) fx)
