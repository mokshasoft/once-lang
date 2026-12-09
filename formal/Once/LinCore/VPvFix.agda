-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VPvFix — plan 0.159, D743 item 4: the live-in rounds reach
-- their fixed point for EVERY function (`fixB`), from VPvConv's
-- convergence, given VAlloc's round comparison `eqL` sound.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.VPvFix (fmt : TargetNum) where

open import Data.Nat.Base using (ℕ; _≡ᵇ_)
open import Data.Nat.Properties using (≡ᵇ⇒≡)
open import Data.Bool.Base using (true; _∧_; T)
open import Data.List.Base using ([]; _∷_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; cong₂; subst)
open import Once.LinCore.VCode fmt using (VFun; module VFun)
open import Once.LinCore.VAlloc fmt using (eqN; eqL; lookupL; paramsOf; livesF)
open import Once.LinCore.VCheck fmt using (fixB)
import Once.LinCore.VPvConv

private
  ∧-l : ∀ {a b} → a ∧ b ≡ true → a ≡ true
  ∧-l {true} _ = refl

  ∧-r : ∀ {a b} → a ∧ b ≡ true → b ≡ true
  ∧-r {true} e = e

eqN-sound : ∀ xs ys → eqN xs ys ≡ true → xs ≡ ys
eqN-sound []       []       _ = refl
eqN-sound (x ∷ xs) (y ∷ ys) e = cong₂ _∷_ (≡ᵇ⇒≡ x y (subst T (sym (∧-l {x ≡ᵇ y} e)) tt)) (eqN-sound xs ys (∧-r {x ≡ᵇ y} e))
eqN-sound []       (_ ∷ _)  ()
eqN-sound (_ ∷ _)  []       ()

eqL-sound : ∀ xs ys → eqL xs ys ≡ true → xs ≡ ys
eqL-sound []       []       _ = refl
eqL-sound (x ∷ xs) (y ∷ ys) e = cong₂ _∷_ (eqN-sound x y (∧-l {eqN x y} e)) (eqL-sound xs ys (∧-r {eqN x y} e))
eqL-sound []       (_ ∷ _)  ()
eqL-sound (_ ∷ _)  []       ()

fix-ok : ∀ (f : VFun ℕ) → fixB (lookupL (livesF f)) (paramsOf (VFun.blocks f)) 0 (VFun.blocks f) ≡ true
fix-ok = Once.LinCore.VPvConv.Fix.fix-ok fmt eqL eqL-sound (λ bs n lis → refl)
