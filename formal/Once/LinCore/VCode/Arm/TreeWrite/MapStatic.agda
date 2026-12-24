-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.MapStatic — plan 0.159, the other tree walks, map B14g: ★ WHAT THE WRITTEN NODE'S
-- CODE KNOWS OF ITS FIELDS. Where the reader placed the fields (`Recognise.Tree.Node.placed`: a child's field a
-- child, a word's an own expression) and the map moves no child (`Cover.CN.CovN.inPl`): each changed word
-- (`Lowering.TreeWrite.changed`) is no child's, its expression own (`mem-changed`, `own-word`), their fields distinct
-- (`uniq-ch`); a child's field is its own child's variable (`kid-var`); a word not changed is its own field's
-- (`word-split`); the fields the writes read are own (`rown-ch`), each changed word's among them (`reads-sub`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _<_; _≡ᵇ_; _<ᵇ_)
import Data.Nat.Properties
open import Data.Bool.Base using (Bool; true; false; if_then_else_; _∧_; _∨_; not; T)
open import Data.Bool.ListAction using (all)
import Relation.Nullary.Decidable.Core
open import Data.List.Base using (List; []; _∷_; _++_; length; map; filterᵇ; upTo; foldl)
import Data.List.Base
open import Data.List.Membership.Propositional using (_∈_)
import Data.List.Membership.Propositional.Properties
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
import Data.List.Relation.Unary.Unique.Propositional.Properties
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (tt)
import Data.Empty
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.VCode.Arm.TreeWrite.MapStatic (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (LF)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; sv-var; sv-unit; sv-pair; sv-inl; sv-inr; sv-hidden; sv-lit; sv-op; sv-lam1; sv-lamω; sv-lamωᶜ; sv-ct; sv-in; sv-cond; sv-app)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (layIn; kidsOf; has; own; isKid; isVar; module Node)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.VCode.Arm.TreeWalk.Own fmt ans bw using (readsT; reads-own; reads-mono)

private
  tT : ∀ {b} → T b → b ≡ true
  tT {true} _ = refl

  Tt : ∀ {b} → b ≡ true → T b
  Tt refl = tt

  ∧-l : ∀ {a b} → a ∧ b ≡ true → a ≡ true
  ∧-l {true} _ = refl

  ∧-r : ∀ {a b} → a ∧ b ≡ true → b ≡ true
  ∧-r {true} e = e

  t≢f : true ≡ false → Data.Empty.⊥
  t≢f ()

module MS (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (x wC p : ℕ) (qs : List ℕ) (fs : List SV) (G : LF) (kE : p ∷ qs ≡ kidsOf G 0) where
  open Lowering U ncty using (module TreeWrite; fieldAt; isField; readsF)
  open TreeWrite x wC p qs fs using (changed; words; kid; reads; src)

  ks : List ℕ
  ks = kidsOf G 0

  n : ℕ
  n = proj₂ (layIn G 0)

  kid-has : ∀ j → kid j ≡ has ks j
  kid-has j = cong (λ l → has l j) kE

  -- ★ a changed word: no child's, its own field's expression, a field
  mem-changed : ∀ {j e} → (j , e) ∈ changed → (kid j ≡ false) × (e ≡ fieldAt fs j) × (j < length fs)
  mem-changed {j} {e} m = fin (Data.List.Membership.Propositional.Properties.∈-map⁻ (λ i → i , fieldAt fs i) mw)
    where
      mw = proj₁ (Data.List.Membership.Propositional.Properties.∈-filter⁻ (λ w → Relation.Nullary.Decidable.Core.T? (not (isField (proj₁ w) (proj₂ w)))) m)
      nb : ∀ {b} → not b ≡ true → b ≡ false
      nb {false} _ = refl
      fin : (Σ ℕ λ i → (i ∈ filterᵇ (λ i → not (kid i)) (upTo (length fs))) × ((j , e) ≡ (i , fieldAt fs i)))
          → (kid j ≡ false) × (e ≡ fieldAt fs j) × (j < length fs)
      fin (i , mi , refl) =
        let (mu , nk) = Data.List.Membership.Propositional.Properties.∈-filter⁻ (λ i → Relation.Nullary.Decidable.Core.T? (not (kid i))) mi
            (i′ , lt , ie) = Data.List.Membership.Propositional.Properties.∈-applyUpTo⁻ (λ k → k) mu
        in nb (tT nk) , refl , subst (_< length fs) (sym ie) lt

  -- the reader's placing, field by field
  placed-at : ∀ i (fs′ : List SV) → Node.placed G n i fs′ ≡ true → ∀ k → k < length fs′
            → (if has ks (i + k) then isKid ks (fieldAt fs′ k) else own ks n (fieldAt fs′ k)) ≡ true
  placed-at i (v ∷ vs) pl zero    _ = subst (λ z → (if has ks z then isKid ks v else own ks n v) ≡ true) (sym (Data.Nat.Properties.+-identityʳ i)) (∧-l pl)
  placed-at i (v ∷ vs) pl (suc k) (Data.Nat.Base.s≤s lt) =
    subst (λ z → (if has ks z then isKid ks (fieldAt vs k) else own ks n (fieldAt vs k)) ≡ true) (sym (Data.Nat.Properties.+-suc i k))
          (placed-at (suc i) vs (∧-r pl) k lt)

  module Placed (plc : Node.placed G n 0 fs ≡ true) where

    -- ★ a word field's expression is own
    own-word : ∀ {j} → j < length fs → kid j ≡ false → own ks n (fieldAt fs j) ≡ true
    own-word {j} lt nk =
      subst (λ z → (if z then isKid ks (fieldAt fs j) else own ks n (fieldAt fs j)) ≡ true) (trans (sym (kid-has j)) nk) (placed-at 0 fs plc j lt)

  -- ★ a child's field is its own child's variable (the cover's `kidV`)
  kid-var : ∀ {j} → all (λ i → isVar i (fieldAt fs i)) (p ∷ qs) ≡ true → j ∈ (p ∷ qs) → fieldAt fs j ≡ sv-var j
  kid-var {j} kv m = by (fieldAt fs j) refl (all-∈ kv m)
    where
      all-∈ : ∀ {xs} → all (λ i → isVar i (fieldAt fs i)) xs ≡ true → j ∈ xs → isVar j (fieldAt fs j) ≡ true
      all-∈ a (here refl) = ∧-l a
      all-∈ {y ∷ _} a (there m′) = all-∈ (∧-r {isVar y (fieldAt fs y)} a) m′
      by : ∀ v → fieldAt fs j ≡ v → isVar j v ≡ true → fieldAt fs j ≡ sv-var j
      by (sv-var k) e h = trans e (cong sv-var (sym (Data.Nat.Properties.≡ᵇ⇒≡ j k (Tt h))))
      by sv-unit e ()
      by (sv-pair _ _) e ()
      by (sv-inl _) e ()
      by (sv-inr _) e ()
      by sv-hidden e ()
      by (sv-lit _) e ()
      by (sv-op _ _) e ()
      by (sv-lam1 _ _ _) e ()
      by (sv-lamω _ _ _) e ()
      by (sv-lamωᶜ _ _ _) e ()
      by (sv-ct _) e ()
      by (sv-in _) e ()
      by (sv-cond _ _ _) e ()
      by (sv-app _ _) e ()
