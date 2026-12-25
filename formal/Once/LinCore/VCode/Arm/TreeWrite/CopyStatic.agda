-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.CopyStatic — plan 0.159, the other tree walks, map B39: ★ THE LENT COPY'S STATIC
-- FACTS, as `MapStatic`'s for the owned map: the child fields of a layer distinct, each in its own run of fields
-- (`kids-in`, `kids-uniq`); the copy's words (`Lowering.TreeWrite.words`, every own field's): each no child's, its own
-- field's expression, a field (`mem-words`), every own field one of them (`word-in`), their fields distinct
-- (`uniq-words`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _<_; _≤_)
import Data.Nat.Properties
open import Data.Bool.Base using (Bool; true; false; not; T)
import Relation.Nullary.Decidable.Core
open import Data.List.Base using (List; []; _∷_; _++_; length; map; filterᵇ; upTo)
import Data.List.Properties
open import Data.List.Membership.Propositional using (_∈_)
import Data.List.Membership.Propositional.Properties
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
import Data.List.Relation.Unary.Unique.Propositional.Properties
import Data.List.Relation.Unary.AllPairs
import Data.List.Relation.Unary.All
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (tt)
import Data.Empty
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.VCode.Arm.TreeWrite.CopyStatic (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (LF; Idf; Kone; Kzero; Kb; Kμ; _⊕f_; _⊗f_)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (layIn; kidsOf)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)

private
  tT : ∀ {b} → T b → b ≡ true
  tT {true} _ = refl

  Tt : ∀ {b} → b ≡ true → T b
  Tt refl = tt

  nb : ∀ {b} → not b ≡ true → b ≡ false
  nb {false} _ = refl

-- ★ a layer's fields from `n` run up to its first free one
lay-ge : ∀ G n → n ≤ proj₂ (layIn G n)
lay-ge Idf      n = Data.Nat.Properties.n≤1+n n
lay-ge Kone     n = Data.Nat.Properties.≤-refl
lay-ge Kzero    n = Data.Nat.Properties.≤-refl
lay-ge (Kb b)   n = Data.Nat.Properties.n≤1+n n
lay-ge (Kμ G)   n = Data.Nat.Properties.≤-refl
lay-ge (G ⊕f H) n = Data.Nat.Properties.≤-refl
lay-ge (G ⊗f H) n = Data.Nat.Properties.≤-trans (lay-ge G n) (lay-ge H (proj₂ (layIn G n)))

-- ★ each child field in its layer's run of fields
kids-in : ∀ G n {k} → k ∈ kidsOf G n → (n ≤ k) × (k < proj₂ (layIn G n))
kids-in Idf      n (here refl) = Data.Nat.Properties.≤-refl , Data.Nat.Properties.n<1+n n
kids-in (G ⊗f H) n {k} m = by (Data.List.Membership.Propositional.Properties.∈-++⁻ (kidsOf G n) m)
  where
    by : (k ∈ kidsOf G n) ⊎ (k ∈ kidsOf H (proj₂ (layIn G n))) → (n ≤ k) × (k < proj₂ (layIn H (proj₂ (layIn G n))))
    by (inj₁ mg) = let (lo , hi) = kids-in G n mg in lo , Data.Nat.Properties.<-≤-trans hi (lay-ge H (proj₂ (layIn G n)))
    by (inj₂ mh) = let (lo , hi) = kids-in H (proj₂ (layIn G n)) mh in Data.Nat.Properties.≤-trans (lay-ge G n) lo , hi

-- ★ a layer's child fields are distinct
kids-uniq : ∀ G n → Unique (kidsOf G n)
kids-uniq Idf      n = Data.List.Relation.Unary.All.[] Data.List.Relation.Unary.AllPairs.∷ Data.List.Relation.Unary.AllPairs.[]
kids-uniq Kone     n = Data.List.Relation.Unary.AllPairs.[]
kids-uniq Kzero    n = Data.List.Relation.Unary.AllPairs.[]
kids-uniq (Kb b)   n = Data.List.Relation.Unary.AllPairs.[]
kids-uniq (Kμ G)   n = Data.List.Relation.Unary.AllPairs.[]
kids-uniq (G ⊕f H) n = Data.List.Relation.Unary.AllPairs.[]
kids-uniq (G ⊗f H) n =
  Data.List.Relation.Unary.Unique.Propositional.Properties.++⁺ (kids-uniq G n) (kids-uniq H (proj₂ (layIn G n))) dj
  where
    dj : ∀ {v} → ¬ ((v ∈ kidsOf G n) × (v ∈ kidsOf H (proj₂ (layIn G n))))
    dj (mg , mh) = Data.Nat.Properties.<-irrefl refl (Data.Nat.Properties.<-≤-trans (proj₂ (kids-in G n mg)) (proj₁ (kids-in H (proj₂ (layIn G n)) mh)))

module CS (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (x wC p : ℕ) (qs : List ℕ) (fs : List SV) where
  open Lowering U ncty using (module TreeWrite; fieldAt)
  open TreeWrite x wC p qs fs using (words; kid)

  -- ★ a copy word: no child's, its own field's expression, a field
  mem-words : ∀ {j e} → (j , e) ∈ words → (kid j ≡ false) × (e ≡ fieldAt fs j) × (j < length fs)
  mem-words {j} {e} mw = fin (Data.List.Membership.Propositional.Properties.∈-map⁻ (λ i → i , fieldAt fs i) mw)
    where
      fin : (Σ ℕ λ i → (i ∈ filterᵇ (λ i → not (kid i)) (upTo (length fs))) × ((j , e) ≡ (i , fieldAt fs i)))
          → (kid j ≡ false) × (e ≡ fieldAt fs j) × (j < length fs)
      fin (i , mi , refl) =
        let (mu , nk) = Data.List.Membership.Propositional.Properties.∈-filter⁻ (λ i → Relation.Nullary.Decidable.Core.T? (not (kid i))) mi
            (i′ , lt , ie) = Data.List.Membership.Propositional.Properties.∈-applyUpTo⁻ (λ k → k) mu
        in nb (tT nk) , refl , subst (_< length fs) (sym ie) lt

  -- ★ every own field is a copy word
  word-in : ∀ {j} → j < length fs → kid j ≡ false → (j , fieldAt fs j) ∈ words
  word-in {j} lt nk =
    Data.List.Membership.Propositional.Properties.∈-map⁺ (λ i → i , fieldAt fs i)
      (Data.List.Membership.Propositional.Properties.∈-filter⁺ (λ i → Relation.Nullary.Decidable.Core.T? (not (kid i)))
        (Data.List.Membership.Propositional.Properties.∈-applyUpTo⁺ (λ k → k) lt) (Tt (cong not nk)))

  -- ★ the copy words' fields are distinct
  uniq-words : Unique (map proj₁ words)
  uniq-words = subst Unique (sym (trans (sym (Data.List.Properties.map-∘ L)) (Data.List.Properties.map-id L)))
                 (Data.List.Relation.Unary.Unique.Propositional.Properties.filter⁺ (λ i → Relation.Nullary.Decidable.Core.T? (not (kid i)))
                   (Data.List.Relation.Unary.Unique.Propositional.Properties.upTo⁺ (length fs)))
    where
      L = filterᵇ (λ i → not (kid i)) (upTo (length fs))
