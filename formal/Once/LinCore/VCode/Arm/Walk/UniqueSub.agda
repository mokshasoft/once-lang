-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Walk.UniqueSub — plan 0.159, the other tree walks, prune B P4: ★ A LIST'S PLACES STAY
-- DISTINCT IN A PART OF IT. Where a list's ids are placed at distinct blocks (`Unique (map θ xs)`), so are those of any
-- list holding each id at most as often (`uniq-sub`): a prune's answer keeps some of the walked tree's nodes, each at
-- its own block. By `θ` one-to-one on the list (`inj-on`) and each id there at most once (`occ≤1`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; z≤n; s≤s)
import Data.Nat.Properties
open import Data.List using (List; []; _∷_; _++_; map)
open import Data.List.Membership.Propositional using (_∈_)
import Data.List.Membership.Propositional.Properties
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.List.Relation.Unary.AllPairs using ([]; _∷_)
open import Data.Product.Base using (_,_)
import Data.Empty
open import Relation.Nullary using (yes; no; ¬_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.VCode.Arm.Walk.UniqueSub (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Values fmt bw using (Id; _≟ᵢ_)
open import Once.LinCore.Events.Semantics fmt ans bw using (δ; δ-same; δ-≢)
open import Once.LinCore.VCode.Arm.Walk.Assign fmt ans bw using (occ)

-- (a joined list's count: its parts')
occ-++ : ∀ i (xs ys : List Id) → occ i (xs ++ ys) ≡ occ i xs + occ i ys
occ-++ i []       ys = refl
occ-++ i (x ∷ xs) ys = trans (cong (δ x i +_) (occ-++ i xs ys)) (sym (Data.Nat.Properties.+-assoc (δ x i) (occ i xs) (occ i ys)))

-- (an id counted: there)
occ-in : ∀ is {i} → i ∈ is → 1 ≤ occ i is
occ-in (j ∷ js) (here refl) = Data.Nat.Properties.≤-trans (Data.Nat.Properties.≤-reflexive (sym (δ-same j))) (Data.Nat.Properties.m≤m+n (δ j j) _)
occ-in (j ∷ js) {i} (there m) = Data.Nat.Properties.≤-trans (occ-in js m) (Data.Nat.Properties.m≤n+m _ (δ j i))

occ-∈ : ∀ is {i} → 1 ≤ occ i is → i ∈ is
occ-∈ []       ()
occ-∈ (j ∷ js) {i} c = by (j ≟ᵢ i)
  where
    by : _ → i ∈ j ∷ js
    by (yes refl) = here refl
    by (no ne)    = there (occ-∈ js (subst (λ k → 1 ≤ k + occ i js) (δ-≢ ne) c))

-- ★ `θ` one-to-one on a list it places at distinct blocks
inj-on : ∀ (θ : Id → ℕ) xs → Unique (map θ xs) → ∀ {y y′} → y ∈ xs → y′ ∈ xs → θ y ≡ θ y′ → y ≡ y′
inj-on θ (x ∷ xs) (a ∷ u) (here refl) (here refl) e = refl
inj-on θ (x ∷ xs) (a ∷ u) (here refl) (there m′)  e =
  Data.Empty.⊥-elim (Data.List.Relation.Unary.All.lookup a (Data.List.Membership.Propositional.Properties.∈-map⁺ θ m′) e)
inj-on θ (x ∷ xs) (a ∷ u) (there m)   (here refl) e =
  Data.Empty.⊥-elim (Data.List.Relation.Unary.All.lookup a (Data.List.Membership.Propositional.Properties.∈-map⁺ θ m) (sym e))
inj-on θ (x ∷ xs) (a ∷ u) (there m)   (there m′)  e = inj-on θ xs u m m′ e

-- ★ each id there at most once
occ≤1 : ∀ (θ : Id → ℕ) xs → Unique (map θ xs) → ∀ i → occ i xs ≤ 1
occ≤1 θ []       u i = z≤n
occ≤1 θ (x ∷ xs) (a ∷ u) i = by (x ≟ᵢ i)
  where
    none : ¬ i ∈ xs → occ i xs ≡ 0
    none ni = by0 (occ i xs) refl
      where
        by0 : ∀ k → occ i xs ≡ k → occ i xs ≡ 0
        by0 zero    q = q
        by0 (suc k) q = Data.Empty.⊥-elim (ni (occ-∈ xs (subst (1 ≤_) (sym q) (s≤s z≤n))))
    by : _ → δ x i + occ i xs ≤ 1
    by (yes refl) = Data.Nat.Properties.≤-reflexive
                      (trans (cong (_+ occ x xs) (δ-same x))
                        (cong suc (none (λ m → Data.List.Relation.Unary.All.lookup a (Data.List.Membership.Propositional.Properties.∈-map⁺ θ m) refl))))
    by (no ne)    = subst (_≤ 1) (sym (cong (_+ occ i xs) (δ-≢ ne))) (occ≤1 θ xs u i)

-- ★★ a list holding each id at most as often as a list placed at distinct blocks: placed at distinct blocks
uniq-sub : ∀ (θ : Id → ℕ) xs ys → Unique (map θ xs) → (∀ i → occ i ys ≤ occ i xs) → Unique (map θ ys)
uniq-sub θ xs []       u le = []
uniq-sub θ xs (y ∷ ys) u le =
  Data.List.Relation.Unary.All.tabulate head ∷ uniq-sub θ xs ys u (λ i → Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤n+m (occ i ys) (δ y i)) (le i))
  where
    yin : y ∈ xs
    yin = occ-∈ xs (Data.Nat.Properties.≤-trans (occ-in (y ∷ ys) (here refl)) (le y))
    head : ∀ {b} → b ∈ map θ ys → ¬ θ y ≡ b
    head {b} bm e =
      let (y′ , m′ , eb) = Data.List.Membership.Propositional.Properties.∈-map⁻ θ bm
          y′in = occ-∈ xs (Data.Nat.Properties.≤-trans (occ-in (y ∷ ys) (there m′)) (le y′))
          yy = inj-on θ xs u yin y′in (trans e eb)
          two : 2 ≤ occ y (y ∷ ys)
          two = subst (λ k → 2 ≤ k + occ y ys) (sym (δ-same y)) (s≤s (occ-in ys (subst (_∈ ys) (sym yy) m′)))
      in Data.Nat.Properties.<-irrefl refl (Data.Nat.Properties.≤-trans two (Data.Nat.Properties.≤-trans (le y) (occ≤1 θ xs u y)))
