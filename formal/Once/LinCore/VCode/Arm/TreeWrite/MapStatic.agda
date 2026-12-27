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
import Data.List.Properties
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


  -- (what an expression reads, from any start: the start's, and what it reads from none)
  ∨-false : ∀ b → b ∨ false ≡ b
  ∨-false true  = refl
  ∨-false false = refl

  ∨-assoc : ∀ a b c → (a ∨ b) ∨ c ≡ a ∨ (b ∨ c)
  ∨-assoc true  b c = refl
  ∨-assoc false b c = refl

  has-++ : ∀ (xs ys : List ℕ) k → has (xs ++ ys) k ≡ has xs k ∨ has ys k
  has-++ []       ys k = refl
  has-++ (x ∷ xs) ys k = trans (cong ((k ≡ᵇ x) ∨_) (has-++ xs ys k)) (sym (∨-assoc (k ≡ᵇ x) (has xs k) (has ys k)))

  -- (`has r i` true, `k ≡ᵇ i` true: `has r k` true)
  has-at : ∀ r i k → has r i ≡ true → (k ≡ᵇ i) ≡ true → has r k ≡ true
  has-at r i k h e = subst (λ z → has r z ≡ true) (sym (Data.Nat.Properties.≡ᵇ⇒≡ k i (Tt e))) h

  reads-has : ∀ e r k → has (readsT e r) k ≡ has r k ∨ has (readsT e []) k
  reads-has (sv-var i) r k = by (Data.Bool.ListAction.any (i ≡ᵇ_) r) refl
    where
      by : ∀ b → Data.Bool.ListAction.any (i ≡ᵇ_) r ≡ b → has (if b then r else r ++ i ∷ []) k ≡ has r k ∨ ((k ≡ᵇ i) ∨ false)
      by true  h = by′ (k ≡ᵇ i) refl
        where
          by′ : ∀ c → (k ≡ᵇ i) ≡ c → has r k ≡ has r k ∨ ((k ≡ᵇ i) ∨ false)
          by′ false c = trans (sym (∨-false (has r k))) (cong (λ z → has r k ∨ (z ∨ false)) (sym c))
          by′ true  c = trans (has-at r i k h c) (sym (trans (cong (_∨ ((k ≡ᵇ i) ∨ false)) (has-at r i k h c)) refl))
      by false h = has-++ r (i ∷ []) k
  reads-has (sv-pair a b) r k =
    trans (reads-has b (readsT a r) k)
      (trans (cong (_∨ has (readsT b []) k) (reads-has a r k))
        (trans (∨-assoc (has r k) (has (readsT a []) k) (has (readsT b []) k))
               (cong (has r k ∨_) (sym (reads-has b (readsT a []) k)))))
  reads-has (sv-op s a) r k = reads-has a r k
  reads-has sv-unit r k = sym (∨-false (has r k))
  reads-has (sv-inl _) r k = sym (∨-false (has r k))
  reads-has (sv-inr _) r k = sym (∨-false (has r k))
  reads-has sv-hidden r k = sym (∨-false (has r k))
  reads-has (sv-lit _) r k = sym (∨-false (has r k))
  reads-has (sv-lam1 _ _ _) r k = sym (∨-false (has r k))
  reads-has (sv-lamω _ _ _) r k = sym (∨-false (has r k))
  reads-has (sv-lamωᶜ _ _ _) r k = sym (∨-false (has r k))
  reads-has (sv-ct _) r k = sym (∨-false (has r k))
  reads-has (sv-in _) r k = sym (∨-false (has r k))
  reads-has (sv-cond _ _ _) r k = sym (∨-false (has r k))
  reads-has (sv-app _ _) r k = sym (∨-false (has r k))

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

  -- ★ a changed word is not its own field's
  ch-var : ∀ {j e} → (j , e) ∈ changed → e ≡ sv-var j → Data.Empty.⊥
  ch-var {j} m refl =
    nt (j ≡ᵇ j) (rf j) (tT (proj₂ (Data.List.Membership.Propositional.Properties.∈-filter⁻ (λ w → Relation.Nullary.Decidable.Core.T? (not (isField (proj₁ w) (proj₂ w)))) {xs = words} m)))
    where
      rf : ∀ z → (z ≡ᵇ z) ≡ true
      rf zero    = refl
      rf (suc z) = rf z
      nt : ∀ b → b ≡ true → not b ≡ true → Data.Empty.⊥
      nt true _ ()

  -- (the core's reads and the lowering's agree)
  rT≡rF : ∀ e r → readsT e r ≡ readsF e r
  rT≡rF (sv-var i) r = refl
  rT≡rF (sv-pair a b) r = trans (cong (readsT b) (rT≡rF a r)) (rT≡rF b (readsF a r))
  rT≡rF (sv-op s a) r = rT≡rF a r
  rT≡rF sv-unit r = refl
  rT≡rF (sv-inl _) r = refl
  rT≡rF (sv-inr _) r = refl
  rT≡rF sv-hidden r = refl
  rT≡rF (sv-lit _) r = refl
  rT≡rF (sv-lam1 _ _ _) r = refl
  rT≡rF (sv-lamω _ _ _) r = refl
  rT≡rF (sv-lamωᶜ _ _ _) r = refl
  rT≡rF (sv-ct _) r = refl
  rT≡rF (sv-in _) r = refl
  rT≡rF (sv-cond _ _ _) r = refl
  rT≡rF (sv-app _ _) r = refl

  step : List ℕ → ℕ × SV → List ℕ
  step rs w = readsF (proj₂ w) rs

  -- what the writes read, from any start: the start's, and each word's
  fold-has : ∀ (ws : List (ℕ × SV)) r k → has (foldl step r ws) k ≡ has r k ∨ has (foldl step [] ws) k
  fold-has []       r k = sym (∨-false (has r k))
  fold-has (w ∷ ws) r k =
    trans (fold-has ws (step r w) k)
      (trans (cong (_∨ has (foldl step [] ws) k) (trans (cong (λ l → has l k) (sym (rT≡rF (proj₂ w) r))) (reads-has (proj₂ w) r k)))
        (trans (∨-assoc (has r k) (has (readsT (proj₂ w) []) k) (has (foldl step [] ws) k))
          (cong (has r k ∨_) (sym (trans (fold-has ws (step [] w) k) (cong (_∨ has (foldl step [] ws) k) (cong (λ l → has l k) (sym (rT≡rF (proj₂ w) [])))))))))

  ∨-r-true : ∀ a {b} → b ≡ true → a ∨ b ≡ true
  ∨-r-true true  _ = refl
  ∨-r-true false e = e

  ∨-l-true : ∀ {a} b → a ≡ true → a ∨ b ≡ true
  ∨-l-true b refl = refl

  -- ★ each changed word's reads among the writes'
  reads-in : ∀ (ws : List (ℕ × SV)) {j e} → (j , e) ∈ ws → ∀ k → has (readsT e []) k ≡ true → has (foldl step [] ws) k ≡ true
  reads-in (w ∷ ws) (here refl) k h =
    trans (fold-has ws (step [] w) k) (∨-l-true (has (foldl step [] ws) k) (trans (cong (λ l → has l k) (sym (rT≡rF (proj₂ w) []))) h))
  reads-in (w ∷ ws) (there m) k h =
    trans (fold-has ws (step [] w) k) (∨-r-true (has (step [] w) k) (reads-in ws m k h))

  reads-sub : ∀ {j e} → (j , e) ∈ changed → ∀ k → has (readsT e []) k ≡ true → has (reads changed) k ≡ true
  reads-sub = reads-in changed

  -- (a word left as it is: its own field's variable)
  field-var : ∀ j v → isField j v ≡ true → v ≡ sv-var j
  field-var j (sv-var k) h = cong sv-var (sym (Data.Nat.Properties.≡ᵇ⇒≡ j k (Tt h)))
  field-var j sv-unit ()
  field-var j (sv-pair _ _) ()
  field-var j (sv-inl _) ()
  field-var j (sv-inr _) ()
  field-var j sv-hidden ()
  field-var j (sv-lit _) ()
  field-var j (sv-op _ _) ()
  field-var j (sv-lam1 _ _ _) ()
  field-var j (sv-lamω _ _ _) ()
  field-var j (sv-lamωᶜ _ _ _) ()
  field-var j (sv-ct _) ()
  field-var j (sv-in _) ()
  field-var j (sv-cond _ _ _) ()
  field-var j (sv-app _ _) ()

  -- ★ a word field: changed, or its own field's variable
  word-split : ∀ {j} → j < length fs → kid j ≡ false → ((j , fieldAt fs j) ∈ changed) ⊎ (fieldAt fs j ≡ sv-var j)
  word-split {j} lt nk = by (isField j (fieldAt fs j)) refl
    where
      mu : j ∈ upTo (length fs)
      mu = Data.List.Membership.Propositional.Properties.∈-applyUpTo⁺ (λ k → k) lt
      mi : j ∈ filterᵇ (λ i → not (kid i)) (upTo (length fs))
      mi = Data.List.Membership.Propositional.Properties.∈-filter⁺ (λ i → Relation.Nullary.Decidable.Core.T? (not (kid i))) mu (Tt (cong not nk))
      mw : (j , fieldAt fs j) ∈ words
      mw = Data.List.Membership.Propositional.Properties.∈-map⁺ (λ i → i , fieldAt fs i) mi
      by : ∀ b → isField j (fieldAt fs j) ≡ b → ((j , fieldAt fs j) ∈ changed) ⊎ (fieldAt fs j ≡ sv-var j)
      by false e = inj₁ (Data.List.Membership.Propositional.Properties.∈-filter⁺ (λ w → Relation.Nullary.Decidable.Core.T? (not (isField (proj₁ w) (proj₂ w)))) mw (Tt (cong not e)))
      by true  e = inj₂ (field-var j (fieldAt fs j) e)

  -- (the changed words' fields, from the fields in order)
  proj-filter : ∀ (q : ℕ × SV → Bool) (L : List ℕ) → map proj₁ (filterᵇ q (map (λ i → i , fieldAt fs i) L)) ≡ filterᵇ (λ i → q (i , fieldAt fs i)) L
  proj-filter q []      = refl
  proj-filter q (i ∷ L) = by (q (i , fieldAt fs i)) refl
    where
      P? = λ w → Relation.Nullary.Decidable.Core.T? (q w)
      Q? = λ k → Relation.Nullary.Decidable.Core.T? (q (k , fieldAt fs k))
      by : ∀ b → q (i , fieldAt fs i) ≡ b → map proj₁ (filterᵇ q (map (λ i → i , fieldAt fs i) (i ∷ L))) ≡ filterᵇ (λ i → q (i , fieldAt fs i)) (i ∷ L)
      by true  e = trans (cong (map proj₁) (Data.List.Properties.filter-accept P? (Tt e)))
                     (trans (cong (i ∷_) (proj-filter q L)) (sym (Data.List.Properties.filter-accept Q? (Tt e))))
      by false e = trans (cong (map proj₁) (Data.List.Properties.filter-reject P? (λ t → t≢f (trans (sym (tT t)) e))))
                     (trans (proj-filter q L) (sym (Data.List.Properties.filter-reject Q? (λ t → t≢f (trans (sym (tT t)) e)))))

  -- ★ the changed words' fields are distinct
  uniq-ch : Unique (map proj₁ changed)
  uniq-ch = subst Unique (sym (proj-filter (λ w → not (isField (proj₁ w) (proj₂ w))) (filterᵇ (λ i → not (kid i)) (upTo (length fs)))))
              (Data.List.Relation.Unary.Unique.Propositional.Properties.filter⁺ (λ i → Relation.Nullary.Decidable.Core.T? (not (isField i (fieldAt fs i))))
                (Data.List.Relation.Unary.Unique.Propositional.Properties.filter⁺ (λ i → Relation.Nullary.Decidable.Core.T? (not (kid i)))
                  (Data.List.Relation.Unary.Unique.Propositional.Properties.upTo⁺ (length fs))))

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

  -- ★ the fields the writes read are the node's own
  rown-ch : Node.placed G n 0 fs ≡ true → ∀ {k} → k ∈ reads changed → (k <ᵇ n) ∧ not (has ks k) ≡ true
  rown-ch plc {k} m = gen changed [] (λ mm → let (nk , ee , lt) = mem-changed mm in subst (λ z → own ks n z ≡ true) (sym ee) (Placed.own-word plc lt nk))
                    (λ k′ ()) k (in-has m)
    where
      in-has : ∀ {L} → k ∈ L → has L k ≡ true
      in-has {y ∷ ys} (here refl) = cong (_∨ has ys k) (≡ᵇ-refl k)
        where
          ≡ᵇ-refl : ∀ z → (z ≡ᵇ z) ≡ true
          ≡ᵇ-refl zero    = refl
          ≡ᵇ-refl (suc z) = ≡ᵇ-refl z
      in-has {y ∷ ys} (there m′) = ∨-r-true (k ≡ᵇ y) (in-has m′)
      gen : ∀ (ws : List (ℕ × SV)) r → (∀ {j e} → (j , e) ∈ ws → own ks n e ≡ true) → (∀ k′ → has r k′ ≡ true → (k′ <ᵇ n) ∧ not (has ks k′) ≡ true)
          → ∀ k′ → has (foldl step r ws) k′ ≡ true → (k′ <ᵇ n) ∧ not (has ks k′) ≡ true
      gen []       r ow hr k′ h = hr k′ h
      gen (w ∷ ws) r ow hr k′ h = gen ws (step r w) (λ mm → ow (there mm)) hr′ k′ h
        where
          hr′ : ∀ k″ → has (step r w) k″ ≡ true → (k″ <ᵇ n) ∧ not (has ks k″) ≡ true
          hr′ k″ h′ = sp (reads-own (proj₂ w) r k″ (ow (here refl)) (subst (λ l → has l k″ ≡ true) (sym (rT≡rF (proj₂ w) r)) h′))
            where
              sp : _ → _
              sp (inj₁ hh) = hr k″ hh
              sp (inj₂ o)  = o

  -- ★ a child's field is the variable of a walked child, its number `g` of the field (the map's: its own; a mirror's: `src`)
  kid-varG : ∀ (g : ℕ → ℕ) {j} → all (λ i → isVar (g i) (fieldAt fs i)) (p ∷ qs) ≡ true → j ∈ (p ∷ qs) → fieldAt fs j ≡ sv-var (g j)
  kid-varG g {j} kv m = by (fieldAt fs j) refl (all-∈ kv m)
    where
      all-∈ : ∀ {xs} → all (λ i → isVar (g i) (fieldAt fs i)) xs ≡ true → j ∈ xs → isVar (g j) (fieldAt fs j) ≡ true
      all-∈ a (here refl) = ∧-l a
      all-∈ {y ∷ _} a (there m′) = all-∈ (∧-r {isVar (g y) (fieldAt fs y)} a) m′
      by : ∀ v → fieldAt fs j ≡ v → isVar (g j) v ≡ true → fieldAt fs j ≡ sv-var (g j)
      by (sv-var k) e h = trans e (cong sv-var (sym (Data.Nat.Properties.≡ᵇ⇒≡ (g j) k (Tt h))))
      by sv-unit e ()
      by (sv-pair _ _) e ()
      by (sv-inl _) e ()
      by (sv-inr _) e ()
      by sv-hidden e ()

  -- (no child moved: a child's field its own child's variable, the walked child at `src` of it)
  kid-src : ∀ {j} → all (λ i → isVar i (fieldAt fs i)) (p ∷ qs) ≡ true → all (λ i → src i ≡ᵇ i) (p ∷ qs) ≡ true → j ∈ (p ∷ qs)
          → fieldAt fs j ≡ sv-var (src j)
  kid-src {j} kv ipl m = trans (kid-var kv m) (cong sv-var (sym (Data.Nat.Properties.≡ᵇ⇒≡ (src j) j (Tt (all-s ipl m)))))
    where
      all-s : ∀ {xs} → all (λ i → src i ≡ᵇ i) xs ≡ true → j ∈ xs → (src j ≡ᵇ j) ≡ true
      all-s a (here refl) = ∧-l a
      all-s {y ∷ _} a (there m′) = all-s (∧-r {src y ≡ᵇ y} a) m′
