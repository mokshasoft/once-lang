-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Walk.Assign — plan 0.159 arm 4 (rev) B2: ★ A PLACEMENT BY A LIST. `assign is bs d` puts the
-- k-th id of `is` at the k-th block of `bs`, every other id where `d` puts it. Over ids each held once it maps `is` to
-- `bs` (`assign-map`); an id off `is` is where `d` puts it (`assign-off`); an id of `is` is at a block of `bs`
-- (`assign-in`); over distinct blocks it is one-to-one on `is` (`assign-inj`). A list's answer is so placed: its
-- cells' ids at the blocks the walk left them in, its nil at 0 (`Arm.Walk.FnRunRev`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; z≤n; s≤s)
import Data.Nat.Properties
open import Data.List using (List; []; _∷_; map; length)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_)
import Data.List.Relation.Binary.Permutation.Propositional
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.List.Relation.Unary.AllPairs using ([]; _∷_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.VCode.Arm.Walk.Assign (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Data.List.Membership.Propositional using (_∈_)
open import Once.LinCore.Core.Values fmt bw using (Id; _≟ᵢ_; δd; MV; mone; mpair; minl; minr; mbase; mmu)
open import Once.LinCore.Events.Semantics fmt ans bw using (cnt; δ; δ-same)
open import Once.LinCore.VCode.Arm.Monoid.Segment fmt ans bw using (IL; ids)
open import Once.LinCore.VCode.Arm.Monoid.ImageRun fmt ans bw using (elems)

-- an id's occurrences in a list (`Arm.Monoid.Segment.S.occ`'s, over the ids alone)
occ : Id → List Id → ℕ
occ i []       = 0
occ i (j ∷ js) = δ j i + occ i js

-- ★ an id's count: the same in a list reordered
occ-↭ : ∀ i {xs ys} → xs ↭ ys → occ i xs ≡ occ i ys
occ-↭ i Data.List.Relation.Binary.Permutation.Propositional.refl          = refl
occ-↭ i (Data.List.Relation.Binary.Permutation.Propositional.prep x p)    = cong (δ x i +_) (occ-↭ i p)
occ-↭ i (Data.List.Relation.Binary.Permutation.Propositional.swap {xs} {ys} x y p) =
  trans (cong (λ k → δ x i + (δ y i + k)) (occ-↭ i p))
    (trans (sym (Data.Nat.Properties.+-assoc (δ x i) (δ y i) (occ i ys)))
      (trans (cong (_+ occ i ys) (Data.Nat.Properties.+-comm (δ x i) (δ y i))) (Data.Nat.Properties.+-assoc (δ y i) (δ x i) (occ i ys))))
occ-↭ i (Data.List.Relation.Binary.Permutation.Propositional.trans p q)   = trans (occ-↭ i p) (occ-↭ i q)

-- a choice by a decision
sel : ∀ {P : Set} → Dec P → ℕ → ℕ → ℕ
sel (yes _) a c = a
sel (no _)  a c = c

sel-yes : ∀ {P : Set} → P → (q : Dec P) → ∀ a c → sel q a c ≡ a
sel-yes p (yes _) a c = refl
sel-yes p (no ¬p) a c = ⊥-elim (¬p p)

sel-no : ∀ {P : Set} → ¬ P → (q : Dec P) → ∀ a c → sel q a c ≡ c
sel-no ¬p (yes p) a c = ⊥-elim (¬p p)
sel-no ¬p (no _)  a c = refl

sel-δ : ∀ {P : Set} (q : Dec P) → δd q ≡ 0 → ∀ a c → sel q a c ≡ c
sel-δ (no _) e a c = refl

-- ★ the placement by a list
assign : List Id → List ℕ → (Id → ℕ) → Id → ℕ
assign []       bs       d i = d i
assign (j ∷ js) []       d i = d i
assign (j ∷ js) (b ∷ bs) d i = sel (j ≟ᵢ i) b (assign js bs d i)

private
  s≢0 : ∀ {n} → suc n ≡ 0 → ⊥
  s≢0 ()

  occ-in : ∀ is {i} → i ∈ is → 1 ≤ occ i is
  occ-in (j ∷ js) (here refl) = Data.Nat.Properties.≤-trans (Data.Nat.Properties.≤-reflexive (sym (δ-same j))) (Data.Nat.Properties.m≤m+n (δ j j) (occ j js))
  occ-in (j ∷ js) {i} (there m) = Data.Nat.Properties.≤-trans (occ-in js m) (Data.Nat.Properties.m≤n+m (occ i js) (δ j i))

  -- (an occurrence counted twice is over one)
  two : ∀ {n} → 1 ≤ n → suc n ≤ 1 → ⊥
  two (s≤s z≤n) (s≤s ())

  occ0 : ∀ {n} → n ≤ 0 → n ≡ 0
  occ0 z≤n = refl

-- ★ an id off the list is where `d` puts it
assign-off : ∀ is bs d i → occ i is ≡ 0 → assign is bs d i ≡ d i
assign-off []       bs       d i e = refl
assign-off (j ∷ js) []       d i e = refl
assign-off (j ∷ js) (b ∷ bs) d i e = h (j ≟ᵢ i) e
  where
    h : (q : Dec (j ≡ i)) → δd q + occ i js ≡ 0 → sel q b (assign js bs d i) ≡ d i
    h (yes _) e′ = ⊥-elim (s≢0 e′)
    h (no _)  e′ = assign-off js bs d i e′

-- ★ an id of the list is at a block of the blocks
assign-in : ∀ is bs d i → length is ≡ length bs → 1 ≤ occ i is → assign is bs d i ∈ bs
assign-in []       bs       d i l ()
assign-in (j ∷ js) []       d i () o
assign-in (j ∷ js) (b ∷ bs) d i l o = h (j ≟ᵢ i) o
  where
    h : (q : Dec (j ≡ i)) → 1 ≤ δd q + occ i js → sel q b (assign js bs d i) ∈ (b ∷ bs)
    h (yes _) o′ = here refl
    h (no _)  o′ = there (assign-in js bs d i (Data.Nat.Properties.suc-injective l) o′)

-- ★ over ids each held once, the list goes to the blocks
assign-map : ∀ is bs d → (∀ i → occ i is ≤ 1) → length is ≡ length bs → map (assign is bs d) is ≡ bs
assign-map []       []       d o l = refl
assign-map []       (_ ∷ _)  d o ()
assign-map (j ∷ js) []       d o ()
assign-map (j ∷ js) (b ∷ bs) d o l =
  cong₂ _∷_ (sel-yes refl (j ≟ᵢ j) b _)
    (trans (mapA js (Data.List.Relation.Unary.All.tabulate λ {i} m → sel-no (λ e → apart (subst (_∈ js) (sym e) m)) (j ≟ᵢ i) b _))
           (assign-map js bs d (λ i → Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤n+m (occ i js) (δ j i)) (o i))
                       (Data.Nat.Properties.suc-injective l)))
  where
    -- `j` is not again in the rest: it would be held twice
    apart : j ∈ js → ⊥
    apart m = two (occ-in js m) (subst (λ k → k + occ j js ≤ 1) (δ-same j) (o j))
    mapA : ∀ ks → All (λ i → sel (j ≟ᵢ i) b (assign js bs d i) ≡ assign js bs d i) ks
         → map (assign (j ∷ js) (b ∷ bs) d) ks ≡ map (assign js bs d) ks
    mapA []       []       = refl
    mapA (k ∷ ks) (e ∷ es) = cong₂ _∷_ e (mapA ks es)

-- ★ over distinct blocks, one-to-one on the list
assign-inj : ∀ is bs d → length is ≡ length bs → Unique bs → ∀ i i′ → 1 ≤ occ i is → 1 ≤ occ i′ is
           → assign is bs d i ≡ assign is bs d i′ → i ≡ i′
assign-inj []       bs       d l u i i′ () o′ e
assign-inj (j ∷ js) []       d () u i i′ o o′ e
assign-inj (j ∷ js) (b ∷ bs) d l (bn ∷ u) i i′ o o′ e = h (j ≟ᵢ i) (j ≟ᵢ i′) o o′ e
  where
    l′ = Data.Nat.Properties.suc-injective l
    h : (q : Dec (j ≡ i)) (q′ : Dec (j ≡ i′)) → 1 ≤ δd q + occ i js → 1 ≤ δd q′ + occ i′ js
      → sel q b (assign js bs d i) ≡ sel q′ b (assign js bs d i′) → i ≡ i′
    h (yes p) (yes p′) _ _  _  = trans (sym p) p′
    h (yes p) (no _)   _ o₂ e₁ = ⊥-elim (Data.List.Relation.Unary.All.lookup bn (assign-in js bs d i′ l′ o₂) e₁)
    h (no _)  (yes p′) o₁ _ e₁ = ⊥-elim (Data.List.Relation.Unary.All.lookup bn (assign-in js bs d i l′ o₁) (sym e₁))
    h (no _)  (no _)   o₁ o₂ e₁ = assign-inj js bs d l′ u i i′ o₁ o₂ e₁

------------------------------------------------------------------------
-- a list's ids: its cells', then its nil's
------------------------------------------------------------------------

-- a list's nil node
nilId : ∀ {b} → MV (IL b) → Id
nilId (mmu i (minl mone))                = i
nilId (mmu i (minr (mpair (mbase h) t))) = nilId t

-- ★ a list's count: its cells' occurrences and its nil
cnt-list : ∀ {b} (w : MV (IL b)) i → cnt w i ≡ occ i (ids w) + δ (nilId w) i
cnt-list (mmu j (minl mone))                i = Data.Nat.Properties.+-identityʳ (δ j i)
cnt-list (mmu j (minr (mpair (mbase h) t))) i =
  trans (cong (δ j i +_) (cnt-list t i)) (sym (Data.Nat.Properties.+-assoc (δ j i) (occ i (ids t)) (δ (nilId t) i)))

-- each held once: the cells' ids once
occ-le1 : ∀ {b} (w : MV (IL b)) → (∀ i → cnt w i ≤ 1) → ∀ i → occ i (ids w) ≤ 1
occ-le1 w c i = Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m+n _ _) (subst (_≤ 1) (cnt-list w i) (c i))

-- …and the nil none of them
nil-off : ∀ {b} (w : MV (IL b)) → (∀ i → cnt w i ≤ 1) → occ (nilId w) (ids w) ≡ 0
nil-off w c = occ0 (Data.Nat.Properties.+-cancelʳ-≤ 1 _ 0
                     (subst (_≤ 1) (trans (cnt-list w (nilId w)) (cong (occ (nilId w) (ids w) +_) (δ-same (nilId w)))) (c (nilId w))))

-- a held id off the cells is the nil
held-nil : ∀ {b} (w : MV (IL b)) i → 1 ≤ cnt w i → occ i (ids w) ≡ 0 → nilId w ≡ i
held-nil w i h o = by (nilId w ≟ᵢ i) (subst (1 ≤_) (trans (cnt-list w i) (cong (_+ δ (nilId w) i) o)) h)
  where
    by : (q : Dec (nilId w ≡ i)) → 1 ≤ δd q → nilId w ≡ i
    by (yes p) _ = p
    by (no _)  ()

-- an id the list does not hold is neither a cell nor the nil
off-held : ∀ {b} (w : MV (IL b)) i → cnt w i ≡ 0 → occ i (ids w) ≡ 0 × δ (nilId w) i ≡ 0
off-held w i z = Data.Nat.Properties.m+n≡0⇒m≡0 _ (trans (sym (cnt-list w i)) z)
               , Data.Nat.Properties.m+n≡0⇒n≡0 (occ i (ids w)) (trans (sym (cnt-list w i)) z)

-- a cell's id is held
ids-held : ∀ {b} (u : MV (IL b)) {k} → k ∈ ids u → 1 ≤ cnt u k
ids-held u {k} m = Data.Nat.Properties.≤-trans (occ-in (ids u) m)
                     (subst (occ k (ids u) ≤_) (sym (cnt-list u k)) (Data.Nat.Properties.m≤m+n _ _))

-- as many cells as heads
ids-length : ∀ {b} (u : MV (IL b)) → length (ids u) ≡ length (elems u)
ids-length (mmu i (minl mone))                = refl
ids-length (mmu i (minr (mpair (mbase h) t))) = cong suc (ids-length t)
