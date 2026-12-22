-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Recursion.Decide — plan 0.159 arm 2 B (A1): ★ THE GATES DECIDED. Each stage's gates (the
-- node body's code facts: names apart, bounds, reads, plain expressions, moves) are facts of the generated code; each
-- is decided here by a Bool with its soundness, so a program's are checked on its code (as `noArm?`, D821).
------------------------------------------------------------------------

open import Data.Nat.Base using (ℕ; suc; _≤_; _<_; _≡ᵇ_; _≤ᵇ_; _<ᵇ_)
import Data.Nat.Properties
open import Data.Bool.Base using (Bool; true; false; _∧_; _∨_; not; T)
open import Data.Unit.Base using (tt)
open import Data.Empty using (⊥)
open import Data.List.Base using (List; []; _∷_; concatMap; length)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-concat⁺′)
import Data.List.Membership.Propositional.Properties
open import Data.List.Relation.Unary.All using (All; []; _∷_; lookup)
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
import Data.Product.Base
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; subst; cong)

module Once.LinCore.VCode.Arm.Recursion.Decide where

-- a conjunction's sides
∧-l : ∀ a {b} → a ∧ b ≡ true → a ≡ true
∧-l true  _ = refl
∧-l false ()

∧-r : ∀ a {b} → a ∧ b ≡ true → b ≡ true
∧-r true  q = q
∧-r false ()

-- (one side of a disjunction false: the other)
∨-r : ∀ {a b} → a ∨ b ≡ true → a ≡ false → b ≡ true
∨-r {false} q refl = q
∨-r {true}  q ()

-- (no Bool is both)
tf : true ≡ false → ⊥
tf ()

-- (a negation true: the Bool false)
not-t : ∀ {b} → not b ≡ true → b ≡ false
not-t {false} _ = refl
not-t {true}  ()

-- ★ numbers
neq? : ℕ → ℕ → Bool
neq? a b = not (a ≡ᵇ b)

neq-ok : ∀ a b → neq? a b ≡ true → ¬ a ≡ b
neq-ok a .a q refl = by (a ≡ᵇ a) (Data.Nat.Properties.≡⇒≡ᵇ a a refl) q
  where
    by : ∀ c → T c → not c ≡ true → ⊥
    by true  _ ()
    by false () _

eq-ok : ∀ a b → (a ≡ᵇ b) ≡ true → a ≡ b
eq-ok a b q = Data.Nat.Properties.≡ᵇ⇒≡ a b (subst T (sym q) tt)

le-ok : ∀ a b → (a ≤ᵇ b) ≡ true → a ≤ b
le-ok a b q = Data.Nat.Properties.≤ᵇ⇒≤ a b (subst T (sym q) tt)

lt-ok : ∀ a b → (suc a ≤ᵇ b) ≡ true → a < b
lt-ok a b q = le-ok (suc a) b q

-- ★ lists
allB : ∀ {X : Set} → (X → Bool) → List X → Bool
allB p []       = true
allB p (x ∷ xs) = p x ∧ allB p xs

all-ok : ∀ {X : Set} {P : X → Set} (p : X → Bool) → (∀ x → p x ≡ true → P x) → ∀ xs → allB p xs ≡ true → All P xs
all-ok p ok []       q = []
all-ok p ok (x ∷ xs) q = ok x (∧-l (p x) q) ∷ all-ok p ok xs (∧-r (p x) q)

all-true : ∀ {X : Set} (p : X → Bool) xs → allB p xs ≡ true → All (λ x → p x ≡ true) xs
all-true p = all-ok p (λ _ q → q)

notIn? : ℕ → List ℕ → Bool
notIn? x = allB (neq? x)

notIn-ok : ∀ x xs → notIn? x xs ≡ true → ¬ (x ∈ xs)
notIn-ok x (y ∷ ys) q (here e)  = neq-ok x y (∧-l (neq? x y) q) e
notIn-ok x (y ∷ ys) q (there m) = notIn-ok x ys (∧-r (neq? x y) q) m

-- ★ every symbol a list's expressions read (`rf`) passes `p`
rdAll : ∀ {X : Set} → (X → List ℕ) → (ℕ → Bool) → List X → Bool
rdAll rf p xs = allB p (concatMap rf xs)

private
  all-∈ : ∀ {p : ℕ → Bool} {ks : List ℕ} → allB p ks ≡ true → ∀ {k} → k ∈ ks → p k ≡ true
  all-∈ {p} {k′ ∷ ks} q (here refl) = ∧-l (p k′) q
  all-∈ {p} {k′ ∷ ks} q (there m)   = all-∈ {p} {ks} (∧-r (p k′) q) m

  any-cm : ∀ {X : Set} (rf : X → List ℕ) (xs : List X) {k} → Any (λ e → k ∈ rf e) xs → k ∈ concatMap rf xs
  any-cm rf (x ∷ xs) (here m)  = Data.List.Membership.Propositional.Properties.∈-++⁺ˡ m
  any-cm rf (x ∷ xs) (there a) = Data.List.Membership.Propositional.Properties.∈-++⁺ʳ (rf x) (any-cm rf xs a)

rd-ok : ∀ {X : Set} (rf : X → List ℕ) (p : ℕ → Bool) xs → rdAll rf p xs ≡ true → ∀ {k} → Any (λ e → k ∈ rf e) xs → p k ≡ true
rd-ok rf p xs q a = all-∈ {p} {concatMap rf xs} q (any-cm rf xs a)

-- ★ a list of one
one? : List ℕ → Bool
one? (_ ∷ []) = true
{-# CATCHALL #-}
one? _        = false

one-ok : ∀ rs → one? rs ≡ true → Data.Product.Base.Σ ℕ λ r → rs ≡ r ∷ []
one-ok (r ∷ []) _ = r , refl
one-ok []                ()
one-ok (_ ∷ _ ∷ _)       ()
