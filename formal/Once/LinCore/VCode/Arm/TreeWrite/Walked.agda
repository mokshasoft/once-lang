-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.Walked — plan 0.159, the other tree walks, mirror M5: the children a node's code
-- walks, in slot order. Slot `q` walks the child at field `src q` (`Lowering.TreeWrite.childK`): the values at fields
-- `ys` (`walk`), each found at its field among `js` (`find`). A fact pointwise over the fields holds over the walked
-- ones (`pw-walk`); where the fields are distinct and `ys` permutes them, the walked values permute the values
-- (`walk-↭`). A map walks every child at its own field (`find-self`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

module Once.LinCore.VCode.Arm.TreeWrite.Walked where

open import Data.Nat using (ℕ; zero; suc; _≡ᵇ_)
import Data.Nat.Properties
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
import Data.Bool.Base
open import Data.List using (List; []; _∷_; map; length)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
import Data.List.Relation.Unary.AllPairs
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; ↭-trans; ↭-reflexive)
import Data.List.Relation.Binary.Permutation.Propositional.Properties
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary using (¬_)
open import Data.Unit.Base using (tt)
import Data.Empty

private
  self≡ᵇ : ∀ n → (n ≡ᵇ n) ≡ true
  self≡ᵇ zero    = refl
  self≡ᵇ (suc n) = self≡ᵇ n

  ≡ᵇ-eq : ∀ {m n} → (m ≡ᵇ n) ≡ true → m ≡ n
  ≡ᵇ-eq {m} {n} e = Data.Nat.Properties.≡ᵇ⇒≡ m n (subst Data.Bool.Base.T (sym e) tt)

  ≢-ᵇ : ∀ {m n} → ¬ n ≡ m → (m ≡ᵇ n) ≡ false
  ≢-ᵇ {m} {n} ne = go (m ≡ᵇ n) refl
    where
      go : ∀ b → (m ≡ᵇ n) ≡ b → (m ≡ᵇ n) ≡ false
      go true  e = Data.Empty.⊥-elim (ne (sym (≡ᵇ-eq e)))
      go false e = e

-- ★ a fact pointwise over fields and values
data PW {X : Set} (P : ℕ → X → Set) : List ℕ → List X → Set where
  pw[] : PW P [] []
  pw∷  : ∀ {j k js ks} → P j k → PW P js ks → PW P (j ∷ js) (k ∷ ks)

module _ {X : Set} (d : X) where

  -- the value at field `y`: the first of the fields equal to it, `d` where none is
  find : List ℕ → List X → ℕ → X
  find []       _        y = d
  find (j ∷ js) []       y = d
  find (j ∷ js) (k ∷ ks) y = if y ≡ᵇ j then k else find js ks y

  -- ★ the values at the fields `ys`, in their order
  walk : List ℕ → List X → List ℕ → List X
  walk js ks ys = map (find js ks) ys

  -- (a field other than the first: found among the rest)
  find-skip : ∀ {j k js ks y} → ¬ j ≡ y → find (j ∷ js) (k ∷ ks) y ≡ find js ks y
  find-skip {j} {k} {js} {ks} {y} ne = cong (λ b → if b then k else find js ks y) (≢-ᵇ ne)

  map-skip : ∀ {j k} js ks ys → All (λ y → ¬ j ≡ y) ys → map (find (j ∷ js) (k ∷ ks)) ys ≡ map (find js ks) ys
  map-skip js ks []       _        = refl
  map-skip js ks (y ∷ ys) (ne Data.List.Relation.Unary.All.∷ a) = cong₂ _∷_ (find-skip {js = js} {ks = ks} ne) (map-skip js ks ys a)

  -- ★ distinct fields, as many values: each field finds its own (a map walks every child at its field)
  find-self : ∀ js ks → Unique js → length js ≡ length ks → walk js ks js ≡ ks
  find-self []       []       _        _ = refl
  find-self (j ∷ js) (k ∷ ks) (u Data.List.Relation.Unary.AllPairs.∷ us) l =
    cong₂ _∷_ (cong (λ b → if b then k else find js ks j) (self≡ᵇ j))
              (trans (map-skip js ks js u) (find-self js ks us (Data.Nat.Properties.suc-injective l)))

  -- ★ distinct fields, `ys` a permutation of them: the walked values permute the values
  walk-↭ : ∀ js ks ys → Unique js → length js ≡ length ks → ys ↭ js → walk js ks ys ↭ ks
  walk-↭ js ks ys u l p =
    ↭-trans (Data.List.Relation.Binary.Permutation.Propositional.Properties.map⁺ (find js ks) p) (↭-reflexive (find-self js ks u l))

  pw-find : ∀ {P js ks y} → PW P js ks → y ∈ js → P y (find js ks y)
  pw-go : ∀ {P j k js ks y} → P j k → PW P js ks → y ∈ js → ∀ b → (y ≡ᵇ j) ≡ b → P y (find (j ∷ js) (k ∷ ks) y)
  pw-find {P} (pw∷ {j} {k} {js} {ks} pk ps) (here refl) = subst (λ b → P j (if b then k else find js ks j)) (sym (self≡ᵇ j)) pk
  pw-find (pw∷ pk ps) {-y-} (there m) = pw-go pk ps m _ refl
  pw-go {P} {j} {k} {js} {ks} {y} pk ps m true e =
    subst (λ b → P y (if b then k else find js ks y)) (sym e) (subst (λ z → P z k) (sym (≡ᵇ-eq e)) pk)
  pw-go {P} {j} {k} {js} {ks} {y} pk ps m false e = subst (λ b → P y (if b then k else find js ks y)) (sym e) (pw-find ps m)

  -- ★ … holds over the walked fields
  pw-walk : ∀ {P js ks} ys → PW P js ks → (∀ {y} → y ∈ ys → y ∈ js) → PW P ys (walk js ks ys)
  pw-walk []       ps sub = pw[]
  pw-walk (y ∷ ys) ps sub = pw∷ (pw-find ps (sub (here refl))) (pw-walk ys ps (λ m → sub (there m)))

-- ★ a node's walked children, its first child the default (a node has one)
wks : ∀ {X : Set} → List ℕ → List ℕ → List X → List X
wks js ys []       = []
wks js ys (k ∷ ks) = walk k js (k ∷ ks) ys

wks-↭ : ∀ {X : Set} j js ys (ks : List X) → Unique (j ∷ js) → length (j ∷ js) ≡ length ks → ys ↭ j ∷ js → wks (j ∷ js) ys ks ↭ ks
wks-↭ j js ys (k ∷ ks) u l p = walk-↭ k (j ∷ js) (k ∷ ks) ys u l p

wks-pw : ∀ {X : Set} {P : ℕ → X → Set} {js ks} ys → PW P js ks → (∀ {y} → y ∈ ys → y ∈ js) → PW P ys (wks js ys ks)
wks-pw {ks = []}    []       pw[]      sub = pw[]
wks-pw {ks = []}    (y ∷ ys) pw[]      sub = Data.Empty.⊥-elim (no∈ (sub (here refl)))
  where no∈ : ∀ {z : ℕ} → z ∈ [] → Data.Empty.⊥
        no∈ ()
wks-pw {ks = k ∷ ks} ys       (pw∷ h r) sub = pw-walk k ys (pw∷ h r) sub

-- (each child walked at its own field: the children)
wks-self : ∀ {X : Set} js (ks : List X) → Unique js → length js ≡ length ks → wks js js ks ≡ ks
wks-self js []       u l = refl
wks-self js (k ∷ ks) u l = find-self k js (k ∷ ks) u l
