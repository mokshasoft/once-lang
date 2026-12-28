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
open import Data.Maybe.Base using (Maybe; just; nothing)
import Data.Maybe.Base
import Data.Bool.Base
open import Data.List using (List; []; _∷_; map; length)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
import Data.List.Relation.Unary.AllPairs
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; ↭-trans; ↭-reflexive)
import Data.List.Relation.Binary.Permutation.Propositional
import Data.List.Membership.Propositional.Properties
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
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

-- ★ `f` one to one over distinct values
uniq-map-inj : ∀ {f : ℕ → ℕ} {xs a b} → Unique (map f xs) → a ∈ xs → b ∈ xs → f a ≡ f b → a ≡ b
uniq-map-inj {f} {x ∷ xs} u (here refl) (here refl) e = refl
uniq-map-inj {f} {x ∷ xs} (u Data.List.Relation.Unary.AllPairs.∷ us) (here refl) (there mb) e =
  Data.Empty.⊥-elim (Data.List.Relation.Unary.All.lookup u (Data.List.Membership.Propositional.Properties.∈-map⁺ f mb) e)
uniq-map-inj {f} {x ∷ xs} (u Data.List.Relation.Unary.AllPairs.∷ us) (there ma) (here refl) e =
  Data.Empty.⊥-elim (Data.List.Relation.Unary.All.lookup u (Data.List.Membership.Propositional.Properties.∈-map⁺ f ma) (sym e))
uniq-map-inj {f} {x ∷ xs} (u Data.List.Relation.Unary.AllPairs.∷ us) (there ma) (there mb) e = uniq-map-inj us ma mb e

-- ★★ THE WALK UNDONE: where `src` permutes the fields `ks`, the field each field is walked from (`inv`), found among
-- the walked ones; `src` after it, and it after `src`, the field itself
module Inv (src : ℕ → ℕ) (ks : List ℕ) where
  inv : ℕ → ℕ
  inv k = find k (map src ks) ks k

  private
    pw-src : ∀ js → (∀ {x} → x ∈ js → x ∈ ks) → PW (λ y x → (src x ≡ y) × (x ∈ ks)) (map src js) js
    pw-src []       sub = pw[]
    pw-src (j ∷ js) sub = pw∷ (refl , sub (here refl)) (pw-src js (λ m → sub (there m)))

    at : ∀ {k} → k ∈ map src ks → (src (inv k) ≡ k) × (inv k ∈ ks)
    at {k} m = pw-find k (pw-src ks (λ x → x)) m

  src-inv : ∀ {k} → k ∈ map src ks → src (inv k) ≡ k
  src-inv m = proj₁ (at m)

  inv-in : ∀ {k} → k ∈ map src ks → inv k ∈ ks
  inv-in m = proj₂ (at m)

  inv-src : Unique (map src ks) → ∀ {j} → j ∈ ks → inv (src j) ≡ j
  inv-src u {j} m = let ms = Data.List.Membership.Propositional.Properties.∈-map⁺ src m in uniq-map-inj u (inv-in ms) m (src-inv ms)

  -- (`inv` permutes the fields too)
  inv-↭ : Unique (map src ks) → map src ks ↭ ks → map inv ks ↭ ks
  inv-↭ u p = ↭-trans (Data.List.Relation.Binary.Permutation.Propositional.Properties.map⁺ inv (Data.List.Relation.Binary.Permutation.Propositional.↭-sym p))
                      (↭-reflexive (go ks (λ m → m)))
    where
      go : ∀ js → (∀ {x} → x ∈ js → x ∈ ks) → map inv (map src js) ≡ js
      go []       sub = refl
      go (j ∷ js) sub = cong₂ _∷_ (inv-src u (sub (here refl))) (go js (λ m → sub (there m)))

-- ★ two facts over one list of values, one over fields `js` and one over `map f js`: both at each field
pw-zip : ∀ {X : Set} {P Q : ℕ → X → Set} {f : ℕ → ℕ} {js ks} → PW P js ks → PW Q (map f js) ks → PW (λ j k → P j k × Q (f j) k) js ks
pw-zip pw[]        pw[]        = pw[]
pw-zip (pw∷ p ps) (pw∷ q qs) = pw∷ (p , q) (pw-zip ps qs)

-- (at a field: its value's)
pw-∈ : ∀ {X : Set} {P : ℕ → X → Set} {js ks j} → PW P js ks → j ∈ js → Σ X λ k → P j k
pw-∈ (pw∷ p ps) (here refl) = _ , p
pw-∈ (pw∷ p ps) (there m)   = pw-∈ ps m

-- (each value also one of a list holding them all)
pw-in : ∀ {X : Set} {P : ℕ → X → Set} {js ks′} {ks : List X} → (∀ {k} → k ∈ ks′ → k ∈ ks) → PW P js ks′ → PW (λ j k → P j k × k ∈ ks) js ks′
pw-in inc pw[]       = pw[]
pw-in inc (pw∷ p ps) = pw∷ (p , inc (here refl)) (pw-in (λ m → inc (there m)) ps)

-- ★★ A PERMUTATION, DECIDED: each value of the first list taken out of the second (`remove`), none left
remove : ℕ → List ℕ → Maybe (List ℕ)
remove x []       = nothing
remove x (y ∷ ys) = if x ≡ᵇ y then just ys else Data.Maybe.Base.map (y ∷_) (remove x ys)

isPerm  : List ℕ → List ℕ → Bool
isPermM : List ℕ → Maybe (List ℕ) → Bool
isPerm []       []      = true
isPerm []       (_ ∷ _) = false
isPerm (x ∷ xs) ys      = isPermM xs (remove x ys)
isPermM xs nothing  = false
isPermM xs (just r) = isPerm xs r

private
  map-just : ∀ {y : ℕ} {r} m → Data.Maybe.Base.map (y ∷_) m ≡ just r → Σ (List ℕ) λ r′ → (m ≡ just r′) × (r ≡ y ∷ r′)
  map-just (just r′) refl = r′ , refl , refl

-- (a value taken out: the rest, it first, a permutation of the list)
remove-↭ : ∀ x ys {r} → remove x ys ≡ just r → ys ↭ x ∷ r
remove-↭ x (y ∷ ys) {r} e = by (x ≡ᵇ y) refl
  where
    by : ∀ b → (x ≡ᵇ y) ≡ b → y ∷ ys ↭ x ∷ r
    by true  q = subst (λ z → z ∷ ys ↭ x ∷ r) (≡ᵇ-eq q)
                   (subst (λ t → x ∷ ys ↭ x ∷ t) (just-inj (trans (sym (cong (λ b → if b then just ys else Data.Maybe.Base.map (y ∷_) (remove x ys)) q)) e)) Data.List.Relation.Binary.Permutation.Propositional.↭-refl)
      where
        just-inj : ∀ {a b : List ℕ} → just a ≡ just b → a ≡ b
        just-inj refl = refl
    by false q = let (r′ , e′ , re) = map-just (remove x ys) (trans (sym (cong (λ b → if b then just ys else Data.Maybe.Base.map (y ∷_) (remove x ys)) q)) e)
                 in subst (λ t → y ∷ ys ↭ x ∷ t) (sym re)
                      (↭-trans (Data.List.Relation.Binary.Permutation.Propositional.prep y (remove-↭ x ys e′))
                               (Data.List.Relation.Binary.Permutation.Propositional.swap y x Data.List.Relation.Binary.Permutation.Propositional.↭-refl))

-- ★ decided so: a permutation
isPerm-sound : ∀ xs ys → isPerm xs ys ≡ true → xs ↭ ys
isPerm-sound []       []       _ = Data.List.Relation.Binary.Permutation.Propositional.↭-refl
isPerm-sound (x ∷ xs) ys       h = go (remove x ys) refl h
  where
    go : ∀ m → remove x ys ≡ m → isPermM xs m ≡ true → x ∷ xs ↭ ys
    go (just r) e h′ = ↭-trans (Data.List.Relation.Binary.Permutation.Propositional.prep x (isPerm-sound xs r h′))
                               (Data.List.Relation.Binary.Permutation.Propositional.↭-sym (remove-↭ x ys e))
