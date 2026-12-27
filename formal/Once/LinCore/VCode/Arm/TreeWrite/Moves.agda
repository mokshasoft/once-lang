-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.Moves — plan 0.159, the other tree walks, mirror M3: ★ A WALK'S CHILDREN MOVED
-- AMONG THEMSELVES. A node written in place puts at child field `q` the walked node's child `src q`
-- (`Lowering.TreeWrite.src`); the children are permuted when `map src ks` is a permutation of `ks`, decided per program
-- (`isPerm`, each element taken out once: `perm-↭`), so a child moves onto a child (`src-in`) and the children's cells
-- are the walked node's, reordered.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

module Once.LinCore.VCode.Arm.TreeWrite.Moves where

open import Data.Nat using (ℕ; _≟_)
open import Data.Bool.Base using (Bool; true; false)
open import Data.List using (List; []; _∷_; map)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (_×_; _,_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; ↭-refl; ↭-sym; ↭-trans; prep; swap)
import Data.List.Relation.Binary.Permutation.Propositional.Properties
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)

-- `ys` with one `x` taken out
consM : ℕ → Maybe (List ℕ) → Maybe (List ℕ)
consM y (just zs) = just (y ∷ zs)
consM y nothing   = nothing

del   : ℕ → List ℕ → Maybe (List ℕ)
delBy : ∀ x y → List ℕ → Dec (x ≡ y) → Maybe (List ℕ)
del x []       = nothing
del x (y ∷ ys) = delBy x y ys (x ≟ y)
delBy x y ys (yes _) = just ys
delBy x y ys (no _)  = consM y (del x ys)

-- ★ `xs` a permutation of `ys`: each of `xs` taken out of `ys` in turn, nothing left
isPerm  : List ℕ → List ℕ → Bool
isPermM : List ℕ → Maybe (List ℕ) → Bool
isPerm []       []      = true
isPerm []       (_ ∷ _) = false
isPerm (x ∷ xs) ys      = isPermM xs (del x ys)
isPermM xs (just zs) = isPerm xs zs
isPermM xs nothing   = false

-- (taking `x` out leaves `ys` but `x`)
del-↭   : ∀ x ys {zs} → del x ys ≡ just zs → ys ↭ x ∷ zs
delBy-↭ : ∀ x y ys (d : Dec (x ≡ y)) {zs} → delBy x y ys d ≡ just zs → y ∷ ys ↭ x ∷ zs
del-↭ x []       ()
del-↭ x (y ∷ ys) q = delBy-↭ x y ys (x ≟ y) q
delBy-↭ x y ys (yes refl) refl = ↭-refl
delBy-↭ x y ys (no _) q = byM (del x ys) refl q
  where
    byM : (m : Maybe (List ℕ)) → del x ys ≡ m → ∀ {zs} → consM y m ≡ just zs → y ∷ ys ↭ x ∷ zs
    byM (just ws) e refl = ↭-trans (prep y (del-↭ x ys e)) (swap y x ↭-refl)
    byM nothing   e ()

-- ★ the check is sound
perm-↭  : ∀ xs ys → isPerm xs ys ≡ true → xs ↭ ys
permM-↭ : ∀ x xs ys (m : Maybe (List ℕ)) → del x ys ≡ m → isPermM xs m ≡ true → x ∷ xs ↭ ys
perm-↭ []       []      _ = ↭-refl
perm-↭ []       (_ ∷ _) ()
perm-↭ (x ∷ xs) ys q = permM-↭ x xs ys (del x ys) refl q
permM-↭ x xs ys (just zs) e q = ↭-trans (prep x (perm-↭ xs zs q)) (↭-sym (del-↭ x ys e))
permM-↭ x xs ys nothing   e ()

-- ★ a child moves onto a child
src-in : ∀ (src : ℕ → ℕ) ks → map src ks ↭ ks → ∀ {k} → k ∈ ks → src k ∈ ks
src-in src ks pm km = Data.List.Relation.Binary.Permutation.Propositional.Properties.∈-resp-↭ pm (∈-map⁺ src km)
