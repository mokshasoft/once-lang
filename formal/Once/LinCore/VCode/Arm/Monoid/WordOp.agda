-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Monoid.WordOp — plan 0.159 T3b S4 (D768; D666, D685): ★ A TABLE ENTRY'S MONOID on
-- the target's wrapping words: commutative, words equal after `norm` (`2 ^ bits`), its unit the
-- entry's unit literal. The arm's folds are `OrderedFold`'s over it.
------------------------------------------------------------------------

open import Data.Nat.Base using (ℕ; _+_; _%_)
open import Data.Nat.Properties using (+-assoc; +-comm; +-identityʳ)
open import Data.Nat.DivMod using (%-distribˡ-+; m%n%n≡m%n)
open import Data.Integer.Base using (+_; -[1+_])
open import Data.Bool.Base using (Bool; true; false)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂)
import Once.Spec.Word as OnceWord
open import Level using (0ℓ)
open import Algebra.Structures using (IsCommutativeMonoid)
open import Algebra.Bundles using (CommutativeMonoid)
open import Once.LinCore.CoreOpt.Recognise.Entry using (Entry; plus; unitLit)
import Once.LinCore.VCode.Arm.Monoid.OrderedFold

module Once.LinCore.VCode.Arm.Monoid.WordOp (bits : ℕ) where

open OnceWord.Width bits using (Word; modulus; modulus≢0; norm; fromℤ; _⊕_)

norm-norm : ∀ x → norm (norm x) ≡ norm x
norm-norm x = m%n%n≡m%n x modulus

-- ★ an entry's op on words
op : Entry → Word → Word → Word
op plus = _⊕_

-- its answer is a word
op-normed : ∀ e x y → norm (op e x y) ≡ op e x y
op-normed plus x y = norm-norm (x + y)

-- a literal's word is a word
fromℤ-normed : ∀ c → norm (fromℤ c) ≡ fromℤ c
fromℤ-normed (+ n)    = norm-norm n
fromℤ-normed -[1+ n ] = norm-norm _

------------------------------------------------------------------------
-- the wrapping add
------------------------------------------------------------------------

private
  -- `norm` absorbs an inner `norm` on either side
  norm-l : ∀ a b → norm (norm a + b) ≡ norm (a + b)
  norm-l a b =
    trans (%-distribˡ-+ (a % modulus) b modulus)
          (trans (cong (λ t → (t + b % modulus) % modulus) (m%n%n≡m%n a modulus))
                 (sym (%-distribˡ-+ a b modulus)))

  norm-r : ∀ a b → norm (a + norm b) ≡ norm (a + b)
  norm-r a b = trans (cong norm (+-comm a (norm b))) (trans (norm-l b a) (cong norm (+-comm b a)))

  both : ∀ x u → norm (x + u) ≡ norm (norm x + norm u)
  both x u = trans (sym (norm-l x u)) (sym (norm-r (norm x) u))

  cong⊕ : ∀ {x y u v} → norm x ≡ norm y → norm u ≡ norm v → norm (x ⊕ u) ≡ norm (y ⊕ v)
  cong⊕ {x} {y} {u} {v} p q =
    trans (norm-norm (x + u)) (trans (both x u) (trans (cong₂ (λ a b → norm (a + b)) p q) (trans (sym (both y v)) (sym (norm-norm (y + v))))))

  assoc⊕ : ∀ x y z → norm ((x ⊕ y) ⊕ z) ≡ norm (x ⊕ (y ⊕ z))
  assoc⊕ x y z =
    trans (norm-norm (norm (x + y) + z)) (trans (norm-l (x + y) z) (trans (cong norm (+-assoc x y z))
      (trans (sym (norm-r x (y + z))) (sym (norm-norm (x + norm (y + z)))))))

  -- the unit literal's word is the add's unit (`fromℤ 0 = norm 0`)
  idˡ⊕ : ∀ x → norm (norm 0 ⊕ x) ≡ norm x
  idˡ⊕ x = trans (norm-norm (norm 0 + x)) (norm-l 0 x)

  comm⊕ : ∀ x y → norm (x ⊕ y) ≡ norm (y ⊕ x)
  comm⊕ x y = cong (λ t → norm (norm t)) (+-comm x y)

------------------------------------------------------------------------
-- ★★ the entry's monoid
------------------------------------------------------------------------

wordMonoid : Entry → CommutativeMonoid 0ℓ 0ℓ
wordMonoid e = record
  { Carrier = Word ; _≈_ = λ x y → norm x ≡ norm y ; _∙_ = op e ; ε = fromℤ (unitLit e) ; isCommutativeMonoid = isCM e }
  where
    isCM : ∀ e → IsCommutativeMonoid (λ x y → norm x ≡ norm y) (op e) (fromℤ (unitLit e))
    isCM plus = record
      { isMonoid = record
        { isSemigroup = record
          { isMagma = record { isEquivalence = record { refl = refl ; sym = sym ; trans = trans } ; ∙-cong = cong⊕ }
          ; assoc = assoc⊕ }
        ; identity = idˡ⊕ , (λ x → trans (comm⊕ x (norm 0)) (idˡ⊕ x)) }
      ; comm = comm⊕ }

------------------------------------------------------------------------
-- ★ the arm's folds (`OrderedFold` over it) stay words
------------------------------------------------------------------------

module Folds (e : Entry) where
  open Once.LinCore.VCode.Arm.Monoid.OrderedFold (wordMonoid e) using (addO; lfold; rfold)

  addO-normed : ∀ hf x y → norm (addO hf x y) ≡ addO hf x y
  addO-normed true  x y = op-normed e x y
  addO-normed false x y = op-normed e y x

  lfold-normed : ∀ hf a hs → norm a ≡ a → norm (lfold hf a hs) ≡ lfold hf a hs
  lfold-normed hf a []       q = q
  lfold-normed hf a (h ∷ hs) q = lfold-normed hf (addO hf h a) hs (addO-normed hf h a)

  rfold-normed : ∀ hf k hs → norm k ≡ k → norm (rfold hf k hs) ≡ rfold hf k hs
  rfold-normed hf k []       q = q
  rfold-normed hf k (h ∷ hs) q = addO-normed hf h _
