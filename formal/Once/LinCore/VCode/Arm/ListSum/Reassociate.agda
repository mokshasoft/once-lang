-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.ListSum.Reassociate (was `VSumArith`, T4b) — plan 0.159 R2b (D659 O2, D666): ★ THE SUM'S
-- REASSOCIATION. The image folds a list right (`x₁ ⊕ (x₂ ⊕ (… ⊕ c))`, the
-- cata's algebra on the way back); the arm's loop folds it left from 0
-- (`((0 ⊕ x₁) ⊕ x₂ …) ⊕ c`, the hand loop). On the target's wrapping
-- words (`Width._⊕_ = norm (x + y)`) both are the total's `norm`, in either
-- operand order: the add is the sum modulo `2 ^ bits`.
------------------------------------------------------------------------

open import Data.Nat.Base using (ℕ; _+_; _%_)
open import Data.Nat.Properties using (+-assoc; +-comm; +-identityʳ)
open import Data.Nat.DivMod using (%-distribˡ-+; m%n%n≡m%n)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Product.Base using (_,_)
open import Data.List.Base using (List; []; _∷_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂)
import Once.Spec.Word as OnceWord
open import Level using (0ℓ)
open import Algebra.Bundles using (Monoid)

module Once.LinCore.VCode.Arm.ListSum.Reassociate (bits : ℕ) where

open OnceWord.Width bits using (Word; modulus; modulus≢0; norm; _⊕_)

-- the add, its operands in the algebra's order (`hFirst`: the head first)
addO : Bool → Word → Word → Word
addO true  h a = h ⊕ a
addO false h a = a ⊕ h

addO-⊕ : ∀ hf h a → addO hf h a ≡ h ⊕ a
addO-⊕ true  h a = refl
addO-⊕ false h a = cong norm (+-comm a h)

total : List Word → ℕ
total []       = 0
total (x ∷ xs) = x + total xs

-- `norm` absorbs an inner `norm` on either side
norm-l : ∀ a b → norm (norm a + b) ≡ norm (a + b)
norm-l a b =
  trans (%-distribˡ-+ (a % modulus) b modulus)
        (trans (cong (λ t → (t + b % modulus) % modulus) (m%n%n≡m%n a modulus))
               (sym (%-distribˡ-+ a b modulus)))

norm-r : ∀ a b → norm (a + norm b) ≡ norm (a + b)
norm-r a b = trans (cong norm (+-comm a (norm b))) (trans (norm-l b a) (cong norm (+-comm b a)))

-- ★ the loop's left fold: the accumulator, then each head added
lfold : Bool → Word → List Word → Word
lfold hf a []       = a
lfold hf a (h ∷ hs) = lfold hf (addO hf h a) hs

lfold-norm : ∀ hf a hs → norm (lfold hf a hs) ≡ norm (a + total hs)
lfold-norm hf a []       = cong norm (sym (+-identityʳ a))
lfold-norm hf a (h ∷ hs) =
  trans (lfold-norm hf (addO hf h a) hs)
    (trans (cong (λ t → norm (t + total hs)) (addO-⊕ hf h a))
      (trans (norm-l (h + a) (total hs))
        (cong norm (trans (cong (_+ total hs) (+-comm h a)) (+-assoc a h (total hs))))))

-- ★ the image's right fold: each head added to the rest's fold, the constant at nil
rfold : Bool → Word → List Word → Word
rfold hf c []       = c
rfold hf c (h ∷ hs) = addO hf h (rfold hf c hs)

rfold-norm : ∀ hf c hs → norm (rfold hf c hs) ≡ norm (total hs + c)
rfold-norm hf c []       = refl
rfold-norm hf c (h ∷ hs) =
  trans (cong norm (addO-⊕ hf h r))
    (trans (m%n%n≡m%n (h + r) modulus)
      (trans (sym (norm-r h r))
        (trans (cong (λ t → norm (h + t)) (rfold-norm hf c hs))
          (trans (norm-r h (total hs + c)) (cong norm (sym (+-assoc h (total hs) c)))))))
  where r = rfold hf c hs

-- ★★ THE REASSOCIATION: the loop's answer is the image's, modulo `2 ^ bits`
-- (a nonzero constant added after the loop; at 0 the loop's accumulator itself)
reassoc : ∀ hf c hs → norm (addO hf c (lfold hf 0 hs)) ≡ norm (rfold hf c hs)
reassoc hf c hs =
  trans (cong norm (addO-⊕ hf c L))
    (trans (m%n%n≡m%n (c + L) modulus)
      (trans (sym (norm-r c L))
        (trans (cong (λ t → norm (c + t)) (lfold-norm hf 0 hs))
          (trans (norm-r c (total hs))
            (trans (cong norm (+-comm c (total hs))) (sym (rfold-norm hf c hs)))))))
  where L = lfold hf 0 hs

reassoc0 : ∀ hf hs → norm (lfold hf 0 hs) ≡ norm (rfold hf 0 hs)
reassoc0 hf hs = trans (lfold-norm hf 0 hs) (trans (cong norm (sym (+-identityʳ (total hs)))) (sym (rfold-norm hf 0 hs)))

------------------------------------------------------------------------
-- ★ D685: the wrapping words are a monoid under `⊕` (equal after `norm`), so `VCode.Arm.Monoid.ForwardFold.reassoc`
-- applies to them: the forward loop needs associativity and the unit, not commutativity
------------------------------------------------------------------------

private
  nn : ∀ x → norm (norm x) ≡ norm x
  nn x = m%n%n≡m%n x modulus

  both : ∀ x u → norm (x + u) ≡ norm (norm x + norm u)
  both x u = trans (sym (norm-l x u)) (sym (norm-r (norm x) u))

  cong⊕ : ∀ {x y u v} → norm x ≡ norm y → norm u ≡ norm v → norm (x ⊕ u) ≡ norm (y ⊕ v)
  cong⊕ {x} {y} {u} {v} p q =
    trans (nn (x + u)) (trans (both x u) (trans (cong₂ (λ a b → norm (a + b)) p q) (trans (sym (both y v)) (sym (nn (y + v))))))

  assoc⊕ : ∀ x y z → norm ((x ⊕ y) ⊕ z) ≡ norm (x ⊕ (y ⊕ z))
  assoc⊕ x y z =
    trans (nn (norm (x + y) + z)) (trans (norm-l (x + y) z) (trans (cong norm (+-assoc x y z))
      (trans (sym (norm-r x (y + z))) (sym (nn (x + norm (y + z)))))))

wordMonoid : Monoid 0ℓ 0ℓ
wordMonoid = record
  { Carrier = Word ; _≈_ = λ x y → norm x ≡ norm y ; _∙_ = _⊕_ ; ε = 0
  ; isMonoid = record
    { isSemigroup = record
      { isMagma = record { isEquivalence = record { refl = refl ; sym = sym ; trans = trans } ; ∙-cong = cong⊕ }
      ; assoc = assoc⊕ }
    ; identity = (λ x → nn x) , (λ x → trans (nn (x + 0)) (cong norm (+-identityʳ x))) } }
