------------------------------------------------------------------------
-- The signed order of two words in range is a trichotomy (plan 0.165 C1).
--
-- A machine compares two words once and reads its answer off flags: x86
-- `cmp a, b` sets SF to `a <ˢ b` and ZF to `a ≡ b`, and `jg`/`setg` read
-- `not (SF ∨ ZF)`. That this is `b <ˢ a` is the trichotomy of `<ˢ` on words
-- below the modulus, where `toℤ` is injective (above it, `w` and `w + 2^bits`
-- share a signed value). Every arch's compare proof reads it from here.
------------------------------------------------------------------------

open import Data.Nat using (ℕ)

module Once.Arith.SignedOrder (bits : ℕ) where

import Data.Nat as ℕ
import Data.Nat.Properties as ℕP
open import Data.Integer using (ℤ; +_; -[1+_]; _-_; -_)
import Data.Integer
import Data.Integer.Properties as ℤP
open import Data.Bool using (Bool; true; false; not; _∨_; T; if_then_else_)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_)
open import Relation.Nullary.Decidable using (dec-true; dec-false)
open import Relation.Binary.Definitions using (Tri; tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Word using (module Width)
open Width bits using (modulus; half; toℤ; _<ˢ_)

private
  -- a non-negative integer is no negated positive one
  pos≢neg : ∀ a n → 0 ℕ.< n → ¬ (+ a ≡ - (+ n))
  pos≢neg a (ℕ.suc k) _ ()

  -- the high half's signed value, as a negation
  hi-val : ∀ a → a ℕ.< modulus → + a - + modulus ≡ - (+ (modulus ℕ.∸ a))
  hi-val a lt = trans (ℤP.m-n≡m⊖n a modulus) (ℤP.⊖-< lt)

  inj-by : ∀ a b (p q : Bool) → a ℕ.< modulus → b ℕ.< modulus
         → (if p then + a else + a - + modulus) ≡ (if q then + b else + b - + modulus) → a ≡ b
  inj-by a b true  true  la lb e = ℤP.+-injective e
  inj-by a b true  false la lb e = ⊥-elim (pos≢neg a (modulus ℕ.∸ b) (ℕP.m<n⇒0<n∸m lb) (trans e (hi-val b lb)))
  inj-by a b false true  la lb e = ⊥-elim (pos≢neg b (modulus ℕ.∸ a) (ℕP.m<n⇒0<n∸m la) (trans (sym e) (hi-val a la)))
  inj-by a b false false la lb e =
    ℕP.∸-cancelˡ-≡ (ℕP.<⇒≤ la) (ℕP.<⇒≤ lb)
      (ℤP.+-injective (ℤP.neg-injective (trans (sym (hi-val a la)) (trans e (hi-val b lb)))))

-- ★ below the modulus, a word's signed value names it
toℤ-inj : ∀ a b → a ℕ.< modulus → b ℕ.< modulus → toℤ a ≡ toℤ b → a ≡ b
toℤ-inj a b la lb e = inj-by a b (a ℕ.<ᵇ half) (b ℕ.<ᵇ half) la lb e

private
  t-true : ∀ x → T x → x ≡ true
  t-true true _ = refl

  ≡ᵇ-by : ∀ a b → ¬ a ≡ b → ∀ x → (a ℕ.≡ᵇ b) ≡ x → (a ℕ.≡ᵇ b) ≡ false
  ≡ᵇ-by a b ne false e = e
  ≡ᵇ-by a b ne true  e = ⊥-elim (ne (ℕP.≡ᵇ⇒≡ a b (subst T (sym e) _)))

  ≡ᵇ-false : ∀ a b → ¬ a ≡ b → (a ℕ.≡ᵇ b) ≡ false
  ≡ᵇ-false a b ne = ≡ᵇ-by a b ne (a ℕ.≡ᵇ b) refl

  flip-by : ∀ a b → a ℕ.< modulus → b ℕ.< modulus
          → Tri (toℤ a Data.Integer.< toℤ b) (toℤ a ≡ toℤ b) (toℤ b Data.Integer.< toℤ a)
          → (b <ˢ a) ≡ not ((a <ˢ b) ∨ (a ℕ.≡ᵇ b))
  flip-by a b la lb (tri< lt _ ngt) =
    trans (dec-false (toℤ b ℤP.<? toℤ a) ngt) (sym (cong (λ x → not (x ∨ (a ℕ.≡ᵇ b))) (dec-true (toℤ a ℤP.<? toℤ b) lt)))
  flip-by a b la lb (tri≈ nlt eq ngt) =
    trans (dec-false (toℤ b ℤP.<? toℤ a) ngt)
      (sym (trans (cong (λ x → not (x ∨ (a ℕ.≡ᵇ b))) (dec-false (toℤ a ℤP.<? toℤ b) nlt))
                  (cong not (t-true (a ℕ.≡ᵇ b) (ℕP.≡⇒≡ᵇ a b (toℤ-inj a b la lb eq))))))
  flip-by a b la lb (tri> nlt neq gt) =
    trans (dec-true (toℤ b ℤP.<? toℤ a) gt)
      (sym (trans (cong (λ x → not (x ∨ (a ℕ.≡ᵇ b))) (dec-false (toℤ a ℤP.<? toℤ b) nlt))
                  (cong not (≡ᵇ-false a b (λ e → neq (cong toℤ e))))))

-- ★ the greater, as the flags give it: neither less nor equal
gt-flags : ∀ a b → a ℕ.< modulus → b ℕ.< modulus → (b <ˢ a) ≡ not ((a <ˢ b) ∨ (a ℕ.≡ᵇ b))
gt-flags a b la lb = flip-by a b la lb (ℤP.<-cmp (toℤ a) (toℤ b))
