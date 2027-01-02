-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Arith.Machine.FloorLaws — plan 0.159 P1: an integer's division rounded down (`_/ℕ_`, what an arithmetic
-- shift and a product's high word compute), and a word as an integer's residue: `fromℤ` takes `+`, `−`, `*` to the
-- word's. Both from one fact, a quotient and a remainder are unique (`div-unique`).
------------------------------------------------------------------------

module Once.Arith.Machine.FloorLaws where

import Data.Nat.Base as ℕ
import Data.Nat.Properties
import Data.Nat.DivMod
open import Data.Nat.Base using (ℕ; suc)
open import Data.Bool.Base using (Bool; true; false; if_then_else_; T)
open import Data.Unit.Base using (tt)
open import Data.Integer.Base using (ℤ; +_; -[1+_]; _+_; _*_; _-_; -_; _≤_; _<_; 0ℤ; 1ℤ; +≤+; +<+)
open import Data.Integer.DivMod using (_/ℕ_; _%ℕ_; [n/ℕd]*d≤n; n<s[n/ℕd]*d)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; cong₂; sym; trans; subst; subst₂)
open import Once.Spec.Word using (module Width)
import Once.Word

------------------------------------------------------------------------
-- the quotient rounded down

private
  below : ∀ p q d .{{_ : ℕ.NonZero d}} → p * + d < (1ℤ + q) * + d → p ≤ q
  below p q d lt = subst (p ≤_) (ZP.pred-suc q) (ZP.i<j⇒i≤pred[j] (ZP.*-cancelʳ-<-nonNeg {p} {1ℤ + q} (+ d) lt))

-- ★ the one integer `q` with `q·d ≤ z < (1+q)·d`
floor-unique : ∀ z q d .{{_ : ℕ.NonZero d}} → q * + d ≤ z → z < (1ℤ + q) * + d → z /ℕ d ≡ q
floor-unique z q d lo hi =
  ZP.≤-antisym (below (z /ℕ d) q d (ZP.≤-<-trans ([n/ℕd]*d≤n z d) hi))
               (below q (z /ℕ d) d (ZP.≤-<-trans lo (n<s[n/ℕd]*d z d)))

private
  one-more : ∀ q d → d + q * d ≡ (1ℤ + q) * d
  one-more = solve-∀

-- ★ a quotient, from its remainder
div-unique : ∀ z q r d .{{_ : ℕ.NonZero d}} → r ℕ.< d → z ≡ + r + q * + d → z /ℕ d ≡ q
div-unique z q r d lt e =
  floor-unique z q d (subst (q * + d ≤_) (sym e) (ZP.i≤j+i (q * + d) (+ r)))
    (subst₂ _<_ (sym e) (one-more q (+ d)) (ZP.+-monoˡ-< (q * + d) (+<+ lt)))

-- a lower bound of the quotient, and an upper
floor-≥ : ∀ z q d .{{_ : ℕ.NonZero d}} → q * + d ≤ z → q ≤ z /ℕ d
floor-≥ z q d le = below q (z /ℕ d) d (ZP.≤-<-trans le (n<s[n/ℕd]*d z d))

floor-< : ∀ z q d .{{_ : ℕ.NonZero d}} → z < q * + d → z /ℕ d < q
floor-< z q d lt = ZP.*-cancelʳ-<-nonNeg {z /ℕ d} {q} (+ d) (ZP.≤-<-trans ([n/ℕd]*d≤n z d) lt)

-- the quotient of a multiple of the divisor added
floor-+ : ∀ z k d .{{_ : ℕ.NonZero d}} → (z + k * + d) /ℕ d ≡ z /ℕ d + k
floor-+ z k d =
  floor-unique (z + k * + d) (z /ℕ d + k) d
    (subst (_≤ z + k * + d) (sym (ZP.*-distribʳ-+ (+ d) (z /ℕ d) k)) (ZP.+-monoˡ-≤ (k * + d) ([n/ℕd]*d≤n z d)))
    (subst (z + k * + d <_) (eq (z /ℕ d) k (+ d)) (ZP.+-monoˡ-< (k * + d) (n<s[n/ℕd]*d z d)))
  where
    eq : ∀ q k d → (1ℤ + q) * d + k * d ≡ (1ℤ + (q + k)) * d
    eq = solve-∀

-- a quotient's quotient
floor-floor : ∀ z d e .{{_ : ℕ.NonZero d}} .{{_ : ℕ.NonZero e}} .{{_ : ℕ.NonZero (d ℕ.* e)}} → (z /ℕ d) /ℕ e ≡ z /ℕ (d ℕ.* e)
floor-floor z d e = sym (floor-unique z q (d ℕ.* e) lo hi)
  where
    x q : ℤ
    x = z /ℕ d
    q = x /ℕ e

    sw : ∀ q d e → q * (d * e) ≡ q * e * d
    sw = solve-∀

    at : ∀ p → p * + (d ℕ.* e) ≡ p * + e * + d
    at p = trans (cong (p *_) (ZP.pos-* d e)) (sw p (+ d) (+ e))

    lo : q * + (d ℕ.* e) ≤ z
    lo = subst (_≤ z) (sym (at q)) (ZP.≤-trans (ZP.*-monoʳ-≤-nonNeg (+ d) ([n/ℕd]*d≤n x e)) ([n/ℕd]*d≤n z d))

    hi : z < (1ℤ + q) * + (d ℕ.* e)
    hi = subst (z <_) (sym (at (1ℤ + q)))
           (ZP.<-≤-trans (n<s[n/ℕd]*d z d) (ZP.*-monoʳ-≤-nonNeg (+ d) (ZP.i<j⇒suc[i]≤j (n<s[n/ℕd]*d x e))))

------------------------------------------------------------------------
-- a word is an integer's residue

module Residue (bits : ℕ) where
  open Width bits

  private
    module L = Once.Word.WidthLaws bits

    D : ℤ
    D = + modulus

    -- a natural's residue
    nat : ∀ n → + n ≡ + norm n + + (n ℕ./ modulus) * D
    nat n = trans (cong +_ (Data.Nat.DivMod.m≡m%n+[m/n]*n n modulus))
              (trans (ZP.pos-+ (norm n) _) (cong (λ q → + norm n + q) (ZP.pos-* (n ℕ./ modulus) modulus)))

    minus : ∀ n → n ℕ.≤ modulus → + (modulus ℕ.∸ n) ≡ D - + n
    minus n le = sym (trans (ZP.m-n≡m⊖n modulus n) (ZP.⊖-≥ le))

  -- ★ an integer is its word and a multiple of the modulus
  residue : ∀ z → Σ ℤ (λ q → z ≡ + fromℤ z + q * D)
  residue (+ n)      = + (n ℕ./ modulus) , nat n
  residue (-[1+ n ]) =
    let r = norm (suc n)
        t = modulus ℕ.∸ r
    in + (t ℕ./ modulus) - 1ℤ - + (suc n ℕ./ modulus)
     , trans (cong -_ (nat (suc n)))
         (trans (eq₁ (+ r) (+ (suc n ℕ./ modulus)) D)
           (trans (cong (λ q → q - D - + (suc n ℕ./ modulus) * D)
                        (trans (sym (minus r (Data.Nat.Properties.<⇒≤ (L.norm-range (suc n))))) (nat t)))
             (eq₂ (+ norm t) (+ (t ℕ./ modulus)) (+ (suc n ℕ./ modulus)) D)))
    where
      eq₁ : ∀ r k d → - (r + k * d) ≡ (d - r) - d - k * d
      eq₁ = solve-∀

      eq₂ : ∀ a h k d → (a + h * d) - d - k * d ≡ a + (h - 1ℤ - k) * d
      eq₂ = solve-∀

  private
    cancel : ∀ a b c → a + c ≡ b + c → a ≡ b
    cancel a b c e = trans (eq a c) (trans (cong (_- c) e) (sym (eq b c)))
      where
        eq : ∀ a c → a ≡ (a + c) - c
        eq = solve-∀

  -- ★ the word of an integer, from any residue below the modulus
  word-of : ∀ z r q → r ℕ.< modulus → z ≡ + r + q * D → fromℤ z ≡ r
  word-of z r q lt e =
    let p  = proj₁ (residue z)
        e′ = proj₂ (residue z)
        pq = trans (sym (div-unique z p (fromℤ z) modulus (L.fromℤ-in-range z) e′)) (div-unique z q r modulus lt e)
    in ZP.+-injective (cancel (+ fromℤ z) (+ r) (q * D)
         (trans (cong (λ k → + fromℤ z + k * D) (sym pq)) (trans (sym e′) e)))

  private
    -- an operation on words, from the integers' (`v` the word before it is reduced)
    op : ∀ z v k → z ≡ + v + k * D → norm v ≡ fromℤ z
    op z v k e = sym (word-of z (norm v) (+ (v ℕ./ modulus) + k) (L.norm-range v)
                        (trans e (trans (cong (_+ k * D) (nat v)) (eq (+ norm v) (+ (v ℕ./ modulus)) k D))))
      where
        eq : ∀ a h k d → a + h * d + k * d ≡ a + (h + k) * d
        eq = solve-∀

  fromℤ-⊕ : ∀ x y → fromℤ x ⊕ fromℤ y ≡ fromℤ (x + y)
  fromℤ-⊕ x y =
    op (x + y) (fromℤ x ℕ.+ fromℤ y) (proj₁ (residue x) + proj₁ (residue y))
      (trans (cong₂ _+_ (proj₂ (residue x)) (proj₂ (residue y)))
        (trans (eq (+ fromℤ x) (proj₁ (residue x)) (+ fromℤ y) (proj₁ (residue y)) D)
               (cong (_+ (proj₁ (residue x) + proj₁ (residue y)) * D) (sym (ZP.pos-+ (fromℤ x) (fromℤ y))))))
    where
      eq : ∀ a p b q d → (a + p * d) + (b + q * d) ≡ (a + b) + (p + q) * d
      eq = solve-∀

  fromℤ-⊖ : ∀ x y → fromℤ x ⊖ fromℤ y ≡ fromℤ (x - y)
  fromℤ-⊖ x y =
    op (x - y) (fromℤ x ℕ.+ (modulus ℕ.∸ fromℤ y)) (proj₁ (residue x) - proj₁ (residue y) - 1ℤ)
      (trans (cong₂ _-_ (proj₂ (residue x)) (proj₂ (residue y)))
        (trans (eq (+ fromℤ x) (proj₁ (residue x)) (+ fromℤ y) (proj₁ (residue y)) D)
               (cong (_+ (proj₁ (residue x) - proj₁ (residue y) - 1ℤ) * D)
                  (sym (trans (ZP.pos-+ (fromℤ x) _) (cong (λ q → + fromℤ x + q) (minus (fromℤ y) (Data.Nat.Properties.<⇒≤ (L.fromℤ-in-range y)))))))))
    where
      eq : ∀ a p b q d → (a + p * d) - (b + q * d) ≡ (a + (d - b)) + (p - q - 1ℤ) * d
      eq = solve-∀

  fromℤ-⊗ : ∀ x y → fromℤ x ⊗ fromℤ y ≡ fromℤ (x * y)
  fromℤ-⊗ x y =
    let a = + fromℤ x
        b = + fromℤ y
        p = proj₁ (residue x)
        q = proj₁ (residue y)
    in op (x * y) (fromℤ x ℕ.* fromℤ y) (a * q + p * b + p * q * D)
      (trans (cong₂ _*_ (proj₂ (residue x)) (proj₂ (residue y)))
        (trans (eq a p b q D) (cong (_+ (a * q + p * b + p * q * D) * D) (sym (ZP.pos-* (fromℤ x) (fromℤ y))))))
    where
      eq : ∀ a p b q d → (a + p * d) * (b + q * d) ≡ a * b + (a * q + p * b + p * q * d) * d
      eq = solve-∀

  -- a word's signed reading, its word again
  fromℤ-toℤ : ∀ w → w ℕ.< modulus → fromℤ (toℤ w) ≡ w
  fromℤ-toℤ w lt = go (w ℕ.<ᵇ half)
    where
      eq : ∀ a d → a - d ≡ a + (- 1ℤ) * d
      eq = solve-∀

      go : ∀ b → fromℤ (if b then + w else + w - D) ≡ w
      go true  = L.norm-id lt
      go false = word-of (+ w - D) w (- 1ℤ) lt (eq (+ w) D)
