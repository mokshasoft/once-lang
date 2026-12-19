-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Arith.Machine.ReciprocalLaws — plan 0.159 P1: a division by a literal through its reciprocal
-- (`Arith.Machine.Reciprocal`) is exact, for every divisor below half the modulus and every dividend.
--   `Good n M s`      : what the search finds: `M·n = 2^(W+s) + e`, `0 < e ≤ 2^(s+1)`, `2^s < n`
--   `reciprocal-good` : the search finds it
--   `trunc`           : then `⌊z·M / 2^(W+s)⌋`, plus 1 for a negative `z`, is `z / n` rounded towards 0
--   `quotW`, `remW`   : the same on words, the product's high word and the shifts as the machine has them
------------------------------------------------------------------------

open import Data.Nat.Base using (ℕ; zero; suc; _^_; _<_; _≤_; _∸_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; cong₂; sym; trans; subst; subst₂)

module Once.Arith.Machine.ReciprocalLaws (bits b : ℕ) (eqb : bits ≡ suc b) where

import Data.Nat.Base as ℕ
import Data.Nat.Properties as NP
import Data.Nat.DivMod as ND
import Data.Nat.Tactic.RingSolver
import Data.Integer.Tactic.RingSolver
open import Data.Bool.Base using (Bool; true; false; if_then_else_; T; _∧_)
open import Data.Bool.Properties using (∧-zeroʳ)
open import Data.Unit.Base using (tt)
open import Data.Empty using (⊥-elim)
import Data.Integer.Base as Z
open import Data.Integer.Base using (ℤ; +_; -[1+_]; 0ℤ; 1ℤ; +≤+; +<+; sign; ∣_∣; _◃_)
open import Data.Integer.DivMod using (_/ℕ_)
import Data.Integer.Properties as ZP
import Data.Sign.Base as Sign
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Once.Spec.Word using (module Width)
import Once.Word
open import Once.Arith.Machine.Reciprocal using (recipAt; recipFrom; reciprocal)
open import Once.Arith.Machine.FloorLaws using (floor-unique; floor-≥; floor-<; floor-+; floor-floor; div-unique; module Residue)

open Width bits
open Residue bits

private
  module L = Once.Word.WidthLaws bits

  H≤D : half ≤ modulus
  H≤D = NP.<⇒≤ (L.half<modulus b eqb)

  nz : ∀ s → ℕ.NonZero (2 ^ s)
  nz s = NP.m^n≢0 2 s

  nzP : ∀ s → ℕ.NonZero (modulus ℕ.* 2 ^ s)
  nzP s = NP.m*n≢0 modulus (2 ^ s) {{modulus≢0}} {{nz s}}

------------------------------------------------------------------------
-- what the search finds

record Good (n M s : ℕ) : Set where
  constructor good
  field
    e     : ℕ
    exact : M ℕ.* n ≡ modulus ℕ.* 2 ^ s ℕ.+ e
    pos   : 0 < e
    small : e ≤ 2 ^ suc s
    err   : e ≤ n
    shift : 2 ^ s < n

private
  -- a natural is below the next multiple
  next : ∀ a m → a < suc (a ℕ./ suc m) ℕ.* suc m
  next a m = subst (_< suc (a ℕ./ suc m) ℕ.* suc m) (sym (ND.m≡m%n+[m/n]*n a (suc m)))
               (NP.+-monoˡ-< ((a ℕ./ suc m) ℕ.* suc m) (ND.m%n<n a (suc m)))

  module At (m s : ℕ) where
    P M e : ℕ
    P = 2 ^ (bits ℕ.+ s)
    M = recipAt bits m s
    e = M ℕ.* suc m ∸ P

    P<M : P < M ℕ.* suc m
    P<M = next P m

    ex : M ℕ.* suc m ≡ modulus ℕ.* 2 ^ s ℕ.+ e
    ex = trans (sym (NP.m+[n∸m]≡n (NP.<⇒≤ P<M))) (cong (ℕ._+ e) (NP.^-distribˡ-+-* 2 bits s))

    e≤n : e ≤ suc m
    e≤n = NP.m≤n+o⇒m∸n≤o (M ℕ.* suc m) P
            (subst (M ℕ.* suc m ≤_) (NP.+-comm (suc m) P) (NP.+-monoʳ-≤ (suc m) (ND.m/n*n≤m P (suc m))))

recip-good : ∀ m r s → r ℕ.+ s ≡ bits → suc m ≤ modulus → 2 ^ s < suc m
           → Good (suc m) (proj₁ (recipFrom bits m r s)) (proj₂ (recipFrom bits m r s))
recip-good m zero    s e le lt = ⊥-elim (NP.<⇒≱ lt (subst (λ k → suc m ≤ 2 ^ k) (sym e) le))
recip-good m (suc r) s e le lt = go (A.e ℕ.≤ᵇ 2 ^ suc s) refl
  where
    module A = At m s

    go : ∀ c → (A.e ℕ.≤ᵇ 2 ^ suc s) ≡ c
       → Good (suc m) (proj₁ (if c then (A.M , s) else recipFrom bits m r (suc s))) (proj₂ (if c then (A.M , s) else recipFrom bits m r (suc s)))
    go true  q = good A.e A.ex (NP.m<n⇒0<n∸m A.P<M) (NP.≤ᵇ⇒≤ A.e (2 ^ suc s) (subst T (sym q) tt)) A.e≤n lt
    go false q = recip-good m r (suc s) (trans (NP.+-suc r s) e) le
                   (NP.<-≤-trans (NP.≰⇒> (λ p → subst T q (NP.≤⇒≤ᵇ p))) A.e≤n)

-- ★ the search's reciprocal and shift are good
reciprocal-good : ∀ m → suc (suc m) ≤ modulus → Good (suc (suc m)) (proj₁ (reciprocal bits (suc m))) (proj₂ (reciprocal bits (suc m)))
reciprocal-good m le = recip-good (suc m) bits 0 (NP.+-identityʳ bits) le (ℕ.s≤s (ℕ.s≤s ℕ.z≤n))

------------------------------------------------------------------------
-- the quotient, on naturals

private
  module Nat (m M s : ℕ) (G : Good (suc m) M s) where
    open Good G
    n P : ℕ
    n = suc m
    P = modulus ℕ.* 2 ^ s

    -- the reciprocal is a word or the modulus
    M≤D : M ≤ modulus
    M≤D = ℕ.s≤s⁻¹ (NP.*-cancelʳ-< n M (suc modulus)
            (subst₂ _<_ (sym exact) (NP.+-comm (modulus ℕ.* n) n)
              (NP.+-mono-<-≤ (NP.*-monoʳ-< modulus {{modulus≢0}} shift) err)))

    0<M : 0 < M
    0<M = NP.n≢0⇒n>0 (λ z → NP.<⇒≱ (NP.<-≤-trans pos (NP.m≤n+m e P)) (subst (_≤ 0) (trans (cong (ℕ._* n) (sym z)) exact) ℕ.z≤n))

    HE : half ℕ.* 2 ^ suc s ≡ P
    HE = trans (eq half (2 ^ s)) (cong (ℕ._* 2 ^ s) (sym (L.mod≡half+half b eqb)))
      where
        eq : ∀ h k → h ℕ.* (2 ℕ.* k) ≡ (h ℕ.+ h) ℕ.* k
        eq = Data.Nat.Tactic.RingSolver.solve-∀

    ae< : ∀ a → a < half → a ℕ.* e < P
    ae< a lt = subst (a ℕ.* e <_) HE (NP.≤-<-trans (NP.*-monoʳ-≤ a small) (NP.*-monoˡ-< (2 ^ suc s) {{nz (suc s)}} lt))

    ae≤ : ∀ a → a ≤ half → a ℕ.* e ≤ P
    ae≤ a le = subst (a ℕ.* e ≤_) HE (NP.*-mono-≤ le small)

    aMn : ∀ a → a ℕ.* M ℕ.* n ≡ a ℕ.* P ℕ.+ a ℕ.* e
    aMn a = trans (NP.*-assoc a M n) (trans (cong (a ℕ.*_) exact) (NP.*-distribˡ-+ a P e))

    private
      sw : ∀ q p n → q ℕ.* n ℕ.* p ≡ q ℕ.* p ℕ.* n
      sw = Data.Nat.Tactic.RingSolver.solve-∀

      -- one more multiple of `P`
      top : ∀ a → P ℕ.+ a ℕ.* P ≤ suc (a ℕ./ n) ℕ.* P ℕ.* n
      top a = subst (P ℕ.+ a ℕ.* P ≤_) (sw (suc (a ℕ./ n)) P n) (NP.*-monoˡ-≤ P (next a m))

    up< : ∀ a → a < half → a ℕ.* M < suc (a ℕ./ n) ℕ.* P
    up< a lt = NP.*-cancelʳ-< n (a ℕ.* M) (suc (a ℕ./ n) ℕ.* P)
      (subst (_< suc (a ℕ./ n) ℕ.* P ℕ.* n) (trans (NP.+-comm (a ℕ.* e) (a ℕ.* P)) (sym (aMn a)))
        (NP.<-≤-trans (NP.+-monoˡ-< (a ℕ.* P) (ae< a lt)) (top a)))

    up≤ : ∀ a → a ≤ half → a ℕ.* M ≤ suc (a ℕ./ n) ℕ.* P
    up≤ a le = NP.*-cancelʳ-≤ (a ℕ.* M) (suc (a ℕ./ n) ℕ.* P) n
      (subst (_≤ suc (a ℕ./ n) ℕ.* P ℕ.* n) (trans (NP.+-comm (a ℕ.* e) (a ℕ.* P)) (sym (aMn a)))
        (NP.≤-trans (NP.+-monoˡ-≤ (a ℕ.* P) (ae≤ a le)) (top a)))

    private
      bot : ∀ a → (a ℕ./ n) ℕ.* P ℕ.* n ≤ a ℕ.* P
      bot a = subst (_≤ a ℕ.* P) (sw (a ℕ./ n) P n) (NP.*-monoˡ-≤ P (ND.m/n*n≤m a n))

    lo≤ : ∀ a → (a ℕ./ n) ℕ.* P ≤ a ℕ.* M
    lo≤ a = NP.*-cancelʳ-≤ ((a ℕ./ n) ℕ.* P) (a ℕ.* M) n
      (subst ((a ℕ./ n) ℕ.* P ℕ.* n ≤_) (sym (aMn a)) (NP.≤-trans (bot a) (NP.m≤m+n (a ℕ.* P) (a ℕ.* e))))

    lo< : ∀ a → (suc a ℕ./ n) ℕ.* P < suc a ℕ.* M
    lo< a = NP.*-cancelʳ-< n ((suc a ℕ./ n) ℕ.* P) (suc a ℕ.* M)
      (subst ((suc a ℕ./ n) ℕ.* P ℕ.* n <_) (sym (aMn (suc a)))
        (NP.≤-<-trans (bot (suc a)) (NP.m<m+n (suc a ℕ.* P) (NP.<-≤-trans pos (NP.m≤m+n e (a ℕ.* e))))))

------------------------------------------------------------------------
-- ★ the quotient, on integers

-- 1 for a negative dividend
adj : ℤ → ℤ
adj (+ _)      = 0ℤ
adj (-[1+ _ ]) = 1ℤ

-- a word's signed reading
Signed : ℤ → Set
Signed z = (Z.- (+ half) Z.≤ z) × (z Z.< + half)

private
  unplus< : ∀ {m n} → + m Z.< + n → m < n
  unplus< (+<+ p) = p

trunc : ∀ m M s → Good (suc m) M s → ∀ z → Signed z
      → _/ℕ_ (z Z.* + M) (modulus ℕ.* 2 ^ s) {{nzP s}} Z.+ adj z ≡ tdivℤ z (+ suc m)
trunc m M s G (+ a) (_ , hi) =
  trans (ZP.+-identityʳ _)
    (trans (floor-unique (+ a Z.* + M) (+ (a ℕ./ suc m)) N.P {{nzP s}}
              (subst₂ Z._≤_ (ZP.pos-* (a ℕ./ suc m) N.P) (ZP.pos-* a M) (+≤+ (N.lo≤ a)))
              (subst₂ Z._<_ (ZP.pos-* a M) (ZP.pos-* (suc (a ℕ./ suc m)) N.P) (+<+ (N.up< a (unplus< hi)))))
      (sym (ZP.+◃n≡+n (a ℕ./ suc m))))
  where module N = Nat m M s G
trunc m M s G (-[1+ a ]) (lo , _) =
  trans (cong (Z._+ 1ℤ)
           (floor-unique (-[1+ a ] Z.* + M) (Z.- (+ suc q)) N.P {{nzP s}}
              (subst₂ Z._≤_ (neg (suc q) N.P) (neg (suc a) M) (ZP.neg-mono-≤ (+≤+ (N.up≤ (suc a) (L.lit-lo b eqb a lo)))))
              (subst₂ Z._<_ (neg (suc a) M) (trans (neg q N.P) (cong (Z._* + N.P) (sym (one (+ q))))) (ZP.neg-mono-< (+<+ (N.lo< a))))))
    (trans (two (+ q)) (sym (ZP.-◃n≡-n q)))
  where
    module N = Nat m M s G
    q : ℕ
    q = suc a ℕ./ suc m

    neg : ∀ x y → Z.- (+ (x ℕ.* y)) ≡ Z.- (+ x) Z.* + y
    neg x y = trans (cong Z.-_ (ZP.pos-* x y)) (ZP.neg-distribˡ-* (+ x) (+ y))

    one : ∀ q → 1ℤ Z.+ Z.- (1ℤ Z.+ q) ≡ Z.- q
    one = Data.Integer.Tactic.RingSolver.solve-∀

    two : ∀ q → Z.- (1ℤ Z.+ q) Z.+ 1ℤ ≡ Z.- q
    two = Data.Integer.Tactic.RingSolver.solve-∀

-- an integer is its quotient times the divisor and its remainder
tdiv-tmod : ∀ z m → z Z.- tdivℤ z (+ suc m) Z.* + suc m ≡ tmodℤ z (+ suc m)
tdiv-tmod (+ a) m =
  trans (cong (λ q → + a Z.- q Z.* + suc m) (ZP.+◃n≡+n (a ℕ./ suc m)))
    (trans (cong (Z._- + (a ℕ./ suc m) Z.* + suc m) (trans (cong +_ (ND.m≡m%n+[m/n]*n a (suc m)))
              (trans (ZP.pos-+ (a ℕ.% suc m) _) (cong (λ q → + (a ℕ.% suc m) Z.+ q) (ZP.pos-* (a ℕ./ suc m) (suc m))))))
      (trans (eq (+ (a ℕ.% suc m)) (+ (a ℕ./ suc m) Z.* + suc m)) (sym (ZP.+◃n≡+n (a ℕ.% suc m)))))
  where
    eq : ∀ r q → (r Z.+ q) Z.- q ≡ r
    eq = Data.Integer.Tactic.RingSolver.solve-∀
tdiv-tmod (-[1+ a ]) m =
  trans (cong (λ q → -[1+ a ] Z.- q Z.* + suc m) (ZP.-◃n≡-n (suc a ℕ./ suc m)))
    (trans (cong (λ x → Z.- x Z.- Z.- (+ (suc a ℕ./ suc m)) Z.* + suc m) (trans (cong +_ (ND.m≡m%n+[m/n]*n (suc a) (suc m)))
              (trans (ZP.pos-+ (suc a ℕ.% suc m) _) (cong (λ q → + (suc a ℕ.% suc m) Z.+ q) (ZP.pos-* (suc a ℕ./ suc m) (suc m))))))
      (trans (eq (+ (suc a ℕ.% suc m)) (+ (suc a ℕ./ suc m)) (+ suc m)) (sym (ZP.-◃n≡-n (suc a ℕ.% suc m)))))
  where
    eq : ∀ r q n → Z.- (r Z.+ q Z.* n) Z.- (Z.- q) Z.* n ≡ Z.- r
    eq = Data.Integer.Tactic.RingSolver.solve-∀

------------------------------------------------------------------------
-- on words: the product's high word and the arithmetic shift, as the machine has them

-- the signed product's high word
highW : Word → Word → Word
highW u v = fromℤ (_/ℕ_ (toℤ u Z.* toℤ v) modulus {{modulus≢0}})

-- a signed word shifted right
sarW : Word → ℕ → Word
sarW w k = fromℤ (_/ℕ_ (toℤ w) (2 ^ k) {{NP.m^n≢0 2 k}})

private
  if-true : ∀ {A : Set} {x y : A} {c} → c ≡ true → (if c then x else y) ≡ x
  if-true refl = refl

  if-false : ∀ {A : Set} {x y : A} {c} → c ≡ false → (if c then x else y) ≡ y
  if-false refl = refl

  toℤ-low : ∀ w → w < half → toℤ w ≡ + w
  toℤ-low w lt = if-true (L.<⇒<ᵇtrue w half lt)

  toℤ-high : ∀ w → half ≤ w → toℤ w ≡ + w Z.- + modulus
  toℤ-high w le = if-false (L.≤⇒<ᵇfalse w half le)

signed : ∀ x → x < modulus → Signed (toℤ x)
signed x lt = go (NP.<-≤-connex x half)
  where
    eq : Z.- (+ half) ≡ + half Z.- + modulus
    eq = trans (e (+ half)) (cong (λ q → + half Z.- q) (trans (sym (ZP.pos-+ half half)) (cong +_ (sym (L.mod≡half+half b eqb)))))
      where
        e : ∀ h → Z.- h ≡ h Z.- (h Z.+ h)
        e = Data.Integer.Tactic.RingSolver.solve-∀

    go : (x < half) ⊎ (half ≤ x) → Signed (toℤ x)
    go (inj₁ l) = subst Signed (sym (toℤ-low x l)) (ZP.≤-trans (ZP.neg-mono-≤ (+≤+ (ℕ.z≤n {half}))) (+≤+ ℕ.z≤n) , +<+ l)
    go (inj₂ g) = subst Signed (sym (toℤ-high x g))
      ( subst (Z._≤ + x Z.- + modulus) (sym eq) (ZP.+-monoˡ-≤ (Z.- (+ modulus)) (+≤+ g))
      , ZP.<-≤-trans (subst (+ x Z.- + modulus Z.<_) (ZP.+-inverseʳ (+ modulus)) (ZP.+-monoˡ-< (Z.- (+ modulus)) (+<+ lt))) (+≤+ ℕ.z≤n))

private
  in-range : ∀ z → Signed z → InRange z
  in-range z (lo , hi) = lo , subst (z Z.≤_) (pr half L.0<half) (ZP.i<j⇒i≤pred[j] hi)
    where
      pr : ∀ h → 0 < h → Z.pred (+ h) ≡ + (h ∸ 1)
      pr (suc h) _ = refl

-- a shift by nothing
sarW-0 : ∀ w → w < modulus → sarW w 0 ≡ w
sarW-0 w lt = trans (cong fromℤ (div-unique (toℤ w) (toℤ w) 0 1 (ℕ.s≤s ℕ.z≤n) (e (toℤ w)))) (fromℤ-toℤ w lt)
  where
    e : ∀ z → z ≡ 0ℤ Z.+ z Z.* 1ℤ
    e = Data.Integer.Tactic.RingSolver.solve-∀

-- a word shifted by all its bits but one: its sign
sarW-sign : ∀ x → x < modulus → sarW x (bits ∸ 1) ≡ fromℤ (Z.- adj (toℤ x))
sarW-sign x lt = cong fromℤ (go (toℤ x) (signed x lt))
  where
    instance
      nzH : ℕ.NonZero half
      nzH = NP.m^n≢0 2 (bits ∸ 1)

    go : ∀ z → Signed z → z /ℕ half ≡ Z.- adj z
    go (+ a)      (_ , hi) = floor-unique (+ a) 0ℤ half (+≤+ ℕ.z≤n) (subst (+ a Z.<_) (sym (ZP.*-identityˡ (+ half))) hi)
    go (-[1+ a ]) (lo , _) = floor-unique (-[1+ a ]) (Z.- 1ℤ) half (subst (Z._≤ -[1+ a ]) (sym (ZP.-1*i≡-i (+ half))) lo) Z.-<+

------------------------------------------------------------------------
-- ★ the division by a literal, on words

private
  module Divisor (m : ℕ) (n<H : suc m < half) (x : Word) where
    z : ℤ
    z = toℤ x

    n-word : fromℤ (+ suc m) ≡ suc m
    n-word = L.norm-id (NP.<-≤-trans n<H H≤D)

    n-neg : (suc m ℕ.≡ᵇ negOne) ≡ false
    n-neg = go (suc m ℕ.≡ᵇ negOne) refl
      where
        go : ∀ c → (suc m ℕ.≡ᵇ negOne) ≡ c → c ≡ false
        go false _ = refl
        go true  e = ⊥-elim (NP.<-irrefl (NP.≡ᵇ⇒≡ (suc m) negOne (subst T (sym e) tt)) (NP.<-≤-trans n<H (L.half≤negOne b eqb)))

    guard : ((x ℕ.≡ᵇ intMin) ∧ (suc m ℕ.≡ᵇ negOne)) ≡ false
    guard = trans (cong ((x ℕ.≡ᵇ intMin) ∧_) n-neg) (∧-zeroʳ (x ℕ.≡ᵇ intMin))

    div-word : x /ˢ fromℤ (+ suc m) ≡ fromℤ (tdivℤ z (+ suc m))
    div-word = trans (cong (x /ˢ_) n-word) (trans (L./ˢ-else x (suc m) refl guard) (cong (λ q → fromℤ (tdivℤ z q)) (toℤ-low (suc m) n<H)))

    mod-word : x %ˢ fromℤ (+ suc m) ≡ fromℤ (tmodℤ z (+ suc m))
    mod-word = trans (cong (x %ˢ_) n-word) (trans (L.%ˢ-else x (suc m) refl guard) (cong (λ q → fromℤ (tmodℤ z q)) (toℤ-low (suc m) n<H)))


module _ (m M s : ℕ) (G : Good (suc m) M s) (n<H : suc m < half) (x : Word) (x<D : x < modulus) where
  private
    module N = Nat m M s G
    z hq : ℤ
    z  = toℤ x
    hq = _/ℕ_ (z Z.* + M) modulus {{modulus≢0}}

    hq-signed : Signed hq
    hq-signed =
      floor-≥ (z Z.* + M) (Z.- (+ half)) modulus {{modulus≢0}}
        (ZP.≤-trans (subst₂ Z._≤_ (ng modulus) (ng M) (ZP.neg-mono-≤ (+≤+ (NP.*-monoʳ-≤ half N.M≤D))))
                    (ZP.*-monoʳ-≤-nonNeg (+ M) (proj₁ (signed x x<D))))
      , floor-< (z Z.* + M) (+ half) modulus {{modulus≢0}}
        (ZP.<-≤-trans (ZP.*-monoʳ-<-pos (+ M) {{Z.positive (+<+ N.0<M)}} (proj₂ (signed x x<D)))
                      (subst₂ Z._≤_ (ZP.pos-* half M) (ZP.pos-* half modulus) (+≤+ (NP.*-monoʳ-≤ half N.M≤D))))
      where
        ng : ∀ k → Z.- (+ (half ℕ.* k)) ≡ Z.- (+ half) Z.* + k
        ng k = trans (cong Z.-_ (ZP.pos-* half k)) (ZP.neg-distribˡ-* (+ half) (+ k))

    -- the reciprocal read as a signed word, where it is negative
    M-high : half ≤ M → toℤ (norm M) ≡ + M Z.- + modulus
    M-high le = go (NP.m≤n⇒m<n∨m≡n N.M≤D)
      where
        go : (M < modulus) ⊎ (M ≡ modulus) → toℤ (norm M) ≡ + M Z.- + modulus
        go (inj₁ lt) = trans (cong toℤ (L.norm-id lt)) (toℤ-high M le)
        go (inj₂ e)  = trans (cong toℤ (trans (cong norm e) (ND.n%n≡0 modulus {{modulus≢0}})))
                         (trans (toℤ-low 0 L.0<half) (trans (sym (ZP.+-inverseʳ (+ modulus))) (cong (λ q → + q Z.- + modulus) (sym e))))

  -- the high word of the product with the reciprocal `M`: of a small reciprocal, or of a large one, the dividend added back
  prodW : Word
  prodW = fromℤ hq

  prodW-low : (half ℕ.≤ᵇ M) ≡ false → highW (norm M) x ≡ prodW
  prodW-low e =
    let lt = NP.≰⇒> (λ p → subst T e (NP.≤⇒≤ᵇ p))
        tM = trans (cong toℤ (L.norm-id (NP.<-≤-trans lt H≤D))) (toℤ-low M lt)
    in cong (λ q → fromℤ (_/ℕ_ q modulus {{modulus≢0}})) (trans (cong (Z._* z) tM) (ZP.*-comm (+ M) z))

  prodW-high : (half ℕ.≤ᵇ M) ≡ true → highW (norm M) x ⊕ x ≡ prodW
  prodW-high e =
    let h  = _/ℕ_ (toℤ (norm M) Z.* z) modulus {{modulus≢0}}
        tM = M-high (NP.≤ᵇ⇒≤ half M (subst T (sym e) tt))
        hh : h ≡ hq Z.+ Z.- z
        hh = trans (cong (λ q → _/ℕ_ q modulus {{modulus≢0}}) (trans (cong (Z._* z) tM) (e₁ (+ M) z (+ modulus))))
                   (floor-+ (z Z.* + M) (Z.- z) modulus {{modulus≢0}})
    in trans (cong (fromℤ h ⊕_) (sym (fromℤ-toℤ x x<D)))
         (trans (fromℤ-⊕ h z) (cong fromℤ (trans (cong (Z._+ z) hh) (e₂ hq z))))
    where
      e₁ : ∀ u z d → (u Z.- d) Z.* z ≡ z Z.* u Z.+ Z.- z Z.* d
      e₁ = Data.Integer.Tactic.RingSolver.solve-∀

      e₂ : ∀ q z → q Z.+ Z.- z Z.+ z ≡ q
      e₂ = Data.Integer.Tactic.RingSolver.solve-∀

  prodW< : prodW < modulus
  prodW< = L.fromℤ-in-range hq

  -- ★ shifted, and 1 added for a negative dividend: the quotient
  quotW : sarW prodW s ⊖ sarW x (bits ∸ 1) ≡ x /ˢ fromℤ (+ suc m)
  quotW =
    let Q = _/ℕ_ (z Z.* + M) (modulus ℕ.* 2 ^ s) {{nzP s}}
        shifted : sarW prodW s ≡ fromℤ Q
        shifted = cong fromℤ (trans (cong (λ q → _/ℕ_ q (2 ^ s) {{nz s}}) (L.toℤ∘fromℤ b eqb hq (in-range hq hq-signed)))
                                    (floor-floor (z Z.* + M) modulus (2 ^ s) {{modulus≢0}} {{nz s}} {{nzP s}}))
    in trans (cong₂ _⊖_ shifted (sarW-sign x x<D))
         (trans (fromℤ-⊖ Q (Z.- adj z))
           (trans (cong fromℤ (trans (cong (λ q → Q Z.+ q) (ZP.neg-involutive (adj z))) (trunc m M s G z (signed x x<D)))) (sym (Divisor.div-word m n<H x))))

-- ★ the remainder, from the quotient
remW : ∀ m → suc m < half → ∀ x → x < modulus → x ⊖ (x /ˢ fromℤ (+ suc m)) ⊗ fromℤ (+ suc m) ≡ x %ˢ fromℤ (+ suc m)
remW m n<H x x<D =
  trans (cong₂ _⊖_ (sym (fromℤ-toℤ x x<D)) (trans (cong (_⊗ fromℤ (+ suc m)) (Divisor.div-word m n<H x)) (fromℤ-⊗ (tdivℤ (toℤ x) (+ suc m)) (+ suc m))))
    (trans (fromℤ-⊖ (toℤ x) (tdivℤ (toℤ x) (+ suc m) Z.* + suc m)) (trans (cong fromℤ (tdiv-tmod (toℤ x) m)) (sym (Divisor.mod-word m n<H x))))

half<modulus : half < modulus
half<modulus = L.half<modulus b eqb

-- by 1: the dividend, and nothing left
private
  ◃0 : ∀ s → (s ◃ 0) ≡ 0ℤ
  ◃0 s = refl

  mod-1ℤ : ∀ z → tmodℤ z (+ 1) ≡ 0ℤ
  mod-1ℤ z = trans (cong (sign z ◃_) (ND.n%1≡0 ∣ z ∣)) (◃0 (sign z))

  div-1ℤ : ∀ z → tdivℤ z (+ 1) ≡ z
  div-1ℤ z = trans (e z (tdivℤ z (+ 1))) (trans (cong (λ q → z Z.- q) (trans (tdiv-tmod z 0) (mod-1ℤ z))) (ZP.+-identityʳ z))
    where
      e : ∀ z q → q ≡ z Z.- (z Z.- q Z.* 1ℤ)
      e = Data.Integer.Tactic.RingSolver.solve-∀

div-1 : 1 < half → ∀ x → x < modulus → x /ˢ fromℤ (+ 1) ≡ x
div-1 nH x lt = trans (Divisor.div-word 0 nH x) (trans (cong fromℤ (div-1ℤ (toℤ x))) (fromℤ-toℤ x lt))

mod-1 : 1 < half → ∀ x → x < modulus → x %ˢ fromℤ (+ 1) ≡ norm 0
mod-1 nH x lt = trans (Divisor.mod-word 0 nH x) (cong fromℤ (mod-1ℤ (toℤ x)))
