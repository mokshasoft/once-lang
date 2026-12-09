-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson
{-# OPTIONS --guardedness #-}
------------------------------------------------------------------------
-- Once.LinCore.Machine.LabelCount (was `LabelCount`, T4b):
-- Plan 0.159 R4 (g) D601/D602: LABELS COUNTED — how often a label stands in a flat trace; a label standing once is
-- where the jump's scan (`find-label`) lands. Below the emission's image facts (EmitImage) and the function record
-- (EmitCall's FunP carries each of its labels' count in the image).
------------------------------------------------------------------------

open import Once.CCC.FrameSemantics using (FrameSemantics)

module Once.LinCore.Machine.LabelCount {FS : FrameSemantics} where

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_)
import Data.Nat
import Data.Nat.Properties
open import Data.Bool using (Bool; true; false)
import Data.Bool
open import Data.Unit.Base using (tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.CCC.Label using (LabelId; _≡ᵇᴵ_; ≡ᵇᴵ-refl)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open FlatMachine {FS} using (label-of?; fetch; fl-go; fl-at; fl-label-match)

-- an instruction not label `L`
record NL (L : LabelId) (x : AbstractInstr) : Set where
  constructor nl
  field nl-f : ∀ m → label-of? x ≡ just m → (m ≡ᵇᴵ L) ≡ false


bit : Bool → ℕ
bit true  = 1
bit false = 0

labN : Maybe LabelId → LabelId → ℕ
labN nothing  L = 0
labN (just m) L = bit (m ≡ᵇᴵ L)

-- how often label `L` stands in a trace
cnt : LabelId → AbstractTrace → ℕ
cnt L []       = 0
cnt L (x ∷ xs) = labN (label-of? x) L + cnt L xs

cnt-++ : ∀ L xs ys → cnt L (xs ++ ys) ≡ cnt L xs + cnt L ys
cnt-++ L []       ys = refl
cnt-++ L (x ∷ xs) ys = trans (cong (labN (label-of? x) L +_) (cnt-++ L xs ys))
                             (sym (Data.Nat.Properties.+-assoc (labN (label-of? x) L) (cnt L xs) (cnt L ys)))

-- a trace with no label `L`: none counted
cnt-NL : ∀ L xs → All (NL L) xs → cnt L xs ≡ 0
cnt-NL L []       []       = refl
cnt-NL L (x ∷ xs) (p ∷ ps) = trans (cong (_+ cnt L xs) (go (label-of? x) refl)) (cnt-NL L xs ps)
  where
    go : ∀ mo → label-of? x ≡ mo → labN mo L ≡ 0
    go nothing  e = refl
    go (just m) e = cong bit (NL.nl-f p m e)

private
  lab-x : ∀ {x L} → x ≡ instr-ctrl (c-label L) → labN (label-of? x) L ≡ 1
  lab-x {L = L} refl = cong bit (≡ᵇᴵ-refl L)

  le-+ : ∀ a b → 1 ≤ b → 1 Data.Nat.≤ a + b
  le-+ a b le = Data.Nat.Properties.≤-trans le (Data.Nat.Properties.m≤n+m b a)

-- a label standing there: counted
cnt-at : ∀ L xs p → fetch xs p ≡ just (instr-ctrl (c-label L)) → 1 ≤ cnt L xs
cnt-at L (x ∷ xs) zero    e = subst (λ n → 1 ≤ n + cnt L xs) (sym (lab-x (just-inj e))) (Data.Nat.s≤s Data.Nat.z≤n)
  where
    just-inj : ∀ {a b : AbstractInstr} → just a ≡ just b → a ≡ b
    just-inj refl = refl
cnt-at L (x ∷ xs) (suc p) e = le-+ (labN (label-of? x) L) (cnt L xs) (cnt-at L xs p e)

-- ★ a label standing once: the scan from `i` lands where it stands
cnt-find : ∀ L xs i p → cnt L xs ≤ 1 → fetch xs p ≡ just (instr-ctrl (c-label L)) → fl-go xs L i ≡ just (i + p)
cnt-find L (x ∷ xs) i zero e₁ e = trans (go (label-of? x) refl (cong label-of? (just-inj e))) (cong just (sym (Data.Nat.Properties.+-identityʳ i)))
  where
    just-inj : ∀ {a b : AbstractInstr} → just a ≡ just b → a ≡ b
    just-inj refl = refl
    go : ∀ mo → label-of? x ≡ mo → mo ≡ just L → fl-at mo xs L i ≡ just i
    go (just m) _ refl = cong (λ b → fl-label-match b xs L i) (≡ᵇᴵ-refl L)
cnt-find L (x ∷ xs) i (suc p) c e = go (label-of? x) refl
  where
    rest : fl-go xs L (suc i) ≡ just (i + suc p)
    rest = trans (cnt-find L xs (suc i) p (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤n+m (cnt L xs) (labN (label-of? x) L)) c) e)
                 (cong just (sym (Data.Nat.Properties.+-suc i p)))
    one : 1 ≤ cnt L xs
    one = cnt-at L xs p e
    go : ∀ mo → label-of? x ≡ mo → fl-at mo xs L i ≡ just (i + suc p)
    go nothing  _ = rest
    go (just m) q = match (m ≡ᵇᴵ L) refl
      where
        match : ∀ b → (m ≡ᵇᴵ L) ≡ b → fl-label-match b xs L i ≡ just (i + suc p)
        match false _ = rest
        match true  d = ⊥-elim′ (Data.Nat.Properties.<-irrefl refl
                          (Data.Nat.Properties.≤-trans (Data.Nat.s≤s one)
                            (subst (λ n → n + cnt L xs ≤ 1) (trans (cong (λ mo → labN mo L) q) (cong bit d)) c)))
          where
            ⊥-elim′ : ⊥ → fl-label-match true xs L i ≡ just (i + suc p)
            ⊥-elim′ ()

-- how often `t` stands among `a, a+1, …, a+n-1`
cntI : ℕ → ℕ → ℕ → ℕ
cntI t a zero    = 0
cntI t a (suc n) = bit (a Data.Nat.≡ᵇ t) + cntI t (suc a) n

cntI-split : ∀ t a n₁ n₂ → cntI t a (n₁ + n₂) ≡ cntI t a n₁ + cntI t (a + n₁) n₂
cntI-split t a zero     n₂ = cong (λ x → cntI t x n₂) (sym (Data.Nat.Properties.+-identityʳ a))
cntI-split t a (suc n₁) n₂ =
  trans (cong (bit (a Data.Nat.≡ᵇ t) +_) (trans (cntI-split t (suc a) n₁ n₂) (cong (λ x → cntI t (suc a) n₁ + cntI t x n₂) (sym (Data.Nat.Properties.+-suc a n₁)))))
        (sym (Data.Nat.Properties.+-assoc (bit (a Data.Nat.≡ᵇ t)) (cntI t (suc a) n₁) (cntI t (a + suc n₁) n₂)))

private
  bit-≡ᵇ-past : ∀ t a → t Data.Nat.< a → bit (a Data.Nat.≡ᵇ t) ≡ 0
  bit-≡ᵇ-past t a lt = go (a Data.Nat.≡ᵇ t) refl
    where
      go : ∀ b → (a Data.Nat.≡ᵇ t) ≡ b → bit (a Data.Nat.≡ᵇ t) ≡ 0
      go false e = cong bit e
      go true  e = ⊥-elim (Data.Nat.Properties.<-irrefl (sym (Data.Nat.Properties.≡ᵇ⇒≡ a t (subst Data.Bool.T (sym e) tt))) lt)

cntI-past : ∀ t a n → t Data.Nat.< a → cntI t a n ≡ 0
cntI-past t a zero    lt = refl
cntI-past t a (suc n) lt = trans (cong (_+ cntI t (suc a) n) (bit-≡ᵇ-past t a lt)) (cntI-past t (suc a) n (Data.Nat.Properties.m<n⇒m<1+n lt))

-- ★ `t` once at most
cntI-≤1 : ∀ t a n → cntI t a n ≤ 1
cntI-≤1 t a zero    = Data.Nat.z≤n
cntI-≤1 t a (suc n) = go (a Data.Nat.≡ᵇ t) refl
  where
    go : ∀ b → (a Data.Nat.≡ᵇ t) ≡ b → bit (a Data.Nat.≡ᵇ t) + cntI t (suc a) n ≤ 1
    go true  e = subst (λ x → bit x + cntI t (suc a) n ≤ 1) (sym e)
                   (subst (λ x → 1 + x ≤ 1) (sym (cntI-past t (suc a) n (Data.Nat.s≤s (Data.Nat.Properties.≤-reflexive
                      (sym (Data.Nat.Properties.≡ᵇ⇒≡ a t (subst Data.Bool.T (sym e) tt))))))) Data.Nat.Properties.≤-refl)
    go false e = subst (λ x → bit x + cntI t (suc a) n ≤ 1) (sym e) (cntI-≤1 t (suc a) n)

