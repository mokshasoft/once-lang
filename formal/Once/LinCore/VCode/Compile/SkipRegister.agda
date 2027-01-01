-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Compile.SkipRegister — plan 0.159 step 4a (3d): A COLOURING THAT LEAVES ONE REGISTER FREE. Of `k`
-- registers the last (`k ∸ 1`) is the frame's in a function that pushes and has a frame (`Emit.EmitAt.regFramed`, D809): its
-- names are coloured in the `k ∸ 1` others, and the colours from there on moved one up (`skip`). `Embed`: what a move of
-- colours from `k₀` registers to `k` keeps, all that the checker's facts ask (`Check.Valid`): the move of none (`same`) is any
-- other function's.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

module Once.LinCore.VCode.Compile.SkipRegister where

open import Data.Nat.Base using (ℕ; zero; suc; _∸_; _⊓_; _<_; _≤_; z≤n; s≤s; _<ᵇ_; _≤ᵇ_)
open import Data.Nat.Properties using (<ᵇ⇒<; <⇒<ᵇ; ≤ᵇ⇒≤; ≤⇒≤ᵇ; ≮⇒≥; ≰⇒>; <⇒≱; ≤-trans; ≤-refl; <-≤-trans; ≤-<-trans; n≤1+n; m∸n≤m; m⊓n≤m; m⊓n≤n; ≤-total; m≤n⇒m⊓n≡m; m≥n⇒m⊓n≡n; suc-injective)
open import Data.Bool.Base using (Bool; true; false; if_then_else_; T)
open import Data.Empty using (⊥-elim)
open import Data.Product.Base using (_×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)

-- a colour, past the register left free
skip : ℕ → ℕ → ℕ
skip k c = if c <ᵇ k ∸ 1 then c else suc c

-- their count: one more where any is past it
count : ℕ → ℕ → ℕ
count k m = if m ≤ᵇ k ∸ 1 then m else suc m

record Embed (k k₀ : ℕ) (g g# : ℕ → ℕ) : Set where
  field
    inj    : ∀ x y → g x ≡ g y → x ≡ y
    reg    : ∀ c → (g c <ᵇ k) ≡ (c <ᵇ k₀)
    bound  : ∀ b c → b ⊓ k₀ ≤ c → b ⊓ k ≤ g c
    inside : ∀ c m → c < m → g c < g# m

same : ∀ k → Embed k k (λ c → c) (λ m → m)
same k = record { inj = λ x y e → e ; reg = λ c → refl ; bound = λ b c e → e ; inside = λ c m e → e }

private
  yes-b : ∀ {b} → T b → b ≡ true
  yes-b {true} _ = refl

  no-b : ∀ {b} → (T b → T false) → b ≡ false
  no-b {false} _ = refl
  no-b {true}  f = ⊥-elim (f tt)

  cases : ∀ k c → (c < k ∸ 1 × skip k c ≡ c) ⊎ (k ∸ 1 ≤ c × skip k c ≡ suc c)
  cases k c = go (c <ᵇ k ∸ 1) refl
    where
      go : ∀ b → (c <ᵇ k ∸ 1) ≡ b → (c < k ∸ 1 × (if b then c else suc c) ≡ c) ⊎ (k ∸ 1 ≤ c × (if b then c else suc c) ≡ suc c)
      go true  e = inj₁ (<ᵇ⇒< c (k ∸ 1) (subst T (sym e) tt) , refl)
      go false e = inj₂ (≮⇒≥ (λ l → subst T e (<⇒<ᵇ l)) , refl)

  counts : ∀ k m → count k m ≡ m ⊎ count k m ≡ suc m
  counts k m = go (m ≤ᵇ k ∸ 1)
    where
      go : ∀ b → (if b then m else suc m) ≡ m ⊎ (if b then m else suc m) ≡ suc m
      go true  = inj₁ refl
      go false = inj₂ refl

  count-≥ : ∀ k m → m ≤ count k m
  count-≥ k m = at (counts k m)
    where
      at : count k m ≡ m ⊎ count k m ≡ suc m → m ≤ count k m
      at (inj₁ e) = subst (m ≤_) (sym e) ≤-refl
      at (inj₂ e) = subst (m ≤_) (sym e) (n≤1+n m)

  count-past : ∀ k m → k ∸ 1 < m → count k m ≡ suc m
  count-past k m l = cong (λ b → if b then m else suc m) (no-b (λ t → <⇒≱ l (≤ᵇ⇒≤ m (k ∸ 1) t)))

  up : ∀ k {c} → k ∸ 1 ≤ c → k ≤ suc c
  up zero    l = z≤n
  up (suc k) l = s≤s l

-- ★ the frame's register left free
skips : ∀ k → Embed k (k ∸ 1) (skip k) (count k)
skips k = record { inj = λ x y e → inj′ x y e (cases k x) (cases k y) ; reg = λ c → reg′ c (cases k c)
                 ; bound = λ b c e → bound′ b c e (cases k c) ; inside = λ c m l → inside′ c m l (cases k c) }
  where
    C : ℕ → Set
    C c = (c < k ∸ 1 × skip k c ≡ c) ⊎ (k ∸ 1 ≤ c × skip k c ≡ suc c)

    inj′ : ∀ x y → skip k x ≡ skip k y → C x → C y → x ≡ y
    inj′ x y e (inj₁ (_ , p)) (inj₁ (_ , q)) = trans (sym p) (trans e q)
    inj′ x y e (inj₂ (_ , p)) (inj₂ (_ , q)) = suc-injective (trans (sym p) (trans e q))
    inj′ x y e (inj₁ (l , p)) (inj₂ (m , q)) =
      ⊥-elim (<⇒≱ (subst (_< k ∸ 1) (trans (sym p) (trans e q)) l) (≤-trans m (n≤1+n y)))
    inj′ x y e (inj₂ (m , p)) (inj₁ (l , q)) =
      ⊥-elim (<⇒≱ (subst (_< k ∸ 1) (trans (sym q) (trans (sym e) p)) l) (≤-trans m (n≤1+n x)))

    reg′ : ∀ c → C c → (skip k c <ᵇ k) ≡ (c <ᵇ k ∸ 1)
    reg′ c (inj₁ (l , p)) = trans (cong (_<ᵇ k) p) (trans (yes-b (<⇒<ᵇ (<-≤-trans l (m∸n≤m k 1)))) (sym (yes-b (<⇒<ᵇ l))))
    reg′ c (inj₂ (m , p)) = trans (cong (_<ᵇ k) p) (trans (no-b (λ t → <⇒≱ (<ᵇ⇒< (suc c) k t) (up k m))) (sym (no-b (λ t → <⇒≱ (<ᵇ⇒< c (k ∸ 1) t) m))))

    bound′ : ∀ b c → b ⊓ (k ∸ 1) ≤ c → C c → b ⊓ k ≤ skip k c
    bound′ b c e (inj₂ (m , p)) = subst (b ⊓ k ≤_) (sym p) (≤-trans (m⊓n≤n b k) (up k m))
    bound′ b c e (inj₁ (l , p)) = subst (b ⊓ k ≤_) (sym p) (≤-trans (m⊓n≤m b k) (low (≤-total b (k ∸ 1))))
      where
        low : (b ≤ k ∸ 1) ⊎ (k ∸ 1 ≤ b) → b ≤ c
        low (inj₁ b≤) = subst (_≤ c) (m≤n⇒m⊓n≡m b≤) e
        low (inj₂ ≤b) = ⊥-elim (<⇒≱ l (subst (_≤ c) (m≥n⇒m⊓n≡n ≤b) e))

    inside′ : ∀ c m → c < m → C c → skip k c < count k m
    inside′ c m l (inj₁ (_ , p)) = subst (_< count k m) (sym p) (<-≤-trans l (count-≥ k m))
    inside′ c m l (inj₂ (n , p)) = subst (_< count k m) (sym p) (subst (suc c <_) (sym (count-past k m (≤-<-trans n l))) (s≤s l))
