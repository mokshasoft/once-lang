-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.Image.Holds (was `Held`, T4b) — plan 0.146 A16 (D429 amended): WHAT A CONFIGURATION
-- HOLDS: its operands, and the value each lend's slot keeps until it hands it
-- back (`ln`). The other slots are views, and own nothing. (D508: A16's model
-- machine and its invariant are retired; the image's is `Image.HoldsImage`.)
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Agda.Builtin.Equality using (_≡_)
open import Relation.Binary.PropositionalEquality.Core using (trans)
open import Agda.Builtin.Sigma using (_,_)
open import Data.Product.Base using (_×_)
open import Data.Unit.Base using (⊤)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; z≤n; s≤s)
open import Data.List.Base using (_∷_)
open import Data.Nat.Properties using (≤-trans; m≤m+n; m≤n+m; +-comm; suc-injective)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.Image.Holds
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Events.Semantics fmt ans bw using (Heap; cnt)
open import Once.LinCore.Image.Configurations fmt bw using (Slots; []ᵉ; vw; ln; see; Stk; []ˢ; _∷ˢ_; Cfg; _∥_)

------------------------------------------------------------------------
-- 1. WHAT A CONFIGURATION HOLDS.
------------------------------------------------------------------------

-- the slots own the values lent beside a view
own : ∀ {Es} → Slots Es → Heap
own []ᵉ         i = 0
own (vw e es)   i = own es i
own (ln e x es) i = cnt x i + own es i

held : ∀ {S} → Stk S → Heap
held []ˢ       i = 0
held (v ∷ˢ os) i = cnt v i + held os i

Owned : ∀ {sh} → Cfg sh → Heap
Owned (es ∥ os) i = own es i + held os i

-- every cell of `V` is one of `W`'s
Within : Heap → Heap → Set
Within V W = ∀ i → 1 ≤ V i → 1 ≤ W i

-- a slot sees only cells owned below it
Sees : ∀ {Es} → Slots Es → Set
Sees []ᵉ         = ⊤
Sees (vw e es)   = Within (cnt e) (own es) × Sees es
Sees (ln e x es) = Within (cnt e) (own es) × Sees es

private
  split : ∀ a {b c} → (1 ≤ a → 1 ≤ c) → 1 ≤ a + b → 1 ≤ b + c
  split zero    {b} {c} f l = ≤-trans l (m≤m+n b c)
  split (suc a) {b} {c} f l = ≤-trans (f (s≤s z≤n)) (m≤n+m c b)

  cancelˡ : ∀ c {a b} → c + a ≡ c + b → a ≡ b
  cancelˡ zero    e = e
  cancelˡ (suc c) e = cancelˡ c (suc-injective e)

  cancelʳ : ∀ c {a b} → a + c ≡ b + c → a ≡ b
  cancelʳ c {a} {b} e = cancelˡ c (trans (+-comm c a) (trans e (+-comm b c)))

-- the top slot's view is owned below or by it
see-own : ∀ {E Es} (es : Slots (E ∷ Es)) → Sees es → Within (cnt (see es)) (own es)
see-own (vw e es)   (w , _) = w
see-own (ln e x es) (w , _) i p = split (cnt e i) (w i) p
