-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.Image.Configurations (was `Code`, T4b) — plan 0.146 A16 (D429): the machine's SHAPES and
-- CONFIGURATIONS, which the image's machine runs over (D508: A16's own
-- instructions and lowering, `comp`, retired with its model machine).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}


open import Agda.Builtin.Equality using (_≡_; refl)
open import Relation.Binary.PropositionalEquality using (sym; trans; cong; subst)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Data.Product using (_×_)
open import Data.Unit using (⊤; tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Bool using (Bool; true; false)
open import Data.Nat using (ℕ; zero; suc; _+_; _∸_; _≤_; z≤n; s≤s; _≟_)
open import Data.Nat.Properties using (n∸n≡0)
open import Data.List using (List; []; _∷_; _++_; map)
open import Data.List.Membership.Propositional using (_∈_)
import Data.List.Relation.Unary.Any as Any
open import Data.List.Properties using (++-assoc; ++-identityʳ; map-++)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.All.Properties using (++⁺)
open import Relation.Nullary using (yes; no)
open import Once.Spec.Numerics using (TargetNum)
open import Data.Sum using (inj₁; inj₂)
open import Once.LinCore.Core.FlatTypes using (Base; FTy)
open import Once.LinCore.Events.FreeMonoid

module Once.LinCore.Image.Configurations
  (fmt : TargetNum)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.Core.FlatTypes using (Base)
open import Once.IR.Semantics.Trace using (T)
open Sg using (env)
open import Once.LinCore.Core.Values fmt bw

------------------------------------------------------------------------
-- 1. THE MACHINE.
------------------------------------------------------------------------

-- a frame: one word (where to return), in a heap block of its own
fsz : ℕ
fsz = 1

-- the machine's shape: the environment's types and the operands'
infix 4 _∣_
record Sh : Set where
  constructor _∣_
  field env ops : List LTy

infixr 5 _∷ˢ_
data Stk : List LTy → Set where
  []ˢ  : Stk []
  _∷ˢ_ : ∀ {A S} → MV A → Stk S → Stk (A ∷ S)

-- the environment's slots (D429 amended): a VIEW, or a LEND's slot, whose
-- view is the pair of what was lent and the value `x` lent beside it, which
-- the slot owns until `eunlend` hands it back. Which slots are lends is the
-- lowering's (each `elend` is matched by an `eunlend` in the code); the tag is
-- kept here for the proof, and the machine reads only `see`
data Slots : List LTy → Set where
  []ᵉ : Slots []
  vw  : ∀ {E Es} → MV E → Slots Es → Slots (E ∷ Es)
  ln  : ∀ {E X Es} → MV E → MV X → Slots (E ∷ Es) → Slots ((E ⊗t X) ∷ E ∷ Es)

see : ∀ {E Es} → Slots (E ∷ Es) → MV E
see (vw e _)   = e
see (ln e x _) = mpair e x

-- the slots below the top one
tailˢ : ∀ {E Es} → Slots (E ∷ Es) → Slots Es
tailˢ (vw _ es)   = es
tailˢ (ln _ _ es) = es

-- ★ D520: what an entry below the top shows, by its place
seeAt : ∀ {T Es} → T ∈ Es → Slots Es → MV T
seeAt (Any.here refl) es = see es
seeAt (Any.there q)   es = seeAt q (tailˢ es)

infix 4 _∥_
record Cfg (sh : Sh) : Set where
  constructor _∥_
  field envs : Slots (Sh.env sh)
        opds : Stk (Sh.ops sh)

-- a closed program starts with nothing lent and nothing given
start : Cfg (One ∷ [] ∣ One ∷ [])
start = vw mone []ᵉ ∥ mone ∷ˢ []ˢ
