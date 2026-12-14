-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.CoreOpt.Recognise.Store — the store arm's reader, stage 1:
-- a MAP (prototype, plan 0.159 list-build SA; docs/compiler/cata-levers/list-build.md L2).
--
-- `cata (nil ▽ λ(x,r). In (inr (h x , r)))` over a list of words, into a list of words of the
-- same cell shape, is `map h`: the free monoid's homomorphism `concatMap ([_] ∘ h)` at one cell
-- per element. Owned, each cell is rewritten in place (its head `h x`, its link kept). Read on
-- the algebra's normal forms (`CoreOpt.Normalise`): nil a nil node, cons a cons node whose head is
-- a pure expression of the head `v0` alone and whose tail is the folded tail `v1`.
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.CoreOpt.Recognise.Store (fmt : TargetNum) where

open import Data.Bool using (Bool; true; false; _∧_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc)
open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.CoreOpt.Normalise fmt using (normal; envOf; SV; sv-unit; sv-pair; sv-inl; sv-inr; sv-var; sv-lit; sv-op; sv-in; pureSig)

-- ★ what a map is read as: the new head, a normal form of the head `v0`
data StoreMap : Set where
  smap : SV → StoreMap

-- a list of one word per cell
wordList : LF → Bool
wordList (Kone ⊕f (Kb b ⊗f Idf)) = true
{-# CATCHALL #-}
wordList _ = false

-- the result a list of one word per cell (the same cell shape: rewritten in place)
wordListT : LTy → Bool
wordListT (μt G) = wordList G
{-# CATCHALL #-}
wordListT _ = false

-- a pure expression of the head alone
headOnly : SV → Bool
headOnly (sv-var zero)    = true
headOnly (sv-lit v)       = true
headOnly sv-unit          = true
headOnly (sv-pair a b)    = headOnly a ∧ headOnly b
headOnly (sv-op s a)      = pureSig s ∧ headOnly a
{-# CATCHALL #-}
headOnly _                = false

isNilN : Maybe SV → Bool
isNilN (just (sv-in (sv-inl sv-unit))) = true
{-# CATCHALL #-}
isNilN _ = false

consHeadOf : Maybe SV → Maybe SV
consHeadOf (just (sv-in (sv-inr (sv-pair h (sv-var (suc zero)))))) = just h
{-# CATCHALL #-}
consHeadOf _ = nothing

mapIf : Bool → SV → Maybe StoreMap
mapIf true  h = just (smap h)
mapIf false h = nothing

readMap : Bool → Maybe SV → Maybe StoreMap
readMap true  (just h) = mapIf (headOnly h) h
readMap true  nothing  = nothing
readMap false m        = nothing

-- ★ the reader
storeFold? : ∀ {Γ E A} (ds : Defs Γ) (F : LF) → Tm Γ E (LF∙ F A) A → Maybe StoreMap
storeFold? {E = E} {A = A} ds F alg =
  readMap (wordList F ∧ wordListT A ∧ isNilN (normal ds alg (envOf E) (sv-inl sv-unit)))
          (consHeadOf (normal ds alg (envOf E) (sv-inr (sv-pair (sv-var 0) (sv-var 1)))))
