-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.CoreOpt.Recognise.Store — the reader of THE WALK BACK over a list (plan 0.159): a right fold into a
-- word, over heads of one word or a flat product of words, and a scan (the list kept, each head rewritten).
-- Read on the algebra's normal forms (`CoreOpt.Normalise`). A list written element by element (a map, a filter, an
-- expand) is `Recognise.ListWrite`'s; its older readers here were deleted on 2026-12-17 with their loops (no build of
-- the freeze used them).
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.CoreOpt.Recognise.Store (fmt : TargetNum) where

open import Data.Bool using (Bool; true; false; _∧_; if_then_else_)
open import Data.Maybe using (Maybe; just; nothing; _<∣>_; _>>=_)
open import Data.Nat using (ℕ; zero; suc; _+_; _∸_; _≡ᵇ_)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.List using (List; []; _∷_)
open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.CoreOpt.Normalise fmt using (normal; envOf; SV; sv-unit; sv-pair; sv-inl; sv-inr; sv-var; sv-lit; sv-op; sv-in; sv-cond; pureSig)

-- ★ THE WALK BACK, as read: the list's head is `k` words (`v2 … v(k+1)`), `v1` the answer of the tail. Nil's answer,
-- a constant; a cell's, of the head and `v1` (read any number of times); and, where the fold gives its list back too
-- (a scan), each cell's new head, of the same
data StoreMap : Set where
  walk-back : (k : ℕ) → (nil cons : SV) → (head : Maybe SV) → StoreMap

-- a list of one word per cell
wordList : LF → Bool
wordList (Kone ⊕f (Kb b ⊗f Idf)) = true
{-# CATCHALL #-}
wordList _ = false

-- a pure expression of the head and the tail; how often it reads the tail
pureHT : SV → Bool
pureHT (sv-var n)          = true
pureHT (sv-lit v)          = true
pureHT sv-unit             = true
pureHT (sv-pair a b)       = pureHT a ∧ pureHT b
pureHT (sv-op s a)         = pureSig s ∧ pureHT a
{-# CATCHALL #-}
pureHT _                   = false

-- a constant: a literal
isConst : SV → Bool
isConst (sv-lit v) = true
{-# CATCHALL #-}
isConst _ = false

isWordT : LTy → Bool
isWordT (Bt b) = true
{-# CATCHALL #-}
isWordT _ = false

-- (a scan's carrier: a word beside a list of words)
scanT : LTy → Bool
scanT (Bt b ⊗t μt G) = wordList G
{-# CATCHALL #-}
scanT _ = false

-- a list whose head is a flat product of words: the head's functor
flatH : LF → Bool
flatH (Kb b)   = true
flatH (G ⊗f H) = flatH G ∧ flatH H
{-# CATCHALL #-}
flatH G        = false

listHead : LF → Maybe LF
listHead (Kone ⊕f (G ⊗f Idf)) = if flatH G then just G else nothing
{-# CATCHALL #-}
listHead F                    = nothing

-- the head's input, its words numbered from `n`; the next number
headIn : LF → ℕ → SV × ℕ
headIn (Kb b)   n = sv-var n , suc n
headIn (G ⊗f H) n = let (a , m) = headIn G n ; (c , m′) = headIn H m in sv-pair a c , m′
{-# CATCHALL #-}
headIn G        n = sv-unit , n

-- nil's and the cons's normal forms: a word each; or a word beside the list, nil's nil, the cons's a cell of a new
-- head and the tail's list (`v0`)
wordOf : Maybe SV → Maybe SV → ℕ → Maybe StoreMap
wordOf (just n) (just c) k = if isConst n ∧ pureHT c then just (walk-back k n c nothing) else nothing
{-# CATCHALL #-}
wordOf n c k = nothing

scanOf : Maybe SV → Maybe SV → ℕ → Maybe StoreMap
scanOf (just (sv-pair n (sv-in (sv-inl sv-unit)))) (just (sv-pair e (sv-in (sv-inr (sv-pair h (sv-var zero)))))) k =
  if isConst n ∧ pureHT e ∧ pureHT h then just (walk-back k n e (just h)) else nothing
{-# CATCHALL #-}
scanOf n c k = nothing

-- a right fold into a word (all a lent list's fold may be: nothing of the list is changed for good)
rightFold? : ∀ {Γ E A} (ds : Defs Γ) (F : LF) → Tm Γ E (LF∙ F A) A → Maybe StoreMap
rightFold? {E = E} {A = A} ds F alg = listHead F >>= λ H →
  if isWordT A then wordOf (normal ds alg (envOf E) (sv-inl sv-unit))
                           (normal ds alg (envOf E) (sv-inr (sv-pair (proj₁ (headIn H 2)) (sv-var 1)))) (proj₂ (headIn H 2) ∸ 2)
  else nothing

scan? : ∀ {Γ E A} (ds : Defs Γ) (F : LF) → Tm Γ E (LF∙ F A) A → Maybe StoreMap
scan? {E = E} {A = A} ds F alg =
  if wordList F ∧ scanT A then scanOf (normal ds alg (envOf E) (sv-inl sv-unit))
                                      (normal ds alg (envOf E) (sv-inr (sv-pair (sv-var 2) (sv-pair (sv-var 1) (sv-var 0))))) 1
  else nothing

-- ★ the reader of an owned fold
storeFold? : ∀ {Γ E A} (ds : Defs Γ) (F : LF) → Tm Γ E (LF∙ F A) A → Maybe StoreMap
storeFold? ds F alg = scan? ds F alg <∣> rightFold? ds F alg
