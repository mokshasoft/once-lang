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

open import Data.Bool using (Bool; true; false; _∧_)
open import Data.Maybe using (Maybe; just; nothing; _<∣>_; _>>=_)
open import Data.Nat using (ℕ; zero; suc; _+_; _∸_; _≡ᵇ_)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.List using (List; []; _∷_)
open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.CoreOpt.Normalise fmt using (normal; envOf; SV; sv-unit; sv-pair; sv-inl; sv-inr; sv-var; sv-lit; sv-op; sv-in; sv-cond; pureSig)

-- ★ what such a fold is read as, in normal forms of the head `v0`
data StoreMap : Set where
  -- (prototype, the general consumer) a RIGHT FOLD into a word: nil's constant, the cons's expression of the head
  -- (`v0`) and the folded tail (`v1`, a word: read any number of times): reversed in place, then folded forward,
  -- freed whole
  srfold : SV → SV → StoreMap
  -- (prototype) a SCAN: a right fold into a word and the list, the list's cells kept: nil's constant, the cons's
  -- word and its cell's new head, both of the head (`v0`) and the folded tail's word (`v1`); reversed in place,
  -- then walked back writing each head and pointing each link forward again
  srscan : SV → SV → SV → StoreMap
  -- (prototype) a RIGHT FOLD into a word over a list whose head is k ≥ 1 words (a flat product): as `srfold`,
  -- the head's words `v2 … v(k+1)`, the folded tail `v1`
  srfoldW : ℕ → SV → SV → StoreMap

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

rfIf : Bool → SV → SV → Maybe StoreMap
rfIf true  n c = just (srfold n c)
rfIf false n c = nothing

readRF : Maybe SV → Maybe SV → Maybe StoreMap
readRF (just n) (just c) = rfIf (isConst n ∧ pureHT c) n c
{-# CATCHALL #-}
readRF n c = nothing

rfOf : Bool → Maybe SV → Maybe SV → Maybe StoreMap
rfOf true  n c = readRF n c
rfOf false n c = nothing

-- (a scan's carrier: a word beside a list of words)
scanT : LTy → Bool
scanT (Bt b ⊗t μt G) = wordList G
{-# CATCHALL #-}
scanT _ = false

scIf : Bool → SV → SV → SV → Maybe StoreMap
scIf true  n e h = just (srscan n e h)
scIf false n e h = nothing

-- nil's normal form `(n , nil)`; the cons's `(e , In (inr (h , v2)))`, the tail's list (`v2`) its cell's link
readScan : Maybe SV → Maybe SV → Maybe StoreMap
readScan (just (sv-pair n (sv-in (sv-inl sv-unit)))) (just (sv-pair e (sv-in (sv-inr (sv-pair h (sv-var (suc (suc zero)))))))) =
  scIf (isConst n ∧ pureHT e ∧ pureHT h) n e h
{-# CATCHALL #-}
readScan n c = nothing

scanOf : Bool → Maybe SV → Maybe SV → Maybe StoreMap
scanOf true  n c = readScan n c
scanOf false n c = nothing

-- a list whose head is a flat product of words: the head's functor
flatH : LF → Bool
flatH (Kb b)   = true
flatH (G ⊗f H) = flatH G ∧ flatH H
{-# CATCHALL #-}
flatH G        = false

listHead : LF → Maybe LF
listHead (Kone ⊕f (G ⊗f Idf)) = just G
{-# CATCHALL #-}
listHead F                    = nothing

-- the head's input, its words numbered from `n`; the next number
headIn : LF → ℕ → SV × ℕ
headIn (Kb b)   n = sv-var n , suc n
headIn (G ⊗f H) n = let (a , m) = headIn G n ; (c , m′) = headIn H m in sv-pair a c , m′
{-# CATCHALL #-}
headIn G        n = sv-unit , n

rfWC : Bool → ℕ → SV → SV → Maybe StoreMap
rfWC true  k n c = just (srfoldW k n c)
rfWC false k n c = nothing

rfWIf : Bool → ℕ → Maybe SV → Maybe SV → Maybe StoreMap
rfWIf true  k (just n) (just c) = rfWC (isConst n ∧ pureHT c) k n c
{-# CATCHALL #-}
rfWIf b k n c = nothing

-- (a fold over a list of flat word heads into a word: the head's words from `v2`)
rfW : ∀ {Γ E A} (ds : Defs Γ) (F : LF) → Tm Γ E (LF∙ F A) A → Maybe LF → Maybe StoreMap
rfW {E = E} {A = A} ds F alg (just H) =
  rfWIf (flatH H ∧ isWordT A) (proj₂ (headIn H 2) ∸ 2) (normal ds alg (envOf E) (sv-inl sv-unit))
        (normal ds alg (envOf E) (sv-inr (sv-pair (proj₁ (headIn H 2)) (sv-var 1))))
rfW ds F alg nothing = nothing

-- a right fold into a word, alone (what a lent list's fold may be: nothing of the list is changed for good)
rightFold? : ∀ {Γ E A} (ds : Defs Γ) (F : LF) → Tm Γ E (LF∙ F A) A → Maybe StoreMap
rightFold? {E = E} {A = A} ds F alg =
  rfOf (wordList F ∧ isWordT A) (normal ds alg (envOf E) (sv-inl sv-unit)) (normal ds alg (envOf E) (sv-inr (sv-pair (sv-var 0) (sv-var 1))))

-- ★ the reader
storeFold? : ∀ {Γ E A} (ds : Defs Γ) (F : LF) → Tm Γ E (LF∙ F A) A → Maybe StoreMap
storeFold? {E = E} {A = A} ds F alg =
  scanOf (wordList F ∧ scanT A) (normal ds alg (envOf E) (sv-inl sv-unit))
             (normal ds alg (envOf E) (sv-inr (sv-pair (sv-var 0) (sv-pair (sv-var 1) (sv-var 2)))))
  <∣> rfW ds F alg (listHead F)

