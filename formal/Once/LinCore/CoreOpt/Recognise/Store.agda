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
open import Data.Maybe using (Maybe; just; nothing; _<∣>_; _>>=_)
open import Data.Nat using (ℕ; zero; suc; _+_; _∸_; _≡ᵇ_)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.List using (List; []; _∷_)
open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.CoreOpt.Normalise fmt using (normal; envOf; SV; sv-unit; sv-pair; sv-inl; sv-inr; sv-var; sv-lit; sv-op; sv-in; sv-cond; pureSig)

-- ★ what a map is read as: the new head, a normal form of the head `v0`
data StoreMap : Set where
  smap : SV → StoreMap
  -- (stage 2) a FILTER: the test (a normal form of the head; its inl side first), whether its inr side keeps
  -- the cell (else its inl side), and the kept cell's new head
  sfilter : SV → Bool → SV → StoreMap
  -- (stage 3) an EXPAND: the heads of the k ≥ 2 cells each element becomes, first first
  sexpand : List SV → StoreMap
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

-- a cons node of a new head and the folded tail: its head
keptOf : SV → Maybe SV
keptOf (sv-in (sv-inr (sv-pair h (sv-var (suc zero))))) = just h
{-# CATCHALL #-}
keptOf _ = nothing

isTailV : SV → Bool
isTailV (sv-var (suc zero)) = true
{-# CATCHALL #-}
isTailV _ = false

-- a chain of cons nodes ending in the folded tail: their heads
chainOf : SV → Maybe (List SV)
chainT : SV → Bool → SV → Maybe (List SV)
chainOf (sv-in (sv-inr (sv-pair h t))) = chainT h (isTailV t) t
{-# CATCHALL #-}
chainOf _ = nothing

chainT h true  t = just (h ∷ [])
chainT h false t = chainOf t >>= λ hs → just (h ∷ hs)

allHead : List SV → Bool
allHead []       = true
allHead (h ∷ hs) = headOnly h ∧ allHead hs

expIf : Bool → List SV → Maybe StoreMap
expIf true  hs = just (sexpand hs)
expIf false hs = nothing

mapIf : Bool → SV → Maybe StoreMap
mapIf true  h = just (smap h)
mapIf false h = nothing

filtH : Bool → SV → Bool → SV → Maybe StoreMap
filtH true  c k h = just (sfilter c k h)
filtH false c k h = nothing

-- a filter: the test and the kept cell's head pure expressions of the head
filtIf : Bool → SV → Bool → Maybe SV → Maybe StoreMap
filtIf true  c k (just h) = filtH (headOnly h) c k h
filtIf true  c k nothing  = nothing
filtIf false c k m        = nothing

-- the cons layer's normal form: a node (a map), or a test whose one side keeps the cell, the other the tail
consOf : SV → Maybe StoreMap
consOf (sv-cond c a b) = filtIf (headOnly c ∧ isTailV a) c true (keptOf b) <∣> filtIf (headOnly c ∧ isTailV b) c false (keptOf a)
{-# CATCHALL #-}
consOf v = (keptOf v >>= λ h → mapIf (headOnly h) h) <∣> (chainOf v >>= λ hs → expIf (allHead hs) hs)

readStore : Bool → Maybe SV → Maybe StoreMap
readStore true  (just v) = consOf v
readStore true  nothing  = nothing
readStore false m        = nothing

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
  readStore (wordList F ∧ wordListT A ∧ isNilN (normal ds alg (envOf E) (sv-inl sv-unit)))
            (normal ds alg (envOf E) (sv-inr (sv-pair (sv-var 0) (sv-var 1))))
  <∣> rightFold? ds F alg
  <∣> scanOf (wordList F ∧ scanT A) (normal ds alg (envOf E) (sv-inl sv-unit))
             (normal ds alg (envOf E) (sv-inr (sv-pair (sv-var 0) (sv-pair (sv-var 1) (sv-var 2)))))
  <∣> rfW ds F alg (listHead F)

