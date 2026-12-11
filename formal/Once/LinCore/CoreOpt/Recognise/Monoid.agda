-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.CoreOpt.Recognise.Monoid — plan 0.159 T3b S5 (D764 (3), D768;
-- docs/design/t3b/design.md §4): ★ THE MONOID RECOGNISER, the op form.
--
-- An owned fold over a list of words, into an `Int`, is a forward loop when its algebra's normal
-- forms (`CoreOpt.Normalise`) are a literal `c` on nil and, on cons, a table op (`Recognise.Table`:
-- today `+`) of the folded tail and of the head or a literal (`Gen`), in either operand order. Its
-- law (T2): `foldr (∙) c (map g xs) = foldl (∙) ε (map g xs) ∙ c`, the op a commutative monoid with
-- unit `ε`, so the block is `VCode.Compile.Lower.monoidFoldFun`. The list's base is any word's: a
-- literal's op never reads the head (count), and only an `Int`'s head is an `Int` (`headOK`).
--
-- `monoidFold?` reads it; `CoreOpt.Recognise.MonoidInversion` is what a reading says. `monoidWhy` is
-- why a fold is not read, the first of §4.3's checks that fails: printed by `--report`, read by no
-- proof.
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.CoreOpt.Recognise.Monoid (fmt : TargetNum) where

open import Data.Bool using (Bool; true; false; _∧_; _∨_)
open import Data.Maybe using (Maybe; just; nothing; _<∣>_; _>>=_)
import Data.Maybe
open import Data.Product using (_×_; _,_; proj₂)
open import Data.Integer using (ℤ)
open import Data.Nat using (ℕ; zero; suc)
open import Once.LinCore.Core.FlatTypes using (Base; int; float)
open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.CoreOpt.Rewrite fmt using (isAdd; m2)
open import Once.LinCore.CoreOpt.Normalise fmt using (normal; envOf; cap; SV; sv-unit; sv-pair; sv-inl; sv-inr; sv-var; sv-lit; sv-op)
open import Once.LinCore.CoreOpt.Recognise.Entry using (Gen; g-head; g-lit)
open import Once.LinCore.CoreOpt.Recognise.Reads fmt using (reads)

------------------------------------------------------------------------
-- 1. What is read
------------------------------------------------------------------------

-- ★ what an op-form fold is built from: nil's literal, what the cons layer takes of its head, the
-- op, and whether that is the op's first operand (the folded tail its second)
record MonoidFold : Set where
  constructor mfold
  field
    nilC   : ℤ
    gen    : Gen
    op     : Sig
    hFirst : Bool

------------------------------------------------------------------------
-- 2. The recogniser (public: `MonoidInversion` inverts it piece by piece)
------------------------------------------------------------------------

-- a list of words' base
headBase : LF → Maybe Base
headBase (Kone ⊕f (Kb b ⊗f Idf)) = just b
{-# CATCHALL #-}
headBase _ = nothing

isInt : LTy → Bool
isInt (Bt int) = true
{-# CATCHALL #-}
isInt _ = false

-- an `Int` op takes the head only of a list of `Int`s; a literal whatever the list
headOK : Base → Gen → Bool
headOK int   g-head    = true
headOK float g-head    = false
headOK int   (g-lit _) = true
headOK float (g-lit _) = true

-- the nil layer's result: a literal
constOf : Maybe SV → Maybe ℤ
constOf (just (sv-lit {int} z)) = just z
{-# CATCHALL #-}
constOf _ = nothing

-- the op's operand beside the tail: the head (`v0`), or a literal
genOf : SV → Maybe Gen
genOf (sv-var 0)       = just g-head
genOf (sv-lit {int} k) = just (g-lit k)
{-# CATCHALL #-}
genOf _ = nothing

-- the folded tail (`v1`)
isTail : SV → Bool
isTail (sv-var 1) = true
{-# CATCHALL #-}
isTail _ = false

whenB : ∀ {X : Set} → Bool → Maybe X → Maybe X
whenB true  m = m
whenB false m = nothing

-- the op of a `Gen` and the tail, its two operands read (`h`: the `Gen` is the first)
sideOf : Sig → Bool → Maybe Gen → Bool → Maybe (Sig × Gen × Bool)
sideOf s h (just g) true  = just (s , g , h)
sideOf s h (just g) false = nothing
sideOf s h nothing  _     = nothing

-- the cons layer's result: an op of a `Gen` and the tail, in either order
consOf : Maybe SV → Maybe (Sig × Gen × Bool)
consOf (just (sv-op s (sv-pair a b))) = sideOf s true (genOf a) (isTail b) <∣> sideOf s false (genOf b) (isTail a)
{-# CATCHALL #-}
consOf _ = nothing

-- the op is the table's, its `Gen` one the list has
inTable : Base → Sig × Gen × Bool → Maybe (Sig × Gen × Bool)
inTable b (s , g , h) = whenB (isAdd s ∧ headOK b g) (just (s , g , h))

mk : ℤ → Sig × Gen × Bool → MonoidFold
mk c (s , g , h) = mfold c g s h

-- the normal forms of a layer: nil; cons of the head `v0` and the folded tail `v1`
nilNF consNF : ∀ {Γ E A} (ds : Defs Γ) (F : LF) → Tm Γ E (LF∙ F A) A → Maybe SV
nilNF  {E = E} ds F alg = normal ds alg (envOf E) (sv-inl sv-unit)
consNF {E = E} ds F alg = normal ds alg (envOf E) (sv-inr (sv-pair (sv-var 0) (sv-var 1)))

readAt : Maybe Base → Bool → Maybe SV → Maybe SV → Maybe MonoidFold
readAt nothing  i n c = nothing
readAt (just b) i n c = whenB i (m2 mk (constOf n) (consOf c >>= inTable b))

-- ★ the recogniser
monoidFold? : ∀ {Γ E A} (ds : Defs Γ) (F : LF) → Tm Γ E (LF∙ F A) A → Maybe MonoidFold
monoidFold? {A = A} ds F alg = readAt (headBase F) (isInt A) (nilNF ds F alg) (consNF ds F alg)

------------------------------------------------------------------------
-- 3. Why a fold is not read (design §4.3)
------------------------------------------------------------------------

-- why a fold's block is the general code: one fixed string each (`Recognise.Verdict.showReason`)
data Reason : Set where
  not-word-list    : Reason         -- the layer is not a list of words'
  result-not-head  : Reason         -- the result is not the head's type, and the head is read
  alg-unreadable   : Reason         -- the normaliser does not follow the algebra, or not within its cap
  nil-not-constant : Reason         -- the nil layer's result is not a literal
  tail-unused      : Reason         -- the cons layer's result does not read the folded tail
  tail-twice       : Reason         -- … reads it more than once
  not-op           : Reason         -- … is not an op of the head (or a literal) and the tail
  op-not-monoid    : Sig → Reason   -- … is an op of them, not one of the table
  lent-no-arm      : Reason         -- a lent fold: no lent arm yet (S6b)

private
  -- the result's type is the head's
  sameTy : Base → LTy → Bool
  sameTy int   (Bt int)   = true
  sameTy float (Bt float) = true
  {-# CATCHALL #-}
  sameTy _ _ = false

  -- (7), (6): an op of the two, not the table's; or no such op
  shapeWhy : Maybe (Sig × Gen × Bool) → Reason
  shapeWhy (just (s , _)) = op-not-monoid s
  shapeWhy nothing        = not-op

  -- (5): the tail's reads
  tailWhy : ℕ → SV → Reason
  tailWhy zero          c = tail-unused
  tailWhy (suc zero)    c = shapeWhy (consOf (just c))
  tailWhy (suc (suc _)) c = tail-twice

  -- a literal, of any base
  isLit : SV → Bool
  isLit (sv-lit _) = true
  {-# CATCHALL #-}
  isLit _ = false

  -- (4)
  nilWhy : Bool → ℕ → SV → Reason
  nilWhy true  tr c = tailWhy tr c
  nilWhy false tr c = nil-not-constant

  -- (2): the result the head's type, or no read of the head
  headWhy : Bool → SV → SV → ℕ × ℕ → Reason
  headWhy true  n c (_ , tr)      = nilWhy (isLit n) tr c
  headWhy false n c (zero , tr)   = nilWhy (isLit n) tr c
  headWhy false n c (suc _ , _)   = result-not-head

  -- (3): both layers read, and the reads counted
  readWhy : Bool → Maybe SV → Maybe (SV × ℕ × ℕ) → Reason
  readWhy same (just n) (just (c , r)) = headWhy same n c r
  readWhy same (just n) nothing        = alg-unreadable
  readWhy same nothing  _              = alg-unreadable

  -- (1)
  listWhy : Maybe Base → LTy → Maybe SV → Maybe SV → Reason
  listWhy nothing  A n c = not-word-list
  listWhy (just b) A n c = readWhy (sameTy b A) n (c >>= λ v → Data.Maybe.map (λ r → v , proj₂ r) (reads cap v cap))

-- ★ why `monoidFold?` does not read a fold (when it does, this is never looked at)
monoidWhy : ∀ {Γ E A} (ds : Defs Γ) (F : LF) → Tm Γ E (LF∙ F A) A → Reason
monoidWhy {A = A} ds F alg = listWhy (headBase F) A (nilNF ds F alg) (consNF ds F alg)
