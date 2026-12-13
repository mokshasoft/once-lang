-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.CoreOpt.Recognise.Monoid — plan 0.159 T3b S5, S6a (D764 (3), D768;
-- docs/design/t3b/design.md §4): ★ THE MONOID RECOGNISER, both forms.
--
-- A fold over a list is a forward loop when its algebra's normal forms (`CoreOpt.Normalise`) are a
-- monoid's, in one of two forms (`MonoidFold`):
--   * the OP FORM (`mfold`, S5): into an `Int`, a literal `c` on nil and, on cons, a table op
--     (`Recognise.Table`: today `+`) of the folded tail and of the head or a literal (`Gen`), in
--     either operand order. Its law (T2): `foldr (∙) c (map g xs) = foldl (∙) ε (map g xs) ∙ c`, the
--     op a commutative monoid with unit `ε`. The list's base is any word's: a literal's op never
--     reads the head (count), and only an `Int`'s head is an `Int` (`headOK`);
--   * the CASE FORM (`mcase`, S6a): a list of `Unit + Unit` into `Unit + Unit`, nil a constant tag
--     `c`, the cons a case on the head, one arm the folded tail and the other the head's own tag `z`
--     (the zero: `and` false, `or` true), checked arm by arm (D764 (3)).
-- The owned fold's block is `VCode.Compile.Lower.monoidFoldFun`. A borrowed fold's algebra is read by
-- the same `monoidFold?` through `Recognise.Verdict.lentRead` (S6b, decided on the list `F`); its
-- block is `lentFoldFun`, the read-only loop.
--
-- `monoidFold?` reads it; `CoreOpt.Recognise.MonoidInversion` is what a reading says. `monoidWhy` is
-- why a fold is not read, the first of §4.3's checks that fails: printed by `--report`, read by no
-- proof.
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.CoreOpt.Recognise.Monoid (fmt : TargetNum) where

open import Data.Bool using (Bool; true; false; _∧_; _∨_; not)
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

-- ★ what a fold is read as. The op form (`mfold`): nil's literal, what the cons layer takes of its
-- head, the op, and whether that is the op's first operand (the folded tail its second). The case
-- form (`mcase`, T3b S6a): nil's tag `c` and the zero's tag `z` (`z = false` is `and`, `true` `or`)
data MonoidFold : Set where
  mfold : (nilC : ℤ) (gen : Gen) (op : Sig) (hFirst : Bool) → MonoidFold
  mcase : (nilT zeroT : Bool) → MonoidFold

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

-- the op form's reader
opFold? : ∀ {Γ E A} (ds : Defs Γ) (F : LF) → Tm Γ E (LF∙ F A) A → Maybe MonoidFold
opFold? {A = A} ds F alg = readAt (headBase F) (isInt A) (nilNF ds F alg) (consNF ds F alg)

------------------------------------------------------------------------
-- 2b. ★ THE CASE FORM (S6a; design §4.2): a list of `Unit + Unit` folded into `Unit + Unit` by a
-- case on the head. Each of the head's two tags is put in turn (D764 (3)): one arm's normal form is
-- the folded tail, the other's its own head's tag. That tag is the monoid's zero `z`, the other the
-- unit: `z = false` (`inl`) is `and`, `z = true` (`inr`) is `or`. The nil layer is a tag.
------------------------------------------------------------------------

-- a list of `Unit + Unit`'s layer, and the type (one level a test: `MonoidInversion` inverts each)
isKone isIdf isBoolF isBoolLayer isBoolList : LF → Bool
isKone Kone = true
{-# CATCHALL #-}
isKone _ = false

isIdf Idf = true
{-# CATCHALL #-}
isIdf _ = false

isBoolF (F ⊕f G) = isKone F ∧ isKone G
{-# CATCHALL #-}
isBoolF _ = false

isBoolLayer (F ⊗f G) = isBoolF F ∧ isIdf G
{-# CATCHALL #-}
isBoolLayer _ = false

isBoolList (F ⊕f G) = isKone F ∧ isBoolLayer G
{-# CATCHALL #-}
isBoolList _ = false

isOne isBool : LTy → Bool
isOne One = true
{-# CATCHALL #-}
isOne _ = false

isBool (A ⊕t B) = isOne A ∧ isOne B
{-# CATCHALL #-}
isBool _ = false

-- a tag, symbolically (`false` is `inl`, `true` is `inr`, as Once's `Bool`)
tagSV : Bool → SV
tagSV false = sv-inl sv-unit
tagSV true  = sv-inr sv-unit

-- the tag `t`'s normal form
isTag : Bool → SV → Bool
isTag t (sv-inl sv-unit) = not t
isTag t (sv-inr sv-unit) = t
{-# CATCHALL #-}
isTag _ _ = false

-- a normal form that is a tag
tagOf : SV → Maybe Bool
tagOf v = whenB (isTag false v) (just false) <∣> whenB (isTag true v) (just true)

-- the two arms' normal forms (the head `inl`'s, the head `inr`'s): the zero's arm its own tag, the
-- other the tail
zeroOf : SV → SV → Maybe Bool
zeroOf r₀ r₁ = whenB (isTag false r₀ ∧ isTail r₁) (just false) <∣> whenB (isTail r₀ ∧ isTag true r₁) (just true)

-- the cons layer's normal form at the head's tag `t`
consAt : ∀ {Γ E A} (ds : Defs Γ) (F : LF) → Tm Γ E (LF∙ F A) A → Bool → Maybe SV
consAt {E = E} ds F alg t = normal ds alg (envOf E) (sv-inr (sv-pair (tagSV t) (sv-var 1)))

-- the nil's tag, and the zero
caseOf : Maybe SV → Maybe SV → Maybe SV → Maybe (Bool × Bool)
caseOf n r₀ r₁ = m2 _,_ (n >>= tagOf) (r₀ >>= λ a → r₁ >>= λ b → zeroOf a b)

-- ★ the case form's reader: the nil's tag and the zero
caseFold? : ∀ {Γ E A} (ds : Defs Γ) (F : LF) → Tm Γ E (LF∙ F A) A → Maybe (Bool × Bool)
caseFold? {A = A} ds F alg = whenB (isBoolList F ∧ isBool A) (caseOf (nilNF ds F alg) (consAt ds F alg false) (consAt ds F alg true))

-- the case form's reading, as a fold's
caseM : Maybe (Bool × Bool) → Maybe MonoidFold
caseM nothing        = nothing
caseM (just (c , z)) = just (mcase c z)

------------------------------------------------------------------------
-- 2c. ★ THE COUNTER (D798): a counter's layer `1 + X` folded into an `Int` by the op form with a literal
-- operand. A counter is the list of `Unit`: no head, so the operand is a literal (`litOnly`). Its cons
-- layer is the folded tail alone, named `v1` as the list's, so `consOf` and the table are the list's.
------------------------------------------------------------------------

-- the counter's layer
isNat : LF → Bool
isNat (Kone ⊕f Idf) = true
{-# CATCHALL #-}
isNat _ = false

-- the counter's cons layer: the folded tail (`v1`)
natNF : ∀ {Γ E A} (ds : Defs Γ) (F : LF) → Tm Γ E (LF∙ F A) A → Maybe SV
natNF {E = E} ds F alg = normal ds alg (envOf E) (sv-inr (sv-var 1))

-- the table's op of a literal and the tail (a counter has no head to read)
litOnly : Sig × Gen × Bool → Maybe (Sig × Gen × Bool)
litOnly (s , g-head  , h) = nothing
litOnly (s , g-lit k , h) = whenB (isAdd s) (just (s , g-lit k , h))

-- ★ the counter's reader
natFold? : ∀ {Γ E A} (ds : Defs Γ) (F : LF) → Tm Γ E (LF∙ F A) A → Maybe MonoidFold
natFold? {A = A} ds F alg = whenB (isNat F ∧ isInt A) (m2 mk (constOf (nilNF ds F alg)) (consOf (natNF ds F alg) >>= litOnly))

-- ★ the recogniser: the op form (a list of words), else the case form (a list of `Unit + Unit`). (D798: a
-- counter's fold is read by `natFold?`, lent through `Recognise.Verdict.lentRead`; owned next.)
monoidFold? : ∀ {Γ E A} (ds : Defs Γ) (F : LF) → Tm Γ E (LF∙ F A) A → Maybe MonoidFold
monoidFold? ds F alg = opFold? ds F alg <∣> caseM (caseFold? ds F alg)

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
  case-not-arm     : Reason         -- (case form) an arm is neither the tail nor its own head's tag
  lent-no-arm      : Reason         -- a lent fold `Recognise.Verdict.lentRead` does not read (S6b): no lent arm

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

  -- the case form (§4.3 per form): (5) the tail read at most once in each arm and in one arm at least,
  -- (6) the shape
  armsWhy : ℕ → ℕ → Reason
  armsWhy (suc (suc _)) t₁            = tail-twice
  armsWhy zero          (suc (suc _)) = tail-twice
  armsWhy (suc zero)    (suc (suc _)) = tail-twice
  armsWhy zero          zero          = tail-unused
  armsWhy zero          (suc zero)    = case-not-arm
  armsWhy (suc zero)    zero          = case-not-arm
  armsWhy (suc zero)    (suc zero)    = case-not-arm

  -- (4): the nil a tag
  caseNilWhy : Bool → ℕ → ℕ → Reason
  caseNilWhy true  t₀ t₁ = armsWhy t₀ t₁
  caseNilWhy false t₀ t₁ = nil-not-constant

  -- an arm's normal form, its tail reads counted
  withTail : Maybe SV → Maybe (SV × ℕ)
  withTail c = c >>= λ v → Data.Maybe.map (λ r → v , proj₂ (proj₂ r)) (reads cap v cap)

  isTagAny : SV → Bool
  isTagAny v = isTag false v ∨ isTag true v

  -- (3): the nil and both arms read
  caseReadWhy : Maybe SV → Maybe (SV × ℕ) → Maybe (SV × ℕ) → Reason
  caseReadWhy (just n) (just (_ , t₀)) (just (_ , t₁)) = caseNilWhy (isTagAny n) t₀ t₁
  caseReadWhy (just n) (just _)        nothing         = alg-unreadable
  caseReadWhy (just n) nothing         _               = alg-unreadable
  caseReadWhy nothing  _               _               = alg-unreadable

  -- (2): the result the head's type
  boolWhy : Bool → Maybe SV → Maybe SV → Maybe SV → Reason
  boolWhy true  n r₀ r₁ = caseReadWhy n (withTail r₀) (withTail r₁)
  boolWhy false n r₀ r₁ = result-not-head

-- ★ why `caseFold?` does not read a list of `Unit + Unit`'s fold
caseWhy : ∀ {Γ E A} (ds : Defs Γ) (F : LF) → Tm Γ E (LF∙ F A) A → Reason
caseWhy {A = A} ds F alg = boolWhy (isBool A) (nilNF ds F alg) (consAt ds F alg false) (consAt ds F alg true)

-- a list of `Unit + Unit`'s: the case form's reason; any other's, the op form's
whyAt : ∀ {Γ E A} → Bool → (ds : Defs Γ) (F : LF) → Tm Γ E (LF∙ F A) A → Reason
whyAt true          ds F alg = caseWhy ds F alg
whyAt {A = A} false ds F alg = listWhy (headBase F) A (nilNF ds F alg) (consNF ds F alg)

-- ★ why `monoidFold?` does not read a fold (when it does, this is never looked at)
monoidWhy : ∀ {Γ E A} (ds : Defs Γ) (F : LF) → Tm Γ E (LF∙ F A) A → Reason
monoidWhy ds F alg = whyAt (isBoolList F) ds F alg
