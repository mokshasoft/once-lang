-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.CoreOpt.Recognise.Accumulate — plan 0.159 C7 (the user, 2026-12-16), unproved: A TREE'S FOLD INTO A
-- FUNCTION THAT IS A WALK WITH AN ACCUMULATOR.
--
-- The fold's carrier is `A -> A`, its layer `Unit +` a product of words and two recursive fields (`Recognise.Tree`'s
-- numbering). The algebra's normal form is read applied to a symbol, the accumulator `v n` (`n` the number of fields).
-- Read: nil the identity; a node
--
--     \acc -> second (between (first (before acc)))
--
-- `first`, `second` its two children's functions, each called once; `before`, `between` expressions of the node's own
-- words and of what they are given, which may build one node (a list's cell). The second child's call is the last thing
-- done, so it is a jump: the walk goes down the first children, each node waiting on the stack for its `between`, then
-- on to its second (bench/cata/hand/tree-flatten.s at CHAIN).
--
-- A LIST's node has one child, its call the last thing done: `\acc -> tail (between acc)`, a loop with nothing waiting
-- (plan 0.159 C10, bench/cata/hand/list-foldl.s, list-rev.s).
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.CoreOpt.Recognise.Accumulate (fmt : TargetNum) where

open import Data.Bool using (Bool; true; false; _∧_; _∨_; not; if_then_else_)
open import Data.List using (List; []; _∷_; _++_; length)
open import Data.Maybe using (Maybe; just; nothing; _>>=_; _<∣>_)
open import Data.Nat using (ℕ; _≡ᵇ_; _<ᵇ_)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.CoreOpt.Normalise fmt
  using (normal; envOf; pureSig; SV; sv-unit; sv-pair; sv-inl; sv-inr; sv-var; sv-lit; sv-op; sv-in; sv-app; sv-lamω; sv-lamωᶜ)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (layIn; kidsOf; layerOf; flatL; fieldsOf; has; isVar)

-- ★ a step of the accumulator: an expression over the node's fields and the accumulator, or a node built of such
data Step : Set where
  word  : SV → Step
  build : (fields : List SV) → Step

-- ★ what is read: the child walked first and the accumulator before it (`nothing`: as it is), where there are two
-- (`first`); the accumulator before the last child, and that child
record Accum : Set where
  constructor accum
  field
    first   : Maybe (ℕ × Maybe Step)
    second  : ℕ
    between : Step

------------------------------------------------------------------------
-- The calls of the children
------------------------------------------------------------------------

-- what is read of an expression: no call in it, or one (the child, what it is given), a hole `v h` in its place
data Calls : Set where
  none : SV → Calls
  one  : (child : ℕ) → (arg : SV) → SV → Calls

pairC : (SV → SV → SV) → Calls → Calls → Maybe Calls
pairC f (none a)    (none b)    = just (none (f a b))
pairC f (one k x a) (none b)    = just (one k x (f a b))
pairC f (none a)    (one k x b) = just (one k x (f a b))
pairC f (one k x a) (one _ _ _) = nothing

mapC : (SV → SV) → Calls → Maybe Calls
mapC f (none a)    = just (none (f a))
mapC f (one k x a) = just (one k x (f a))

calls : ℕ → SV → Maybe Calls
calls h (sv-app k a)  = just (one k a (sv-var h))
calls h (sv-pair a b) = calls h a >>= λ a′ → calls h b >>= λ b′ → pairC sv-pair a′ b′
calls h (sv-op s a)   = if pureSig s then (calls h a >>= mapC (sv-op s)) else nothing
calls h (sv-in a)     = calls h a >>= mapC sv-in
calls h (sv-inl a)    = calls h a >>= mapC sv-inl
calls h (sv-inr a)    = calls h a >>= mapC sv-inr
calls h (sv-var i)    = just (none (sv-var i))
calls h (sv-lit v)    = just (none (sv-lit v))
calls h sv-unit       = just (none sv-unit)
{-# CATCHALL #-}
calls h v             = nothing

------------------------------------------------------------------------
-- A step
------------------------------------------------------------------------

-- an expression of words alone: no child's field in it
wordy : List ℕ → SV → Bool
wordy ks (sv-var i)    = not (has ks i)
wordy ks (sv-lit v)    = true
wordy ks (sv-op s a)   = pureSig s ∧ wordy ks a
wordy ks (sv-pair a b) = wordy ks a ∧ wordy ks b
{-# CATCHALL #-}
wordy ks v             = false

allWordy : List ℕ → List SV → Bool
allWordy ks []       = true
allWordy ks (v ∷ vs) = wordy ks v ∧ allWordy ks vs

-- the accumulator's node layer, where it is null-ended and flat
nodeL : LTy → Maybe LF
nodeL (μt (Kone ⊕f G)) = if flatL G then just G else nothing
{-# CATCHALL #-}
nodeL A                = nothing

-- (an accumulator is one word: a number, or a null-ended structure)
stepOf : List ℕ → LTy → SV → Maybe Step
stepOf ks A (sv-in (sv-inr y)) =
  nodeL A >>= λ G → fieldsOf G y >>= λ fs → if allWordy ks fs then just (build fs) else nothing
{-# CATCHALL #-}
stepOf ks A v                  = if wordy ks v then just (word v) else nothing

oneWord : LTy → Bool
oneWord (Bt b)            = true
oneWord (μt (Kone ⊕f G))  = flatL G
{-# CATCHALL #-}
oneWord A                 = false

------------------------------------------------------------------------
-- ★ The reader
------------------------------------------------------------------------

-- the node's calls: the last one's argument is `between`, around the other's where there are two
readNode : List ℕ → LTy → ℕ → SV → Maybe Accum
readNode ks A n (sv-app k a) = calls n a >>= at
  where
    two : ℕ → Bool
    two j = (length ks ≡ᵇ 2) ∧ has ks k ∧ has ks j ∧ not (k ≡ᵇ j)
    pre : SV → Maybe (Maybe Step)
    pre x = if isVar n x then just nothing else (stepOf ks A x >>= λ s → just (just s))
    at : Calls → Maybe Accum
    at (one j x b) = if two j then (pre x >>= λ p → stepOf ks A b >>= λ s → just (accum (just (j , p)) k s)) else nothing
    at (none b)    = if (length ks ≡ᵇ 1) ∧ has ks k then (stepOf ks A b >>= λ s → just (accum nothing k s)) else nothing
{-# CATCHALL #-}
readNode ks A n v = nothing

-- a closure's owned call (`levω`'s), on its argument: its body on its environment and the argument
callSV : SV → SV → Maybe SV
callSV (sv-lamω ds b c)  a = normal ds (ownω b) sv-unit (sv-pair c a)
callSV (sv-lamωᶜ ds b c) a = normal ds b sv-unit (sv-pair c a)
{-# CATCHALL #-}
callSV v a                 = nothing

-- …its lent call (`bev`'s): its body with its environment lent (D480: a kept owned body on a copy)
callL : SV → SV → Maybe SV
callL (sv-lamω ds b c)  a = normal ds b c a
callL (sv-lamωᶜ ds b c) a = normal ds (cin b) c a
{-# CATCHALL #-}
callL v a                 = nothing

-- an algebra into a function, applied to the symbol `v n`: the algebra's closure, then its call (plan 0.159 arm 3 B: in
-- two reads, as the image runs them — the fold builds every layer's closure, the walk calls them after). The closure's
-- lent call is read too, though only its owned one is the value: a node's closure calls its tail's either way
-- (`ownω` may leave the call lent), so the proof (`Arm.Walk.CoreRun`) runs both
applied : ∀ {Γ E X g A B} → Defs Γ → Tm Γ E X (Fn many g A B) → SV → ℕ → Maybe SV
applied {E = E} ds alg x n = normal ds alg (envOf E) x >>= λ f → callL f (sv-var n) >>= λ _ → callSV f (sv-var n)

-- a null-ended layer of one recursive field beside words, a list's
listOf : LF → Maybe LF
listOf (Kone ⊕f G) = if flatL G ∧ (length (kidsOf G 0) ≡ᵇ 1) then just G else nothing
{-# CATCHALL #-}
listOf F           = nothing

-- (a list, owned or lent: `CoreOpt.AccLoop` leaves a list's fold and its call side by side, as a tree's; plan 0.159
-- arm 3, foldl)
accum? : ∀ {Γ E X C} → Defs Γ → LF → Tm Γ E X C → Maybe Accum
accum? {C = Fn many g A B} ds F alg = (layerOf F <∣> listOf F) >>= λ G → read G (layIn G 0)
  where
    read : LF → SV × ℕ → Maybe Accum
    read G (x , n) =
      if oneWord A
      then (applied ds alg (sv-inl sv-unit) n >>= λ z → applied ds alg (sv-inr x) n >>= λ c →
            if isVar n z then readNode (kidsOf G 0) A n c else nothing)
      else nothing
{-# CATCHALL #-}
accum? ds F alg = nothing
