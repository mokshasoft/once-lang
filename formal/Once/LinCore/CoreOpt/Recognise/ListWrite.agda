-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.CoreOpt.Recognise.ListWrite — plan 0.159 C8 (the user, 2026-12-16), unproved: A LIST'S FOLD THAT WRITES
-- A LIST, element by element (the list's `Recognise.Tree.tnode`).
--
-- The list's head is a flat product of words, its fields numbered from 0 (`Recognise.Tree.layIn`), the folded tail the
-- last; so is the result's, whose head may be of other words. Read: nil nil; a cons one or more cells, one after the
-- other, before the folded tail, every word of them an expression of the element's own words; and it may be under a
-- test of the element's words whose other side is the folded tail alone (the element is dropped). A map, a map into
-- other cells, an expand, a filter, and all of them at once.
--
-- What is written of an element reads nothing of the tail, so it is one forward pass (bench/cata/hand/list-map.s,
-- list-mapw.s, list-expand.s, list-filter.s). Owned and borrowed alike.
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.CoreOpt.Recognise.ListWrite (fmt : TargetNum) where

open import Data.Bool using (Bool; true; false; _∧_; if_then_else_)
open import Data.Bool.ListAction using (all)
open import Data.List using (List; []; _∷_)
open import Data.Maybe using (Maybe; just; nothing; _>>=_; _<∣>_)
import Data.Maybe
open import Data.Nat using (ℕ; zero; suc; _∸_)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.CoreOpt.Normalise fmt
  using (normal; envOf; SV; sv-unit; sv-pair; sv-inl; sv-inr; sv-in; sv-op; sv-cond)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (layIn; fieldsOf; own; isVar; isNil)

-- ★ the test under which the element is kept, if any (and whether at its inr); each cell's words, in order
-- an element's work where its words ask a test: each side's cells, the test's inl's first (plan 0.159 C12)
data Work : Set where
  write  : List (List SV) → Work
  branch : SV → Work → Work → Work

data ListWrite : Set where
  lwrite : (keep : Maybe (SV × Bool)) → (cells : List (List SV)) → ListWrite
  lwork  : Work → ListWrite

-- the first case a value asks, with the value at its inl and at its inr: what is computed around it goes to each side
splitV : SV → Maybe (SV × SV × SV)
splitV (sv-cond c a b) = just (c , a , b)
splitV (sv-op s a)     = Data.Maybe.map (λ q → proj₁ q , sv-op s (proj₁ (proj₂ q)) , sv-op s (proj₂ (proj₂ q))) (splitV a)
splitV (sv-in a)       = Data.Maybe.map (λ q → proj₁ q , sv-in (proj₁ (proj₂ q)) , sv-in (proj₂ (proj₂ q))) (splitV a)
splitV (sv-inr a)      = Data.Maybe.map (λ q → proj₁ q , sv-inr (proj₁ (proj₂ q)) , sv-inr (proj₂ (proj₂ q))) (splitV a)
splitV (sv-pair a b)   =
  Data.Maybe.map (λ q → proj₁ q , sv-pair (proj₁ (proj₂ q)) b , sv-pair (proj₂ (proj₂ q)) b) (splitV a)
  <∣> Data.Maybe.map (λ q → proj₁ q , sv-pair a (proj₁ (proj₂ q)) , sv-pair a (proj₂ (proj₂ q))) (splitV b)
{-# CATCHALL #-}
splitV v               = nothing

-- a flat product of words, one at least
headL : LF → Bool
headL (Kb b)   = true
headL (G ⊗f H) = headL G ∧ headL H
{-# CATCHALL #-}
headL G        = false

-- a list's head
headOf : LF → Maybe LF
headOf (Kone ⊕f (G ⊗f Idf)) = if headL G then just G else nothing
{-# CATCHALL #-}
headOf F                    = nothing

headT : LTy → Maybe LF
headT (μt F) = headOf F
{-# CATCHALL #-}
headT A      = nothing

-- `n` the element's words (and the tail's number), `H` the result's head
module Read (n : ℕ) (H : LF) where

  -- the cells before the tail
  cellsOf : SV → Maybe (List (List SV))
  cellsOf (sv-in (sv-inr (sv-pair h t))) = fieldsOf H h >>= λ fs →
    if all (own [] n) fs
    then (if isVar n t then just (fs ∷ []) else (cellsOf t >>= λ cs → just (fs ∷ cs)))
    else nothing
  {-# CATCHALL #-}
  cellsOf v = nothing

  kept : Maybe (SV × Bool) → SV → Maybe ListWrite
  kept t v = cellsOf v >>= λ cs → just (lwrite t cs)

  -- the tests one under the other, `k` at most (each doubles the code after it)
  workOf : ℕ → SV → Maybe Work
  workOf zero    v = Data.Maybe.map write (cellsOf v)
  workOf (suc k) v = Data.Maybe.map write (cellsOf v) <∣> (splitV v >>= sides)
    where
      sides : SV × SV × SV → Maybe Work
      sides (c , a , b) = if own [] n c then (workOf k a >>= λ x → Data.Maybe.map (branch c x) (workOf k b)) else nothing

  plainOr : SV → Maybe ListWrite
  plainOr v = kept nothing v <∣> Data.Maybe.map lwork (workOf 3 v)

  consOf : SV → Maybe ListWrite
  consOf v@(sv-cond t x y) =
    if own [] n t
    then (if isVar n y then kept (just (t , false)) x else if isVar n x then kept (just (t , true)) y else plainOr v)
    else nothing
  {-# CATCHALL #-}
  consOf v = plainOr v

-- ★ the reader (the algebra's input type open, as `Recognise.Tree.treeFold?`'s)
listWrite? : ∀ {Γ E X A} → Defs Γ → LF → Tm Γ E X A → Maybe ListWrite
listWrite? {E = E} {A = A} ds F alg = headOf F >>= λ G → headT A >>= λ H → read (layIn (G ⊗f Idf) 0) H
  where
    read : SV × ℕ → LF → Maybe ListWrite
    read (x , n) H =
      normal ds alg (envOf E) (sv-inl sv-unit) >>= λ z → normal ds alg (envOf E) (sv-inr x) >>= λ c →
      if isNil z then Read.consOf (n ∸ 1) H c else nothing
