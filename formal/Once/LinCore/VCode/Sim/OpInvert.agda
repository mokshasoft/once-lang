-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.OpInvert (was `VOpInv`, T4b) — plan 0.159 R2b (D737): an op's run, inverted.
--
-- A run of `lop s` gives its value at the same counter, and its trace (the
-- contract's calls, any temporaries woven in) allocates nothing. The one
-- split of `Run` at an op, here in a small module (a `Run` split costs
-- seconds where its context is large, D732).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ)
open import Data.List.Relation.Unary.All using ([]; _∷_)
open import Data.Product.Base using (_×_; _,_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.VCode.Sim.OpInvert
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (Defs; lop)
open import Once.LinCore.Core.Values fmt bw using (MV; tmp)
open import Once.LinCore.Events.Semantics fmt ans bw using (Run; gives; r-op; r-tmp; OpPath; p-ret; p-call; p-halt; p-cut)
open import Once.LinCore.Events.FreeMonoid using (Weave; w-[]; w-run; w-tmp)
open import Once.LinCore.VCode.Sim.Base.Relation fmt ans bw using (NoAlloc)

-- an op's path: its calls and its halt, no allocation
path-na : ∀ {X : Set} {b} {t} {r : _} → OpPath {X} b t r → NoAlloc t
path-na p-ret      = []
path-na (p-call p) = tt ∷ path-na p
path-na p-halt     = tt ∷ []
path-na p-cut      = []

-- temporaries woven in allocate nothing
weave-noa : ∀ {t ts t′} → Weave tmp t ts t′ → NoAlloc t → NoAlloc t′
weave-noa w-[]      []         = []
weave-noa (w-run w) (na ∷ nas) = na ∷ weave-noa w nas
weave-noa (w-tmp w) nas        = tt ∷ weave-noa w nas

-- ★ an op's run: the counter kept, nothing allocated
op-inv : ∀ {Γ} {ds : Defs Γ} {E} {s} {e : MV E} {x w n n′ t}
       → Run ds (lop s) e x n (gives w n′) t → (n′ ≡ n) × NoAlloc t
op-inv (r-op p)       = refl , path-na p
op-inv (r-tmp R wv _) = let (e , na) = op-inv R in e , weave-noa wv na
