-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Check.FromShape (was `VPvAll`, T4b) — plan 0.159, D743 item 4: ★ `pv` (EmitStepSim's
-- `ImageFacts`) FROM THE LOWERING'S PER-FUNCTION SHAPE.
--
-- Of `pv`'s three conjuncts per function, `validF` is up to four
-- structural facts (`VCode.Check.Valid`) of which one, the liveness a fixpoint, holds
-- of every function too (`VCode.Check.LivenessConverges.Fix`, given `eqL` nameable: `fixAll`).
-- What is left is the lowering's `Shape`: its entry closed, its blocks'
-- parameters distinct, its jumps' targets there with their arity, its
-- direct calls' targets in the program with their arities, its sigops'
-- argument/answer counts. `pv-of` assembles `pv` from those.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics)

module Once.LinCore.VCode.Check.FromShape (fmt : TargetNum) {FS : FrameSemantics} where

open import Data.Nat.Base using (ℕ)
open import Data.Bool.Base using (true)
open import Data.Bool.ListAction using (all)
open import Data.List using (List)
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
open import Once.CCC.Machine.SMCore using (AbstractInstr; RegOps)
open import Once.Spec.Name using (CanonicalName)
open import Once.LinCore.Core.FlatTypes using (Lit)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; VBlock; module VBlock)
open import Once.LinCore.VCode.Compile.Alloc fmt using (lookupL; paramsOf; livesF)
open import Once.LinCore.VCode.Compile.Check fmt using (fixB)
open import Once.LinCore.VCode.Check.Soundness fmt using (uniqB; targetsF; callsF; allIF; module Valid)
open import Once.LinCore.VCode.Check.DefinedBeforeUse fmt using (Closed)
open import Once.LinCore.VCode.Check.Valid fmt using (module Col)
import Once.LinCore.VCode.Emit.Vop

-- ★ the lowering's facts, per function (no register bounds: the lowering's program is not emitted)
module Sh (ldConst : ∀ {b} → Lit b → AbstractInstr) (VP : List (VFun ℕ)) where
  open Once.LinCore.VCode.Emit.Vop.VopShape fmt {FS} ldConst using (vopI)

  Shape : VFun ℕ → Set
  Shape f = Closed (lookupL (livesF f)) f
            × all (λ b → uniqB (VBlock.params b)) (VFun.blocks f) ≡ true
            × targetsF f ≡ true
            × callsF VP f ≡ true
            × allIF vopI f ≡ true

module P (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps) (H : CanonicalName → ℕ) (VP : List (VFun ℕ))
         (fixAll : ∀ f → fixB (lookupL (livesF f)) (paramsOf (VFun.blocks f)) 0 (VFun.blocks f) ≡ true) where
  open Valid ldConst k ro H using (validF)
  open Once.LinCore.VCode.Emit.Vop.VopShape fmt {FS} ldConst using (vopI)
  open Sh ldConst VP using (Shape)

  -- ★ `pv`'s conjuncts, per function (as `ImageFacts` states them)
  Pv : VFun ℕ → Set
  Pv f = validF f ≡ true × callsF VP f ≡ true × allIF vopI f ≡ true

  pv-one : ∀ f → Shape f → Pv f
  pv-one f (cl , uq , tg , cs , ai) =
    Col.V.validF-of ldConst k ro H f (fixAll f) cl uq tg , cs , ai

  -- ★★ `pv` over the program
  pv-of : All Shape VP → All Pv VP
  pv-of = Data.List.Relation.Unary.All.map (λ {f} → pv-one f)
