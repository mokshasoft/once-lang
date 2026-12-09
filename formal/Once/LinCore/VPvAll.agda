-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VPvAll — plan 0.159, D743 item 4: ★ `pv` (EmitStepSim's
-- `ImageFacts`) FROM THE LOWERING'S PER-FUNCTION SHAPE.
--
-- Of `pv`'s four conjuncts per function, two need nothing of the lowering:
-- the fused-load check (`VPvFuse`: every function), and `validF` up to four
-- structural facts (`VPvValid`) of which one, the liveness a fixpoint, holds
-- of every function too (`VPvConv.Fix`, given `eqL` nameable: `fixAll`).
-- What is left is the lowering's `Shape`: its entry closed, its blocks'
-- parameters distinct, its jumps' targets there with their arity, its
-- direct calls' targets in the program with their arities, its sigops'
-- argument/answer counts. `pv-of` assembles `pv` from those.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics)

module Once.LinCore.VPvAll (fmt : TargetNum) {FS : FrameSemantics} where

open import Data.Nat.Base using (ℕ)
open import Data.Bool.Base using (Bool; true)
open import Data.Bool.ListAction using (all)
open import Data.List using (List)
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
open import Once.CCC.Machine.SMCore using (AbstractInstr; RegOps)
open import Once.LinCore.Flat using (Lit)
open import Once.LinCore.VCode fmt using (VFun; module VFun; VBlock; module VBlock; VIns; VCode)
open import Once.LinCore.VAlloc fmt using (lookupL; paramsOf; livesF)
open import Once.LinCore.VCheck fmt using (fixB)
open import Once.LinCore.VCheckSound fmt using (uniqB; targetsF; callsF; allIF; allSF; module Valid)
open import Once.LinCore.VPvDefd fmt using (Closed)
open import Once.LinCore.VPvValid fmt using (module Col)
open import Once.LinCore.VPvFuse fmt {FS} using (module Gen)
import Once.LinCore.EmitJoint
import Once.LinCore.EmitVop
import Once.LinCore.VEmit

module P (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps) (VP : List (VFun ℕ))
         (fixAll : ∀ f → fixB (lookupL (livesF f)) (paramsOf (VFun.blocks f)) 0 (VFun.blocks f) ≡ true) where
  open Once.LinCore.VEmit.Emit fmt ldConst k ro using (bufOf; frOf; colOf; usesF)
  open Valid ldConst k ro using (validF)
  open Once.LinCore.EmitVop.VopShape fmt {FS} ldConst using (vopI)

  -- (EmitStepSim's `FzD`, spelled out)
  FzD : VFun ℕ → VIns ℕ → VCode ℕ → Bool
  FzD f = Once.LinCore.EmitJoint.FuseCheck.fzDeadI fmt {FS} ldConst k ro (VFun.name f) (bufOf f) (frOf f) (colOf f) (usesF f)
            (lookupL (livesF f)) (paramsOf (VFun.blocks f))

  -- ★ the lowering's facts, per function
  Shape : VFun ℕ → Set
  Shape f = Closed (lookupL (livesF f)) f
            × all (λ b → uniqB (VBlock.params b)) (VFun.blocks f) ≡ true
            × targetsF f ≡ true
            × callsF VP f ≡ true
            × allIF vopI f ≡ true

  -- ★ `pv`'s conjuncts, per function (as `ImageFacts` states them)
  Pv : VFun ℕ → Set
  Pv f = validF f ≡ true × callsF VP f ≡ true × allIF vopI f ≡ true × allSF (FzD f) f ≡ true

  pv-one : ∀ f → Shape f → Pv f
  pv-one f (cl , uq , tg , cs , ai) =
    Col.V.validF-of ldConst k ro f (fixAll f) cl uq tg , cs , ai , Gen.Fz.fz-ok ldConst k ro (VFun.name f) (bufOf f) (frOf f) (colOf f) f

  -- ★★ `pv` over the program
  pv-of : All Shape VP → All Pv VP
  pv-of = Data.List.Relation.Unary.All.map (λ {f} → pv-one f)
