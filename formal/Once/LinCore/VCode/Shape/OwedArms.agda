-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

{-# OPTIONS --guardedness #-}

------------------------------------------------------------------------
-- Once.LinCore.VCode.Shape.OwedArms — plan 0.159 (P2–P11): ★ WHAT THE LOOPS NOT YET PROVED OWE, as postulates in one place.
--
-- A fold compiled as its own loop (`Lowering.BlockChoice.ArmKey`, the sum's apart) has a function the shape unit reads:
-- its parameters and returns of the key's widths (`arm-ret`), and, where it pushes no word, the checks every function
-- passes (`arm-sh`: closed, parameters distinct, targets and calls of their arity, the SigOps shaped). Each arm's proof
-- discharges its part; the module goes with the last one, before the branch lands on master.
------------------------------------------------------------------------

open import Data.Nat.Base using (ℕ)
open import Data.List.Base using (List)
open import Data.Product.Base using (_,_)
open import Data.List.Membership.Propositional using (_∈_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (AbstractInstr; RegOps)
open import Once.LinCore.Core.FlatTypes using (Base; Lit)

module Once.LinCore.VCode.Shape.OwedArms (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) {FS : FrameSemantics} where

open import Once.LinCore.Image.Universe fmt bw using (module Univ; Univ; cty)
open import Once.LinCore.VCode.Syntax fmt using (VFun)
import Once.LinCore.VCode.Shape.BlockFunction

module _ (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) where
  open Once.LinCore.VCode.Shape.BlockFunction.BFv fmt ans bw {FS} U ncty using (ArmRet; module Sh)

  postulate
    arm-ret : ArmRet
    arm-sh  : (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps) (VP : List (VFun ℕ)) → Sh.ArmSh ldConst k ro VP
