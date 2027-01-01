-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Compile.EntryCode — plan 0.159 step 4a (3e): ★ A FUNCTION'S CODE BETWEEN ITS ENTRY AND ITS BODY: the area's
-- address kept, the parameters in, the frame's register set where it has one. Of a function and its frame's words.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ)
open import Once.Spec.Numerics using (TargetNum)
open import Once.Spec.Name using (CanonicalName)
open import Once.CCC.Machine.SMCore using (AbstractInstr; AbstractTrace; RegOps)
open import Once.LinCore.Core.FlatTypes using (Lit)

module Once.LinCore.VCode.Compile.EntryCode (fmt : TargetNum) (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps)
                                            (H : CanonicalName → ℕ) where

open import Data.Bool.Base using (if_then_else_)
open import Data.List.Base using ([]; _++_; length)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun)
open import Once.LinCore.VCode.Compile.Alloc fmt using (argBase)
open import Once.LinCore.VCode.Compile.Emit fmt using (module Emit; module EmitAt)
open Emit ldConst k ro using (module InFun; bufOf; inRegsN; argsInRegs; retsF; saveIf)
open EmitAt ldConst k ro H using (colOf; regFramed; setF)

-- its parameters in, from registers or the area, at a frame of `b` words
paramsR : ℕ → VFun ℕ → AbstractTrace
paramsR b f = if argsInRegs (length (VFun.params f))
              then InFun.regsToNames (VFun.name f) (bufOf f) b (colOf f) [] argBase (VFun.params f)
              else InFun.paramsIn (VFun.name f) (bufOf f) b (colOf f) [] 0 (VFun.params f)

entryR : ℕ → VFun ℕ → AbstractTrace
entryR b f = saveIf (inRegsN (retsF f)) (bufOf f) ++ (paramsR b f ++ setF (regFramed f))
