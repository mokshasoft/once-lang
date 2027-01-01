-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.Landing — plan 0.159 step 4a (3e): ★ WHERE A CALL ENDS, in both machines: at its callee's code, past that
-- function's entry code (`EntryCode`). The relation over the emitted program reads which function runs, and that its frame's
-- register is set.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; suc; _+_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.LinCore.Core.FlatTypes using (Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (AbstractInstr; AbstractTrace; RegOps; module LocState)
open import Once.Spec.Name using (CanonicalName)
import Once.LinCore.VCode.Syntax

module Once.LinCore.VCode.Emit.Landing (fmt : TargetNum) {FS : FrameSemantics} (ldConst : ∀ {b} → Lit b → AbstractInstr)
  (fr : Once.LinCore.VCode.Syntax.VFun fmt ℕ → ℕ) (k : ℕ) (ro : RegOps) (H : CanonicalName → ℕ) where

import Data.Nat
open import Data.Bool.Base using (false)
open import Data.Maybe.Base using (just)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
open import Once.CCC.Label using (EntryId)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Data.List.Base using (length)
open import Once.LinCore.VCode.Compile.EntryCode fmt ldConst k ro H using (entryR)
open Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; module Machine)
open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VProg; VState; module VState; findFn)
open FlatMachine {FS} using (FlatState; module FlatState; find-entry)

-- ★ where a call ends
record Landed (P : VProg) (image : AbstractTrace) (σ : VState) (fs : FlatState) : Set where
  field
    q     : EntryId
    F     : VFun ℕ
    j     : ℕ
    found : findFn P q ≡ just F
    entry : find-entry image q ≡ just j
    blks  : VState.blocks σ ≡ VFun.blocks F
    code  : VState.code σ ≡ VFun.entry F
    frm   : VState.frame σ ≡ fr F
    runs  : LocState.halted (FlatState.floc fs) ≡ false
    pc    : FlatState.fpc fs ≡ suc j + length (entryR (fr F) F)
