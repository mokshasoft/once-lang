-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.Landing — plan 0.159 step 4a (3e): ★ WHERE A CALL ENDS, in both machines: which function it entered, and
-- the pc past that function's entry with no other entry between. The relation over the emitted program reads which function
-- runs, and that its frame's register is set.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ)
open import Once.Spec.Numerics using (TargetNum)
open import Once.LinCore.Core.FlatTypes using (Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (AbstractInstr; AbstractTrace)
import Once.LinCore.VCode.Syntax

module Once.LinCore.VCode.Emit.Landing (fmt : TargetNum) {FS : FrameSemantics} (ldConst : ∀ {b} → Lit b → AbstractInstr)
  (fr : Once.LinCore.VCode.Syntax.VFun fmt ℕ → ℕ) where

import Data.Nat
open import Data.Maybe.Base using (just)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
open import Once.CCC.Label using (EntryId)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.LinCore.VCode.Emit.Steady {FS} using (Past)
open Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; module Machine)
open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VProg; VState; module VState; findFn)
open FlatMachine {FS} using (FlatState; module FlatState; find-entry)

-- ★ (plan 0.159 4a) where a call ends: at its callee's code, past that entry, before its next
record Landed (P : VProg) (image : AbstractTrace) (σ : VState) (fs : FlatState) : Set where
  field
    q     : EntryId
    F     : VFun ℕ
    j     : ℕ
    found : findFn P q ≡ just F
    entry : find-entry image q ≡ just j
    blks  : VState.blocks σ ≡ VFun.blocks F
    code  : VState.code σ ≡ VFun.entry F
    past  : Past image j (FlatState.fpc fs)
