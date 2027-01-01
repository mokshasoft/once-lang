-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Compile.FramedForms — plan 0.159 step 4a (3e): THE CODE OF A FUNCTION EMITTED THROUGH ITS FRAME REGISTER, decided
-- (`framedB`): word SigOps, loads, stores and the heap, its pushes and pops, its jumps and returns. No call, no SigOp through
-- the stack, no end of the program.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (AbstractInstr)
open import Once.LinCore.Core.FlatTypes using (Lit)

module Once.LinCore.VCode.Compile.FramedForms (fmt : TargetNum) {FS : FrameSemantics} (ldConst : ∀ {b} → Lit b → AbstractInstr) where

import Data.Nat
open import Data.Nat.Base using (ℕ)
open import Data.Bool.Base using (Bool; true; false; _∧_)
open import Data.List.Base using (List; []; _∷_)
open import Once.LinCore.VCode.Syntax fmt
open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (pureW)

framedI : VIns ℕ → Bool
framedI (vmov _ _)       = true
framedI (vld _ _ _)      = true
framedI (vst _ _ _)      = true
framedI (vaddr _ _ _)    = true
framedI (valloc _ _)     = true
framedI (vfreec _ _ _)   = true
framedI (vlit _ _)       = true
framedI (vtag _ _)       = true
framedI (vcode _ _)      = true
framedI (vz _ _)         = true
framedI (vbumpt _ _)     = true
framedI (vroom _)        = true
framedI vfits            = true
framedI (vop s _ _)      = pureW s
framedI (vpush _)        = true
framedI (vpushz _ _)     = true
framedI (vpop _)         = true
framedI (vfree _ _)      = false
framedI (vnz _ _)        = false
framedI (vcall _ _ _)    = false
framedI (vcallt _ _ _)   = false
framedI (vcallc _ _ _ _) = false
framedI (vtake _ _)      = false
framedI (vgive _ _)      = false
framedI (vbump _ _)      = false
framedI (vkeep _)        = false

framedC : VCode ℕ → Bool
framedC (i ⨾ c)           = framedI i ∧ framedC c
framedC (jmp _ _)         = true
framedC (brt _ _ _ _ _) = true
framedC (ret _)           = true
framedC leave             = false

blocksB : List (VBlock ℕ) → Bool
blocksB []       = true
blocksB (b ∷ bs) = framedC (VBlock.body b) ∧ blocksB bs

-- ★ a function's
framedB : VFun ℕ → Bool
framedB f = framedC (VFun.entry f) ∧ blocksB (VFun.blocks f)
