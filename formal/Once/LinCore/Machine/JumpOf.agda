-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.Machine.JumpOf — the label an instruction may jump to: what the image's jumps are listed by
-- (`LinCore.Jumps.Jmps`) and the lockstep of two programs follows (`VCode.Emit.Lockstep.Next`)
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

module Once.LinCore.Machine.JumpOf where

open import Data.Maybe.Base using (Maybe; just; nothing)
open import Once.CCC.Label using (LabelId)
open import Once.CCC.Machine.SMCore using (AbstractInstr; instr-ctrl; c-jmp; c-branch-tag-zero; c-branch-reg)

jump-of : AbstractInstr → Maybe LabelId
jump-of (instr-ctrl (c-jmp l))             = just l
jump-of (instr-ctrl (c-branch-tag-zero l)) = just l
-- (D629: the register branch's target too)
jump-of (instr-ctrl (c-branch-reg _ _ l))  = just l
{-# CATCHALL #-}
jump-of _                                  = nothing
