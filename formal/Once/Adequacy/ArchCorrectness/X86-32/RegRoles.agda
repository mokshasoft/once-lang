-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.ArchCorrectness.X86-32.RegRoles
--
-- x86-32's answer to `FlatCore.RegRoles` — THE THIRD INSTANCE, and the one
-- that could not be written until plan 0.66 (D108).
--
-- Plan 0.65's G1c measured that this record was UNFILLABLE here: eight GPRs,
-- nine roles counting the frame pointer, `Input2` and `Scratch` both `edx`, and
-- no free register to move to — `ebp` is the live frame anchor every i386
-- epilogue restores `%esp` from, so reassigning it is a SIGSEGV, not a fix.
-- D108 resolved it by deleting the role rather than finding a register:
-- `Input2` had no producer on any arch. Seven roles remain, and x86-32 has
-- exactly seven registers to spare.
--
-- Every assignment below is read off `AbstractToX86-32`, the same way the other
-- two were read off their emitters — NOT off its comments, which called `%edi`
-- "Input2" while `count-*` is what writes it (corrected by D108):
--
--     mov eax, ecx               Output := Input1     → eax, ecx
--     mov eax, esi ; add esi, n  alloc-heap           → esi is the frontier
--     mov edx, ecx               save-closure-reg     → edx (only to the call, D925)
--     sub esp, n                 alloc-stack          → esp
--
-- Five roles, five distinct registers — INJECTIVE (seven until plan 0.135
-- retired `Scratch`/`edx` and `Count`/`edi` with the only instructions that
-- read them), with `ebp` reserved (it
-- is not a role: it is the frame ceremony `Once/Target/X86-32.agda` emits in
-- the TEXT, outside the abstract trace entirely).
------------------------------------------------------------------------

module Once.Adequacy.ArchCorrectness.X86-32.RegRoles where

open import Once.Target.X86-32.PhysReg using (Reg; esp; edx; esi; eax; ecx; gp-order)
import Once.Target.GpOrder
open import Data.Bool.Base using (false)
open import Once.Adequacy.ArchCorrectness.FlatCore.RegRoles
  using (RegRoles; Role; role-sp; role-clos; role-heap; role-out; role-in1; role-gp; role-hd)

x86-32-reg-of : Role → Reg
x86-32-reg-of role-sp      = esp
-- (D925) unrealised (`clos-on = false`): `edx` holds the closure only from its save to the call
x86-32-reg-of role-clos    = edx
x86-32-reg-of role-heap    = esi
x86-32-reg-of role-out     = eax
x86-32-reg-of role-in1     = ecx
-- the allocatable registers: `Gp i` is the i-th of the allocation order (`PhysReg.gp-order`, D792)
x86-32-reg-of (role-gp i) = Once.Target.GpOrder.at gp-order i
-- D819: no record word in a register (`hd-on = false`); the role is unrealised
x86-32-reg-of role-hd     = esp

x86-32-roles : RegRoles Reg
x86-32-roles = record { reg-of = x86-32-reg-of ; gp-k = Once.Target.GpOrder.size gp-order ; hd-on = false ; hd-word = 0 ; clos-on = false }

module RegRoles′ = RegRoles x86-32-roles
