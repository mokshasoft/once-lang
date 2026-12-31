-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.ArchCorrectness.RiscV64.RegRoles
--
-- riscv64's answer to `FlatCore.RegRoles` — THE SECOND INSTANCE, and the
-- point of writing it now rather than at G2 (plan 0.65, 2026-08-12).
--
-- A core with one instance is not known to be generic; it is only known to
-- typecheck. Every assignment below is read off `AbstractToRiscV`, the same
-- way x86-64's was read off `AbstractToX86`:
--
--     mv a0 t0                   Output := Input1     → a0, t0
--     mv a0 s2 ; addi s2 s2 n    alloc-heap           → s2 is the frontier
--     mv s1 t0                   save-closure-reg     → s1
--     addi sp sp -n              alloc-stack          → sp
--
-- Five roles, five distinct registers — INJECTIVE. (It was eight until plan
-- 0.66 retired `Input2`/`a1`, the role x86-32 had no free register for, and
-- seven until plan 0.135 retired `Scratch`/`s3` and `Count`/`s4` with the
-- only instructions that read them.)
------------------------------------------------------------------------

module Once.Adequacy.ArchCorrectness.RiscV64.RegRoles where

open import Once.Target.RiscV64.PhysReg using (Reg; sp; s1; s2; a0; t0; gp-order)
import Once.Target.GpOrder
open import Data.Bool.Base using (true; false)
open import Once.Adequacy.ArchCorrectness.FlatCore.RegRoles
  using (RegRoles; Role; role-sp; role-clos; role-heap; role-out; role-in1; role-gp; role-hd)

riscv64-reg-of : Role → Reg
riscv64-reg-of role-sp      = sp
riscv64-reg-of role-clos    = s1
riscv64-reg-of role-heap    = s2
riscv64-reg-of role-out     = a0
riscv64-reg-of role-in1     = t0
-- the allocatable registers: `Gp i` is the i-th of the allocation order (`PhysReg.gp-order`, D791)
riscv64-reg-of (role-gp i) = Once.Target.GpOrder.at gp-order i
-- D818: no record word in a register (`hd-on = false`); the role is unrealised
riscv64-reg-of role-hd     = sp

riscv64-roles : RegRoles Reg
riscv64-roles = record { reg-of = riscv64-reg-of ; gp-k = Once.Target.GpOrder.size gp-order ; hd-on = false ; hd-word = 0 ; clos-on = true }

module RegRoles′ = RegRoles riscv64-roles
