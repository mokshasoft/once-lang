-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.ArchCorrectness.X86-64.RegRoles
--
-- x86-64's answer to `FlatCore.RegRoles` (Plan 0.65 G1c). Five roles, five
-- registers, injectively — the assignment `AbstractToX86.compile-abstract`
-- already makes, written down once where the correspondence can name it.
--
-- The long-lived roles sit in callee-saved registers (r12/r15) and the
-- transient ones in the SysV argument/return registers (rax/rdi), which is
-- why a closure call can cross an arith block without spilling them.
--
-- Because this is a CONCRETE record, every projection reduces: `out-reg` IS
-- `rax` definitionally, so introducing the role names changes nothing the
-- typechecker does. That is what makes G1c step 1 a pure rename.
------------------------------------------------------------------------

module Once.Adequacy.ArchCorrectness.X86-64.RegRoles where

open import Once.Target.X86-64.PhysReg using (Reg; rsp; r12; r15; rax; rdi; r13; r14; rbx; rbp)
open import Data.Nat.Base using (zero; suc)
open import Once.Adequacy.ArchCorrectness.FlatCore.RegRoles
  using (RegRoles; Role; role-sp; role-clos; role-heap; role-out; role-in1; role-gp)

x86-64-reg-of : Role → Reg
x86-64-reg-of role-sp      = rsp
x86-64-reg-of role-clos    = r12
x86-64-reg-of role-heap    = r15
x86-64-reg-of role-out     = rax
x86-64-reg-of role-in1     = rdi
-- D530: the allocatable registers, `r13` and `r14` (not `rdx`: the arith
-- division's scratch, `Xdiv`)
x86-64-reg-of (role-gp zero)    = r13
x86-64-reg-of (role-gp (suc zero)) = r14
-- D626: rbx and rbp (callee-saved for C, preserved by every arith block: `ArithFrame.block-ccc`)
x86-64-reg-of (role-gp (suc (suc zero))) = rbx
x86-64-reg-of (role-gp (suc (suc (suc _)))) = rbp

x86-64-roles : RegRoles Reg
x86-64-roles = record { reg-of = x86-64-reg-of ; gp-k = 4 }

module RegRoles′ = RegRoles x86-64-roles
