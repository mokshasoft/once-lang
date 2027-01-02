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

open import Once.Target.X86-64.PhysReg using (Reg; rsp; r12; r15; rax; rdi; r14; gp-order)
import Once.Target.GpOrder
open import Data.Bool.Base using (true)
open import Once.CCC.Target.X86-64.AbstractToX86 using (head-reg-word)
open import Once.Adequacy.ArchCorrectness.FlatCore.RegRoles
  using (RegRoles; Role; role-sp; role-clos; role-heap; role-out; role-in1; role-gp; role-hd)

x86-64-reg-of : Role → Reg
x86-64-reg-of role-sp      = rsp
x86-64-reg-of role-clos    = r12
x86-64-reg-of role-heap    = r15
x86-64-reg-of role-out     = rax
x86-64-reg-of role-in1     = rdi
-- the allocatable registers: `Gp i` is the i-th of the allocation order (`PhysReg.gp-order`, D792)
x86-64-reg-of (role-gp i) = Once.Target.GpOrder.at gp-order i
-- D814/D819: the record's head word (`AbstractToX86.head-reg-word`) lives in `%r14`, out of `gp-order`
x86-64-reg-of role-hd     = r14

x86-64-roles : RegRoles Reg
x86-64-roles = record { reg-of = x86-64-reg-of ; gp-k = Once.Target.GpOrder.size gp-order
               ; hd-on = true ; hd-word = head-reg-word ; clos-on = true }

module RegRoles′ = RegRoles x86-64-roles
