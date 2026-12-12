-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Target.ABI — each target's calling convention at an external call,
-- by `Arch` (plan 0.111 S2.3, D769).
--
-- The conventions are the target layer's (`Once.Target.<arch>.ABI`, D767);
-- this module only dispatches on the arch, as `Target.Arch.arch-numerics`
-- does for the numbers. It is its own module, not part of `Target.Arch`, so
-- that `Target.Arch` (imported by nearly every module) does not load the Spec's
-- ABI.
------------------------------------------------------------------------

module Once.Target.ABI where

open import Once.Spec.ABI using (Convention)
open import Once.Target.Arch using (Arch; x86-64; x86-32; riscv64)
import Once.Target.X86-64.PhysReg
import Once.Target.X86-32.PhysReg
import Once.Target.X86-64.ABI
import Once.Target.X86-32.ABI
import Once.Target.RiscV64.ABI

-- the register file a target's convention names
ABIReg : Arch → Set
ABIReg x86-64  = Once.Target.X86-64.PhysReg.Reg
ABIReg x86-32  = Once.Target.X86-32.PhysReg.Reg
ABIReg riscv64 = Once.Target.RiscV64.ABI.GPR

convention : (arch : Arch) → Convention (ABIReg arch)
convention x86-64  = Once.Target.X86-64.ABI.sysv-x86-64
convention x86-32  = Once.Target.X86-32.ABI.fastcall-i386
convention riscv64 = Once.Target.RiscV64.ABI.lp64-riscv64
