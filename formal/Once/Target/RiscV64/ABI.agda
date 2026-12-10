-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Target.RiscV64.ABI — riscv64's calling convention at an external call
-- (`Once.Spec.ABI.Convention`, plan 0.111 S1, D767).
--
-- RISC-V LP64's integer registers, by D767's placement: the argument in `a0`,
-- the answer's destination in `a1`, the answer in `a0`. Callee-saved: `s0`–`s11`
-- and `sp`; `gp` and `tp` are not allocatable and are kept as well. The
-- callee may use 64 words (512 bytes) below `sp` at the call, and `sp` is
-- 16-byte aligned there (2 words). (LP64 without D: no FP state, as the model
-- has none; `fs0`–`fs11` join `others` when it does.)
--
-- The convention is over the WHOLE integer file (`GPR`); the model's register
-- file (`PhysReg.Reg`) is a part of it, embedded by `fromPhys` (`fp` is `s0`).
-- The registers the model lacks (`gp tp s5`–`s11 t5 t6`) are never written by
-- compiled code; that a real stub keeps `gp tp s5`–`s11` is checked by the stub
-- sweep (plan 0.111 S2), not by the model.
------------------------------------------------------------------------

module Once.Target.RiscV64.ABI where

open import Data.List using ([]; _∷_)
open import Once.Spec.ABI using (Convention)
import Once.Target.RiscV64.PhysReg as P

-- the integer registers, by their ABI names
data GPR : Set where
  zero ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : GPR

-- the model's registers among them
fromPhys : P.Reg → GPR
fromPhys P.zero = zero
fromPhys P.ra   = ra
fromPhys P.sp   = sp
fromPhys P.fp   = s0
fromPhys P.a0   = a0
fromPhys P.a1   = a1
fromPhys P.a2   = a2
fromPhys P.a3   = a3
fromPhys P.a4   = a4
fromPhys P.a5   = a5
fromPhys P.a6   = a6
fromPhys P.a7   = a7
fromPhys P.s1   = s1
fromPhys P.s2   = s2
fromPhys P.s3   = s3
fromPhys P.s4   = s4
fromPhys P.t0   = t0
fromPhys P.t1   = t1
fromPhys P.t2   = t2
fromPhys P.t3   = t3
fromPhys P.t4   = t4

lp64-riscv64 : Convention GPR
lp64-riscv64 = record
  { word-bytes     = 8
  ; arg            = a0
  ; dst            = a1
  ; ret            = a0
  ; sp             = sp
  ; others         = gp ∷ tp ∷ s0 ∷ s1 ∷ s2 ∷ s3 ∷ s4 ∷ s5 ∷ s6 ∷ s7 ∷ s8 ∷ s9 ∷ s10 ∷ s11 ∷ []
  ; stack-words    = 64
  ; sp-align-words = 2
  }
