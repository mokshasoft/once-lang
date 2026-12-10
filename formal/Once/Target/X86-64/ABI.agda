-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Target.X86-64.ABI — x86-64's calling convention at an external call
-- (`Once.Spec.ABI.Convention`, plan 0.111 S1, D767).
--
-- System V AMD64's integer registers, by D767's placement (a scalar in the
-- register, a block by its address): the argument in `rdi` (the first
-- integer parameter), the answer's destination in `rsi` (the second), the
-- answer in `rax`. Callee-saved: `rbx rbp r12 r13 r14 r15` and `rsp`.
-- The callee may use 64 words (512 bytes, the return address included) below
-- `rsp` at the call, and `rsp` is 16-byte aligned there (2 words).
-- The model's register file (`PhysReg.Reg`) is the whole integer file.
------------------------------------------------------------------------

module Once.Target.X86-64.ABI where

open import Data.List using ([]; _∷_)
open import Once.Spec.ABI using (Convention)
open import Once.Target.X86-64.PhysReg using (Reg; rax; rbx; rsi; rdi; rbp; rsp; r12; r13; r14; r15)

sysv-x86-64 : Convention Reg
sysv-x86-64 = record
  { word-bytes     = 8
  ; arg            = rdi
  ; dst            = rsi
  ; ret            = rax
  ; sp             = rsp
  ; others         = rbx ∷ rbp ∷ r12 ∷ r13 ∷ r14 ∷ r15 ∷ []
  ; stack-words    = 64
  ; sp-align-words = 2
  }
