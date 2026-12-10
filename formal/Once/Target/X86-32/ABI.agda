-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Target.X86-32.ABI — x86-32's calling convention at an external call
-- (`Once.Spec.ABI.Convention`, plan 0.111 S1, D767).
--
-- i386 System V with `fastcall` (the first two word parameters in `ecx`,
-- `edx`), by D767's placement: the argument in `ecx`, the answer's
-- destination in `edx`, the answer in `eax`. Callee-saved: `ebx esi edi ebp`
-- and `esp`; `eax ecx edx` and the flags are not kept. The callee may use 64
-- words (256 bytes, the return address included) below `esp` at the call,
-- and `esp` is 16-byte aligned there (4 words). The model's register file
-- (`PhysReg.Reg`) is the whole integer file.
------------------------------------------------------------------------

module Once.Target.X86-32.ABI where

open import Data.List using ([]; _∷_)
open import Once.Spec.ABI using (Convention)
open import Once.Target.X86-32.PhysReg using (Reg; eax; ebx; ecx; edx; esi; edi; ebp; esp)

fastcall-i386 : Convention Reg
fastcall-i386 = record
  { word-bytes     = 4
  ; arg            = ecx
  ; dst            = edx
  ; ret            = eax
  ; sp             = esp
  ; others         = ebx ∷ esi ∷ edi ∷ ebp ∷ []
  ; stack-words    = 64
  ; sp-align-words = 4
  }
