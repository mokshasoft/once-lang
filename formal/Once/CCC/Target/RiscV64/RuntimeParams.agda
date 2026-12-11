-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Target.RiscV64.RuntimeParams
--
-- RISC-V 64 runtime environment assumptions.
--
-- Provides the RuntimeContract for RISC-V64, capturing what the
-- OS/linker guarantees: memory region bounds and disjointness.
------------------------------------------------------------------------

module Once.CCC.Target.RiscV64.RuntimeParams where

open import Once.Memory.RuntimeContract
import Once.Spec.Word
open import Data.Nat.Base using (ℕ)

------------------------------------------------------------------------
-- RISC-V64 RuntimeContract
--
-- Memory bounds, region validity, and disjointness guarantees
-- provided by the runtime environment — in the 64-bit address space (D765).
------------------------------------------------------------------------

postulate
  rv64-runtime : RuntimeContract (Once.Spec.Word.Width.modulus 64)

-- THE PLATFORM'S STACK ALIGNMENT, in bytes (plan 0.111 S4): the stack pointer an
-- ELF executable starts with, by the RiscV64 psABI. Another format or a bare-metal
-- start has its own; what the calls need is the convention's
-- (`Once.Target.RiscV64.ABI`), compared in `…ArchCorrectness.RiscV64.Entry`.
loader-align : ℕ
loader-align = 16
