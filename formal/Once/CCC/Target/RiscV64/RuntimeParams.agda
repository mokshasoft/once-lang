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
