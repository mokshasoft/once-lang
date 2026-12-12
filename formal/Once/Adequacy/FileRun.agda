-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.FileRun — plan 0.107, moved here by plan 0.159 T4b: THE
-- FILE ON ITS ARCH. What the compiler emits (`Emit.FileOf arch`) and what the
-- CPU model decodes are the SAME type, so a file's run and its assembler's
-- check are read off the arch's own `ArchSemantics`.
--
-- `Adequacy.Compile` (the verified pipeline, with the front end) and
-- `LinCore.CoreArchG` (the compiler's file on any arch, back end only) both
-- state their theorems over these two definitions; this module loads no
-- front end.
------------------------------------------------------------------------

module Once.Adequacy.FileRun where

import Data.Unit
open import Once.Spec.Trace using (Tr)
open import Once.IR.Semantics.Trace using (Interp)
open import Once.Adequacy.CPU.Interface using (ArchSemantics)
open import Once.Target.Arch using (Arch; x86-64; x86-32; riscv64)
import Once.Compile.Emit as Emit
import Once.Adequacy.CPU as CPU

AsmWF-of : (arch : Arch) → Emit.FileOf arch → Set
AsmWF-of x86-64  = ArchSemantics.AsmWF (CPU.arch-semantics x86-64)
AsmWF-of x86-32  = ArchSemantics.AsmWF (CPU.arch-semantics x86-32)
AsmWF-of riscv64 = ArchSemantics.AsmWF (CPU.arch-semantics riscv64)

-- the environment hands the file's program over at its entry point, and it runs
-- (plan 0.111 S2.3, D769: against an implementation's meaning `ι` and its callees `cs`)
run-file : (arch : Arch) → Interp → CPU.CalleesOf arch → Emit.FileOf arch → Tr Data.Unit.⊤
run-file x86-64  ι cs F = ArchSemantics.run-trace (CPU.arch-semantics x86-64)  ι cs F (ArchSemantics.initialState (CPU.arch-semantics x86-64)  F)
run-file x86-32  ι cs F = ArchSemantics.run-trace (CPU.arch-semantics x86-32)  ι cs F (ArchSemantics.initialState (CPU.arch-semantics x86-32)  F)
run-file riscv64 ι cs F = ArchSemantics.run-trace (CPU.arch-semantics riscv64) ι cs F (ArchSemantics.initialState (CPU.arch-semantics riscv64) F)
