-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.VCodeCorrect.X86-64 — plan 0.159 (D753): ★★ THE `--vcode`
-- FILE OF A SOURCE MODULE ON X86-64 (`VCodeCorrect.vcode-tr`/`vcode-wf` at
-- the arch).
--
-- The simulation is `ArchCorrectness.X86-64.Sim.x86-64-sim`, typed at the
-- compiler's spelling of the backend (`Backends.backend x86-64`, as
-- `CoreOwed` types its `A`); its first cata's theorem is
-- `VCodeCorrect.X86-64.File.At`'s, stated at the arch's own spelling and met at
-- the compiler's by the equation of the two (backend, simulation) pairs,
-- `refl`, both ends given (`VCodeCorrect.BackendSpelling`, D700). Its
-- numerics, world, run and assembler
-- check are the arch's by definition. No premise beyond `VCodeCorrect`'s:
-- the world answers the program's declarations (the inlining's meaning is
-- proved, `LinCore.Inline.Meaning`, D753).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

module Once.Adequacy.VCodeCorrect.X86-64 where

open import Relation.Binary.PropositionalEquality.Core using (refl)
open import Once.IR.Semantics.Trace using (Interp)
open import Once.Target.Arch using (x86-64; arch-gp)
open import Once.Target.Backends using (backend)
open import Once.Compile.Emit using (entry-owner)
open import Once.Adequacy.VCodeCorrect.BackendSpelling using (tr-at; wf-at)
import Once.Adequacy.VCodeCorrect
import Once.Adequacy.ArchCorrectness.X86-64.ResourceBounds
import Once.Adequacy.ArchCorrectness.X86-64.Sim
import Once.Adequacy.VCodeCorrect.X86-64.File

import Once.Adequacy.CPU.X86-64.ABIMachine
import Once.Adequacy.CPU.Implements

module At (ι : Interp)
          (callees : Once.Adequacy.CPU.X86-64.ABIMachine.Callees) (implements : Once.Adequacy.CPU.Implements.Implements ι callees) where

  -- ★★ the compiler's `--vcode` file of a program runs on X86-64 with master's meaning of it…
  vcode-tr : Once.Adequacy.VCodeCorrect.VCodeTr x86-64 ι callees (Once.Adequacy.CPU.Implements.Implements.needs implements)
  vcode-tr =
    Once.Adequacy.VCodeCorrect.vcode-tr {arch = x86-64} {ι = ι} {cs = callees} {needs = Once.Adequacy.CPU.Implements.Implements.needs implements}
      (λ tbl₀ → Once.Adequacy.ArchCorrectness.X86-64.Sim.x86-64-sim entry-owner tbl₀ ι callees implements)
      (λ _ → refl) (λ _ → refl) (λ _ → refl) (λ _ _ → refl) (λ _ w → w)
      (λ tbl₀ → tr-at {B′ = backend x86-64} (Once.Adequacy.ArchCorrectness.X86-64.Sim.x86-64-sim entry-owner tbl₀ ι callees implements) (Once.Adequacy.ArchCorrectness.X86-64.Sim.x86-64-sim entry-owner tbl₀ ι callees implements) refl (arch-gp x86-64)
                  (Once.Adequacy.VCodeCorrect.X86-64.File.At.file-tr entry-owner tbl₀ ι callees implements))
      (λ tbl₀ → wf-at {B′ = backend x86-64} (Once.Adequacy.ArchCorrectness.X86-64.Sim.x86-64-sim entry-owner tbl₀ ι callees implements) (Once.Adequacy.ArchCorrectness.X86-64.Sim.x86-64-sim entry-owner tbl₀ ι callees implements) refl (arch-gp x86-64)
                  (Once.Adequacy.VCodeCorrect.X86-64.File.At.file-wf entry-owner tbl₀ ι callees implements))

  -- ★★ …and is what the assembler demands
  vcode-wf : Once.Adequacy.VCodeCorrect.VCodeWf x86-64 ι (Once.Adequacy.CPU.Implements.Implements.needs implements)
  vcode-wf =
    Once.Adequacy.VCodeCorrect.vcode-wf {arch = x86-64} {ι = ι} {cs = callees} {needs = Once.Adequacy.CPU.Implements.Implements.needs implements}
      (λ tbl₀ → Once.Adequacy.ArchCorrectness.X86-64.Sim.x86-64-sim entry-owner tbl₀ ι callees implements)
      (λ _ → refl) (λ _ → refl) (λ _ → refl) (λ _ _ → refl) (λ _ w → w)
      (λ tbl₀ → tr-at {B′ = backend x86-64} (Once.Adequacy.ArchCorrectness.X86-64.Sim.x86-64-sim entry-owner tbl₀ ι callees implements) (Once.Adequacy.ArchCorrectness.X86-64.Sim.x86-64-sim entry-owner tbl₀ ι callees implements) refl (arch-gp x86-64)
                  (Once.Adequacy.VCodeCorrect.X86-64.File.At.file-tr entry-owner tbl₀ ι callees implements))
      (λ tbl₀ → wf-at {B′ = backend x86-64} (Once.Adequacy.ArchCorrectness.X86-64.Sim.x86-64-sim entry-owner tbl₀ ι callees implements) (Once.Adequacy.ArchCorrectness.X86-64.Sim.x86-64-sim entry-owner tbl₀ ι callees implements) refl (arch-gp x86-64)
                  (Once.Adequacy.VCodeCorrect.X86-64.File.At.file-wf entry-owner tbl₀ ι callees implements))
