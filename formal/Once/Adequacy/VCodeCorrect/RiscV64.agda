-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.VCodeCorrect.RiscV64 — plan 0.159 (D753): ★★ THE `--vcode`
-- FILE OF A SOURCE MODULE ON RiscV64 (`VCodeCorrect.vcode-tr`/`vcode-wf` at
-- the arch).
--
-- The simulation is `ArchCorrectness.RiscV64.Sim.riscv64-sim`, typed at the
-- compiler's spelling of the backend (`Backends.backend riscv64`, as
-- `CoreOwed` types its `A`); its first cata's theorem is
-- `VCodeCorrect.RiscV64.File.At`'s, stated at the arch's own spelling and met at
-- the compiler's by the equation of the two (backend, simulation) pairs,
-- `refl`, both ends given (`VCodeCorrect.BackendSpelling`, D700). Its
-- numerics, world, run and assembler
-- check are the arch's by definition. No premise beyond `VCodeCorrect`'s:
-- the world answers the program's declarations (the inlining's meaning is
-- proved, `LinCore.Inline.Meaning`, D753).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

module Once.Adequacy.VCodeCorrect.RiscV64 where

open import Relation.Binary.PropositionalEquality.Core using (refl)
open import Once.IR.Semantics.Trace using (Interp)
open import Once.Target.Arch using (riscv64; arch-gp)
open import Once.Target.Backends using (backend)
open import Once.Compile.Emit using (entry-owner)
open import Once.Adequacy.VCodeCorrect.BackendSpelling using (tr-at; wf-at)
open import Once.Adequacy.VCodeCorrect.Glue using (BridgedAt)
open import Once.Denotation.Program using (IRFun)
open import Data.List.Base using (List)
import Once.Adequacy.VCodeCorrect
import Once.Adequacy.ArchCorrectness.RiscV64.ResourceBounds
import Once.Adequacy.ArchCorrectness.RiscV64.Sim
import Once.Adequacy.VCodeCorrect.RiscV64.File

import Once.Adequacy.CPU.RiscV64.ABIMachine
import Once.Adequacy.CPU.Implements
import Once.IR
import Once.IRTy
import Once.LinCore.VCode.Top.Flat
import Once.LinCore.VCode.Top.FlatFacts
import Once.CCC.Target.RiscV64.VCode.TopLink

module At (ι : Interp)
          (callees : Once.Adequacy.CPU.RiscV64.ABIMachine.Callees) (implements : Once.Adequacy.CPU.Implements.Implements ι callees) where

  private
    -- ★ the flat theorem at the compiler's image, at the arch's simulation: the file's route takes it as a
    -- parameter, and meets its proof here (`VCode.Top.FlatFacts`)
    fs : ∀ (tbl₀ tbl : List IRFun) (ir : Once.IR.IR Once.IRTy.Unit Once.IRTy.Unit) (bf : BridgedAt (Once.Adequacy.ArchCorrectness.RiscV64.Sim.riscv64-sim entry-owner tbl₀ ι callees implements) tbl ir)
       → Once.LinCore.VCode.Top.FlatFacts.FlatSound (Once.Adequacy.ArchCorrectness.RiscV64.Sim.riscv64-sim entry-owner tbl₀ ι callees implements) tbl ir bf (arch-gp riscv64)
    fs tbl₀ tbl ir bf = Once.LinCore.VCode.Top.Flat.flat-sound (Once.Adequacy.ArchCorrectness.RiscV64.Sim.riscv64-sim entry-owner tbl₀ ι callees implements) tbl ir bf (arch-gp riscv64)
                          (Once.CCC.Target.RiscV64.VCode.TopLink.At.I entry-owner tbl₀ ι callees implements) (Once.CCC.Target.RiscV64.VCode.TopLink.At.kg entry-owner tbl₀ ι callees implements)

    fi : ∀ (tbl₀ tbl : List IRFun) (ir : Once.IR.IR Once.IRTy.Unit Once.IRTy.Unit) (bf : BridgedAt (Once.Adequacy.ArchCorrectness.RiscV64.Sim.riscv64-sim entry-owner tbl₀ ι callees implements) tbl ir)
       → Once.LinCore.VCode.Top.FlatFacts.FlatIr (Once.Adequacy.ArchCorrectness.RiscV64.Sim.riscv64-sim entry-owner tbl₀ ι callees implements) tbl ir bf (arch-gp riscv64)
    fi tbl₀ tbl ir bf = Once.LinCore.VCode.Top.Flat.flat-ir (Once.Adequacy.ArchCorrectness.RiscV64.Sim.riscv64-sim entry-owner tbl₀ ι callees implements) tbl ir bf (arch-gp riscv64)
                          (Once.CCC.Target.RiscV64.VCode.TopLink.At.I entry-owner tbl₀ ι callees implements) (Once.CCC.Target.RiscV64.VCode.TopLink.At.kg entry-owner tbl₀ ι callees implements)

  -- ★★ the compiler's `--vcode` file of a program runs on RiscV64 with master's meaning of it…
  vcode-tr : Once.Adequacy.VCodeCorrect.VCodeTr riscv64 ι callees (Once.Adequacy.CPU.Implements.Implements.needs implements)
  vcode-tr =
    Once.Adequacy.VCodeCorrect.vcode-tr {arch = riscv64} {ι = ι} {cs = callees} {needs = Once.Adequacy.CPU.Implements.Implements.needs implements}
      (λ tbl₀ → Once.Adequacy.ArchCorrectness.RiscV64.Sim.riscv64-sim entry-owner tbl₀ ι callees implements)
      (λ _ → refl) (λ _ → refl) (λ _ → refl) (λ _ _ → refl) (λ _ w → w)
      (λ tbl₀ → tr-at {B′ = backend riscv64} (Once.Adequacy.ArchCorrectness.RiscV64.Sim.riscv64-sim entry-owner tbl₀ ι callees implements) (Once.Adequacy.ArchCorrectness.RiscV64.Sim.riscv64-sim entry-owner tbl₀ ι callees implements) refl (arch-gp riscv64)
                  (λ tbl ir bf → Once.Adequacy.VCodeCorrect.RiscV64.File.At.file-tr entry-owner tbl₀ ι callees implements tbl ir bf (fs tbl₀ tbl ir bf) (fi tbl₀ tbl ir bf)))
      (λ tbl₀ → wf-at {B′ = backend riscv64} (Once.Adequacy.ArchCorrectness.RiscV64.Sim.riscv64-sim entry-owner tbl₀ ι callees implements) (Once.Adequacy.ArchCorrectness.RiscV64.Sim.riscv64-sim entry-owner tbl₀ ι callees implements) refl (arch-gp riscv64)
                  (λ tbl ir bf → Once.Adequacy.VCodeCorrect.RiscV64.File.At.file-wf entry-owner tbl₀ ι callees implements tbl ir bf (fs tbl₀ tbl ir bf) (fi tbl₀ tbl ir bf)))

  -- ★★ …and is what the assembler demands
  vcode-wf : Once.Adequacy.VCodeCorrect.VCodeWf riscv64 ι (Once.Adequacy.CPU.Implements.Implements.needs implements)
  vcode-wf =
    Once.Adequacy.VCodeCorrect.vcode-wf {arch = riscv64} {ι = ι} {cs = callees} {needs = Once.Adequacy.CPU.Implements.Implements.needs implements}
      (λ tbl₀ → Once.Adequacy.ArchCorrectness.RiscV64.Sim.riscv64-sim entry-owner tbl₀ ι callees implements)
      (λ _ → refl) (λ _ → refl) (λ _ → refl) (λ _ _ → refl) (λ _ w → w)
      (λ tbl₀ → tr-at {B′ = backend riscv64} (Once.Adequacy.ArchCorrectness.RiscV64.Sim.riscv64-sim entry-owner tbl₀ ι callees implements) (Once.Adequacy.ArchCorrectness.RiscV64.Sim.riscv64-sim entry-owner tbl₀ ι callees implements) refl (arch-gp riscv64)
                  (λ tbl ir bf → Once.Adequacy.VCodeCorrect.RiscV64.File.At.file-tr entry-owner tbl₀ ι callees implements tbl ir bf (fs tbl₀ tbl ir bf) (fi tbl₀ tbl ir bf)))
      (λ tbl₀ → wf-at {B′ = backend riscv64} (Once.Adequacy.ArchCorrectness.RiscV64.Sim.riscv64-sim entry-owner tbl₀ ι callees implements) (Once.Adequacy.ArchCorrectness.RiscV64.Sim.riscv64-sim entry-owner tbl₀ ι callees implements) refl (arch-gp riscv64)
                  (λ tbl ir bf → Once.Adequacy.VCodeCorrect.RiscV64.File.At.file-wf entry-owner tbl₀ ι callees implements tbl ir bf (fs tbl₀ tbl ir bf) (fi tbl₀ tbl ir bf)))
