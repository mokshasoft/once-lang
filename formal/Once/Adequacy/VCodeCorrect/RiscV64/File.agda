-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.VCodeCorrect.RiscV64.File (was `CCC.Target.RiscV64.VCode.Top`, D759; was
-- `Target.RiscV64.VTop`, T4b) — plan 0.159 (D750): ★★ THE FIRST CATA'S
-- `--vcode` FILE ON RiscV64: `LinCore.VCode.Top.File` at the arch's simulation
-- (`ArchCorrectness.RiscV64.Sim.riscv64-sim`), the compiler's register count
-- (`arch-gp riscv64`), the arch's register facts (`VCode.TopLink`) and its
-- table's soundness (`ExtMissArch.bes`, D752).
--
-- `file-tr al inl ex`: the compiler's `--vcode` file
-- (`Compile.ImageAndFile.fileAtᵛ … (imageV …) ex`, either allocator mode) runs on the
-- CPU with master's meaning of the program; `file-wf al inl`: it is what
-- the assembler demands. Nothing else is open.
--
-- Its statement is over the program's sources (`Bridge.Program.Build.Bridged`),
-- so it composes the front end with the back end and sits in the top layer,
-- beside its root `Adequacy.VCodeCorrect.RiscV64` (D759, plan 0.154 D2); the
-- arch's back-end facts it composes (`VCode.TopLink`, `ExtMissArch`) stay in
-- `CCC.Target.RiscV64`, which imports no front-end module (`make layer-gate`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Name using (CanonicalName)
open import Data.List.Base using (List)
open import Once.IR.Semantics.Trace using (Interp; module Interp)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; module FrameSemantics)
open import Once.Adequacy.ArchCorrectness.Interface using (ArchSim; module ArchSim)
open import Once.Denotation.Program using (IRFun)
open import Once.Target.Arch using (riscv64; arch-gp)
import Once.IR
import Once.IRTy
import Once.LinCore.Bridge.Program.Build
import Once.LinCore.VCode.Top.File
import Once.CCC.Target.RiscV64.VCode.TopLink
import Once.CCC.Target.RiscV64.ExtMissArch
import Once.Adequacy.ArchCorrectness.RiscV64.ResourceBounds
import Once.Adequacy.ArchCorrectness.RiscV64.Sim

module Once.Adequacy.VCodeCorrect.RiscV64.File where

import Once.Adequacy.CPU.RiscV64.ABIMachine
import Once.Adequacy.CPU.Implements

module At (o : CanonicalName) (tbl₀ : List IRFun) (ι : Interp)
          (callees : Once.Adequacy.CPU.RiscV64.ABIMachine.Callees) (implements : Once.Adequacy.CPU.Implements.Implements ι callees)
          (r : Once.Adequacy.ArchCorrectness.RiscV64.ResourceBounds.RegRange o ι)
          (s : Once.Adequacy.ArchCorrectness.RiscV64.ResourceBounds.SlotAddrNoWrap o ι)
          (l : Once.Adequacy.ArchCorrectness.RiscV64.ResourceBounds.LitFits o ι)
          (tbl : List IRFun) (ir : Once.IR.IR Once.IRTy.Unit Once.IRTy.Unit)
          (bf : Once.LinCore.Bridge.Program.Build.Bridged (fs-numerics (ArchSim.FS (Once.Adequacy.ArchCorrectness.RiscV64.Sim.riscv64-sim o tbl₀ ι callees implements r s l)))
                  (Interp.sig (FrameSemantics.fs-interp (ArchSim.FS (Once.Adequacy.ArchCorrectness.RiscV64.Sim.riscv64-sim o tbl₀ ι callees implements r s l)))) tbl ir) where

  -- ★★ the compiler's `--vcode` file (`Emit.fileOfᵛ`, at the image's externs `ex`), either allocator mode,
  -- runs on the CPU with master's meaning of the program (`VTop.FileTr`)…
  file-tr : Once.LinCore.VCode.Top.File.FileTr (Once.Adequacy.ArchCorrectness.RiscV64.Sim.riscv64-sim o tbl₀ ι callees implements r s l) tbl ir bf (arch-gp riscv64)
  file-tr = Once.LinCore.VCode.Top.File.file-tr (Once.Adequacy.ArchCorrectness.RiscV64.Sim.riscv64-sim o tbl₀ ι callees implements r s l) tbl ir bf (arch-gp riscv64)
              (Once.CCC.Target.RiscV64.VCode.TopLink.At.rsig o tbl₀ ι callees implements r s l) (Once.CCC.Target.RiscV64.VCode.TopLink.At.I o tbl₀ ι callees implements r s l) (Once.CCC.Target.RiscV64.VCode.TopLink.At.kg o tbl₀ ι callees implements r s l)
              (Once.CCC.Target.RiscV64.ExtMissArch.At.bes o tbl₀ ι callees implements r s l)

  -- ★★ …and is what the assembler demands (`VTop.FileWf`)
  file-wf : Once.LinCore.VCode.Top.File.FileWf (Once.Adequacy.ArchCorrectness.RiscV64.Sim.riscv64-sim o tbl₀ ι callees implements r s l) tbl ir bf (arch-gp riscv64)
  file-wf = Once.LinCore.VCode.Top.File.file-wf (Once.Adequacy.ArchCorrectness.RiscV64.Sim.riscv64-sim o tbl₀ ι callees implements r s l) tbl ir bf (arch-gp riscv64)
              (Once.CCC.Target.RiscV64.VCode.TopLink.At.rsig o tbl₀ ι callees implements r s l) (Once.CCC.Target.RiscV64.VCode.TopLink.At.I o tbl₀ ι callees implements r s l) (Once.CCC.Target.RiscV64.VCode.TopLink.At.kg o tbl₀ ι callees implements r s l)
