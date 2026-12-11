-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.VCodeCorrect.X86-32.File (was `CCC.Target.X86-32.VCode.Top`, D759; was
-- `Target.X86-32.VTop`, T4b) — plan 0.159 (D750): ★★ THE FIRST CATA'S
-- `--vcode` FILE ON X86-32: `LinCore.VCode.Top.File` at the arch's simulation
-- (`ArchCorrectness.X86-32.Sim.x86-32-sim`), the compiler's register count
-- (`arch-gp x86-32`), the arch's register facts (`VCode.TopLink`) and its
-- table's soundness (`ExtMissArch.bes`, D752).
--
-- `file-tr al inl ex`: the compiler's `--vcode` file
-- (`Compile.ImageAndFile.fileAtᵛ … (imageV …) ex`, either allocator mode) runs on the
-- CPU with master's meaning of the program; `file-wf al inl`: it is what
-- the assembler demands. Nothing else is open.
--
-- Its statement is over the program's sources (`Bridge.Program.Build.Bridged`),
-- so it composes the front end with the back end and sits in the top layer,
-- beside its root `Adequacy.VCodeCorrect.X86-32` (D759, plan 0.154 D2); the
-- arch's back-end facts it composes (`VCode.TopLink`, `ExtMissArch`) stay in
-- `CCC.Target.X86-32`, which imports no front-end module (`make layer-gate`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Name using (CanonicalName)
open import Data.List.Base using (List)
open import Once.IR.Semantics.Trace using (Interp; module Interp)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; module FrameSemantics)
open import Once.Adequacy.ArchCorrectness.Interface using (ArchSim; module ArchSim)
open import Once.Denotation.Program using (IRFun)
open import Once.Target.Arch using (x86-32; arch-gp)
import Once.IR
import Once.IRTy
import Once.LinCore.Bridge.Program.Build
import Once.LinCore.VCode.Top.File
import Once.CCC.Target.X86-32.VCode.TopLink
import Once.CCC.Target.X86-32.ExtMissArch
import Once.Adequacy.ArchCorrectness.X86-32.ResourceBounds
import Once.Adequacy.ArchCorrectness.X86-32.Sim

module Once.Adequacy.VCodeCorrect.X86-32.File where

import Once.Adequacy.CPU.X86-32.ABIMachine
import Once.Adequacy.CPU.Implements

module At (o : CanonicalName) (tbl₀ : List IRFun) (ι : Interp)
          (callees : Once.Adequacy.CPU.X86-32.ABIMachine.Callees) (implements : Once.Adequacy.CPU.Implements.Implements ι callees)
          (r : Once.Adequacy.ArchCorrectness.X86-32.ResourceBounds.RegRange o ι)
          (l : Once.Adequacy.ArchCorrectness.X86-32.ResourceBounds.LitFits o ι)
          (tbl : List IRFun) (ir : Once.IR.IR Once.IRTy.Unit Once.IRTy.Unit)
          (bf : Once.LinCore.Bridge.Program.Build.Bridged (fs-numerics (ArchSim.FS (Once.Adequacy.ArchCorrectness.X86-32.Sim.x86-32-sim o tbl₀ ι callees implements r l)))
                  (Interp.sig (FrameSemantics.fs-interp (ArchSim.FS (Once.Adequacy.ArchCorrectness.X86-32.Sim.x86-32-sim o tbl₀ ι callees implements r l)))) tbl ir) where

  -- ★★ the compiler's `--vcode` file (`Emit.fileOfᵛ`, at the image's externs `ex`), either allocator mode,
  -- runs on the CPU with master's meaning of the program (`VTop.FileTr`)…
  file-tr : Once.LinCore.VCode.Top.File.FileTr (Once.Adequacy.ArchCorrectness.X86-32.Sim.x86-32-sim o tbl₀ ι callees implements r l) tbl ir bf (arch-gp x86-32)
  file-tr = Once.LinCore.VCode.Top.File.file-tr (Once.Adequacy.ArchCorrectness.X86-32.Sim.x86-32-sim o tbl₀ ι callees implements r l) tbl ir bf (arch-gp x86-32)
              (Once.CCC.Target.X86-32.VCode.TopLink.At.rsig o tbl₀ ι callees implements r l) (Once.CCC.Target.X86-32.VCode.TopLink.At.I o tbl₀ ι callees implements r l) (Once.CCC.Target.X86-32.VCode.TopLink.At.kg o tbl₀ ι callees implements r l)
              (Once.CCC.Target.X86-32.ExtMissArch.At.bes o tbl₀ ι callees implements r l)

  -- ★★ …and is what the assembler demands (`VTop.FileWf`)
  file-wf : Once.LinCore.VCode.Top.File.FileWf (Once.Adequacy.ArchCorrectness.X86-32.Sim.x86-32-sim o tbl₀ ι callees implements r l) tbl ir bf (arch-gp x86-32)
  file-wf = Once.LinCore.VCode.Top.File.file-wf (Once.Adequacy.ArchCorrectness.X86-32.Sim.x86-32-sim o tbl₀ ι callees implements r l) tbl ir bf (arch-gp x86-32)
              (Once.CCC.Target.X86-32.VCode.TopLink.At.rsig o tbl₀ ι callees implements r l) (Once.CCC.Target.X86-32.VCode.TopLink.At.I o tbl₀ ι callees implements r l) (Once.CCC.Target.X86-32.VCode.TopLink.At.kg o tbl₀ ι callees implements r l)
