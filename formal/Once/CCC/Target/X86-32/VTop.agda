-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Target.X86-32.VTop — plan 0.159 (D750): ★★ THE FIRST CATA'S
-- `--vcode` FILE ON X86-32: `LinCore.VTop` at the arch's simulation
-- (`ArchCorrectness.X86-32.Sim.x86-32-sim`), the compiler's register count
-- (`arch-gp x86-32`), the arch's register facts (`VTopLink`) and its
-- table's soundness (`ExtMissArch.bes`, D752).
--
-- `file-tr al inl ex en`: in a world whose signatures declare lexer names
-- (`en : ExtNames (Interp.sig ι)`, D752), the compiler's `--vcode` file
-- (`ExprImage.fileAtᵛ … (imageV …) ex`, either allocator mode) runs on the
-- CPU with master's meaning of the program; `file-wf al inl`: it is what
-- the assembler demands. Nothing else is open.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Name using (CanonicalName)
open import Data.List using (List)
open import Once.IR.Semantics.Trace using (Interp; module Interp)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; module FrameSemantics)
open import Once.Adequacy.ArchCorrectness.Interface using (ArchSim; module ArchSim)
open import Once.Denotation.Program using (IRFun)
open import Once.Target.Arch using (x86-32; arch-gp)
import Once.IR
import Once.IRTy
import Once.LinCore.ExprBuild
import Once.LinCore.VTop
import Once.CCC.Target.X86-32.VTopLink
import Once.CCC.Target.X86-32.ExtMissArch
import Once.Adequacy.ArchCorrectness.X86-32.ResourceBounds
import Once.Adequacy.ArchCorrectness.X86-32.Sim

module Once.CCC.Target.X86-32.VTop where

module At (o : CanonicalName) (tbl₀ : List IRFun) (ι : Interp)
          (r : Once.Adequacy.ArchCorrectness.X86-32.ResourceBounds.RegRange o ι)
          (a : Once.Adequacy.ArchCorrectness.X86-32.ResourceBounds.AddrNoWrap o ι)
          (l : Once.Adequacy.ArchCorrectness.X86-32.ResourceBounds.LitFits o ι)
          (tbl : List IRFun) (ir : Once.IR.IR Once.IRTy.Unit Once.IRTy.Unit)
          (bf : Once.LinCore.ExprBuild.Bridged (fs-numerics (ArchSim.FS (Once.Adequacy.ArchCorrectness.X86-32.Sim.x86-32-sim o tbl₀ ι r a l)))
                  (Interp.sig (FrameSemantics.fs-interp (ArchSim.FS (Once.Adequacy.ArchCorrectness.X86-32.Sim.x86-32-sim o tbl₀ ι r a l)))) tbl ir) where

  -- ★★ the compiler's `--vcode` file (`Emit.fileOfᵛ`, at the image's externs `ex`), either allocator mode,
  -- runs on the CPU with master's meaning of the program (`VTop.FileTr`), given the world's name
  -- premise (`ExtNames`)…
  file-tr : Once.LinCore.VTop.FileTr (Once.Adequacy.ArchCorrectness.X86-32.Sim.x86-32-sim o tbl₀ ι r a l) tbl ir bf (arch-gp x86-32)
  file-tr = Once.LinCore.VTop.file-tr (Once.Adequacy.ArchCorrectness.X86-32.Sim.x86-32-sim o tbl₀ ι r a l) tbl ir bf (arch-gp x86-32)
              (Once.CCC.Target.X86-32.VTopLink.At.rsig o tbl₀ ι r a l) (Once.CCC.Target.X86-32.VTopLink.At.I o tbl₀ ι r a l) (Once.CCC.Target.X86-32.VTopLink.At.kg o tbl₀ ι r a l)
              (Once.CCC.Target.X86-32.ExtMissArch.At.bes o tbl₀ ι r a l)

  -- ★★ …and is what the assembler demands (`VTop.FileWf`)
  file-wf : Once.LinCore.VTop.FileWf (Once.Adequacy.ArchCorrectness.X86-32.Sim.x86-32-sim o tbl₀ ι r a l) tbl ir bf (arch-gp x86-32)
  file-wf = Once.LinCore.VTop.file-wf (Once.Adequacy.ArchCorrectness.X86-32.Sim.x86-32-sim o tbl₀ ι r a l) tbl ir bf (arch-gp x86-32)
              (Once.CCC.Target.X86-32.VTopLink.At.rsig o tbl₀ ι r a l) (Once.CCC.Target.X86-32.VTopLink.At.I o tbl₀ ι r a l) (Once.CCC.Target.X86-32.VTopLink.At.kg o tbl₀ ι r a l)
