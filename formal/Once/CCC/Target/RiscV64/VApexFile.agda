-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Target.RiscV64.VApexFile — plan 0.159 (D743 item 7, D750's
-- left-over): ★★ THE `--vcode` FILE AT RiscV64, FROM THE APEX'S RECORD.
--
-- The statement the first cata's top instantiates: at the arch's
-- simulation (`ArchCorrectness.RiscV64.Sim.riscv64-sim`, its resource bounds
-- `r`/`s`/`a`/`l`), for any bridged program `bf` and any `--vcode` apex record
-- `L` (`ApexImageV`, e.g. `ApexOfV.apexOfV` of the register lowering's
-- `ObligationsV`) at the compiler's image (`ApexImageV.imageV … (arch-gp
-- riscv64)`: `ExprImage.imageAtV (Backend.reg-ops backend) (arch-gp riscv64)
-- tl mpm`; `VArchFacts.reg-ops-eq`: `RegSigop.reg-ops`, as `VFlat` spells
-- it), and what the image owes (`Owed`: its externals miss its table), the
-- file the compiler writes for `--vcode` (`ExprImage.fileAtᵛ`, either
-- allocator mode, its externs the image's) runs with master's meaning of the
-- program on the CPU, and is what the assembler demands.
--
-- Over a variable record (D700: no concrete program here), stated in the
-- route's own spelling (`ArchSim.FS A`, `imageV`) so nothing is converted:
-- the module loads the Sim cone and the route (43 s measured, the bulk);
-- restating the image as `VFlat` spells it went over the 60 s cap. The route
-- is the slot path's (`ApexFileV`, over `Apex.Core`/`ApexFile.CoreF`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Name using (CanonicalName)
open import Data.Bool using (Bool)
open import Data.List using (List)
open import Data.Maybe using (just)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Once.Spec.Trace using (_⊑ᵗ⟨_⟩_)
open import Once.Denotation.ProgramTrace using (⟦_⟧IRᵗ)
open import Once.Denotation.Program using (IRFun; irProgram)
open import Once.IR.Semantics.Trace using (Interp; module Interp)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics)
open import Once.Adequacy.ArchCorrectness.Interface using (ArchSim; module ArchSim)
open import Once.Target.Arch using (riscv64; arch-gp)
open import Once.Target.Backend using (module Backend)
open import Once.CCC.Codegen.ImageExterns using (image-externs)
open import Once.LinCore.ApexImageV using (ApexImageV; imageV)
import Once.IR
import Once.IRTy
import Once.CCC.Codegen.AllocExpandClasses
import Once.LinCore.ExprBuild
import Once.LinCore.ExprImage
import Once.LinCore.ApexFileV
import Once.Target.RiscV64.Backend
import Once.Adequacy.ArchCorrectness.RiscV64.ResourceBounds
import Once.Adequacy.ArchCorrectness.RiscV64.Sim

module Once.CCC.Target.RiscV64.VApexFile where

module At (o : CanonicalName) (tbl₀ : List IRFun) (ι : Interp)
          (r : Once.Adequacy.ArchCorrectness.RiscV64.ResourceBounds.RegRange o ι)
          (s : Once.Adequacy.ArchCorrectness.RiscV64.ResourceBounds.SlotAddrNoWrap o ι)
          (a : Once.Adequacy.ArchCorrectness.RiscV64.ResourceBounds.AddrNoWrap o ι)
          (l : Once.Adequacy.ArchCorrectness.RiscV64.ResourceBounds.LitFits o ι)
          (tbl : List IRFun) (ir : Once.IR.IR Once.IRTy.Unit Once.IRTy.Unit)
          (bf : Once.LinCore.ExprBuild.Bridged (fs-numerics (ArchSim.FS (Once.Adequacy.ArchCorrectness.RiscV64.Sim.riscv64-sim o tbl₀ ι r s a l)))
                  (Interp.sig (FrameSemantics.fs-interp (ArchSim.FS (Once.Adequacy.ArchCorrectness.RiscV64.Sim.riscv64-sim o tbl₀ ι r s a l)))) tbl ir)
          (L : ApexImageV (Once.Adequacy.ArchCorrectness.RiscV64.Sim.riscv64-sim o tbl₀ ι r s a l) tbl ir bf
                 (imageV (Once.Adequacy.ArchCorrectness.RiscV64.Sim.riscv64-sim o tbl₀ ι r s a l) tbl ir bf (arch-gp riscv64))) where
  private
    module V = Once.LinCore.ApexFileV.NewImageV o (Once.Adequacy.ArchCorrectness.RiscV64.Sim.riscv64-sim o tbl₀ ι r s a l) tbl ir bf (arch-gp riscv64) L

  -- ★ what the image owes (`Apex.Core.Owed`: its externals miss its blocks' table)
  Owed : Set
  Owed = V.N.Owed

  -- ★★ THE STATEMENTS, as the route states them (not restated: a restated type differs from the
  -- route's by its module copies' names, and Agda then compares them by reducing `fileAtᵛ`, over
  -- the 60 s cap here, measured). At `A = riscv64-sim o tbl₀ ι r s a l`, `FS = ArchSim.FS A`
  -- (`= FrameInstantiation.riscv64-frame-semantics ι`), `im = imageV A tbl ir bf (arch-gp riscv64)`
  -- (`= ExprImage.imageAtV (fs-numerics FS) (Backend.reg-ops backend) (arch-gp riscv64) tl mpm`):
  --
  --   file-tr al inl ex : Owed → ArchSim.run-file A (ExprImage.fileAtᵛ (fs-numerics FS) backend al inl tl mpm im ex)
  --                              ⊑ᵗ⟨ _≡_ ⟩ ⟦ just (irProgram tbl ir) ⟧IRᵗ (fs-numerics FS) (FrameSemantics.fs-interp FS)
  --   file-wf al inl    : Backend.AsmWF backend (ExprImage.fileAtᵛ (fs-numerics FS) backend al inl tl mpm im (image-externs im))
  --
  -- (`Emit.fileOfᵛ` is `fileAtᵛ … im (image-externs im)`; `VApexOfV.file-eqᵛ`.)

  -- ★★ the compiler's `--vcode` file runs with master's meaning of the program on the CPU…
  file-tr = V.file-atᵛ

  -- ★★ …and is what the assembler demands
  file-wf = V.file-wf-atᵛ
