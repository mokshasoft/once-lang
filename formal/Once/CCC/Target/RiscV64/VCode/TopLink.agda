-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Target.RiscV64.VCode.TopLink (was `Target.RiscV64.VTopLink`, T4b) — plan 0.159 (D750's left-over): ★ THE
-- ARCH'S SIMULATION MEETS THE REGISTER PATH, BY DEFINITION.
--
-- At `A = ArchCorrectness.RiscV64.Sim.riscv64-sim o tbl₀ ι r`:
--   * the arch's register facts (`VCode.RegisterAdd.rsig-riscv64`, `VCode.Instantiation.inst-riscv64`,
--     `VCode.Instantiation.kg-riscv64`, stated at `rv64-frame-semantics ι` and
--     `RegSigop.reg-ops`) ARE the ones `VCode.Top.Flat` asks at `ArchSim.FS A`
--     and `Backend.reg-ops backend`;
--   * the simulation's start (`ArchSim.start A`) IS `VFlat`'s `start-at`
--     at the sim's entry;
-- each by the definition. Loads the Sim cone and the register facts only
-- (not the lowering's).
--
-- Not here, measured (D700): the image link `ApexImageV.imageV A … ≡
-- ExprImage.imageAtV (fs-numerics (rv64-frame-semantics ι))
-- RegSigop.reg-ops …` by `refl` is true by definition but killed at 60 s
-- even over a variable bridge (the two spellings of the numerics and the
-- register SigOps are compared by reducing `imageAtV`). It is not needed:
-- `VCode.Top.Flat` states the flat theorem at `ArchSim.FS A` and `Backend.reg-ops
-- B` (the route's spelling) from these three facts, so `VFlat`'s spelling
-- is never met.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Name using (CanonicalName)
open import Data.Nat.Base using (_≤_)
open import Data.List.Base using (List)
open import Data.Bool.Base using (true)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Once.IR.Semantics.Trace using (Interp; module Interp)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; module FrameSemantics)
open import Once.CCC.Target.RiscV64.FrameInstantiation using (rv64-frame-semantics)
open import Once.Adequacy.ArchCorrectness.Interface using (ArchSim; module ArchSim; start-at)
open import Once.Denotation.Program using (IRFun)
open import Once.Target.Arch using (riscv64; arch-gp)
open import Once.Target.Backend using (module Backend)
import Once.LinCore.Core.Syntax
import Once.LinCore.CoreOpt.Recognise.Table
import Once.LinCore.VCode.Emit.RegisterResidue
import Once.Target.RiscV64.Backend
import Once.CCC.Target.RiscV64.VCode.RegisterAdd
import Once.CCC.Target.RiscV64.VCode.Instantiation
import Once.Adequacy.ArchCorrectness.RiscV64.ResourceBounds
import Once.Adequacy.ArchCorrectness.RiscV64.Sim

import Data.Nat.Base
import Once.Target.ABI.Window
module Once.CCC.Target.RiscV64.VCode.TopLink where

import Once.Adequacy.CPU.RiscV64.ABIMachine
import Once.Adequacy.CPU.Implements

module At (o : CanonicalName) (tbl₀ : List IRFun) (ι : Interp)
          (callees : Once.Adequacy.CPU.RiscV64.ABIMachine.Callees) (implements : Once.Adequacy.CPU.Implements.Implements ι callees) where

  -- the rooms the image's checks run at (D797: the sim's, `RiscV64.Entry.rooms`)
  rooms : CanonicalName → Data.Nat.Base.ℕ
  rooms = Once.Target.ABI.Window.rooms-of riscv64 (Once.Adequacy.CPU.Implements.Implements.needs implements)

  -- ★ the arch's register facts, at the simulation's machine and the backend's register SigOps
  rsig : ∀ e (σ : Once.LinCore.Core.Syntax.Sig (fs-numerics (ArchSim.FS (Once.Adequacy.ArchCorrectness.RiscV64.Sim.riscv64-sim o tbl₀ ι callees implements))))
       → Once.LinCore.CoreOpt.Recognise.Table.isOp (fs-numerics (ArchSim.FS (Once.Adequacy.ArchCorrectness.RiscV64.Sim.riscv64-sim o tbl₀ ι callees implements))) e σ ≡ true
       → ∀ ls → FrameSemantics.fs-rsig (ArchSim.FS (Once.Adequacy.ArchCorrectness.RiscV64.Sim.riscv64-sim o tbl₀ ι callees implements)) (Once.LinCore.Core.Syntax.Sig.info σ) ls ≡ true
  rsig = Once.CCC.Target.RiscV64.VCode.RegisterAdd.rsig-riscv64 ι rooms

  I : Once.LinCore.VCode.Emit.RegisterResidue.Inst (fs-numerics (ArchSim.FS (Once.Adequacy.ArchCorrectness.RiscV64.Sim.riscv64-sim o tbl₀ ι callees implements)))
        {ArchSim.FS (Once.Adequacy.ArchCorrectness.RiscV64.Sim.riscv64-sim o tbl₀ ι callees implements)} (Backend.reg-ops Once.Target.RiscV64.Backend.backend)
  I = Once.CCC.Target.RiscV64.VCode.Instantiation.inst-riscv64 ι rooms

  kg : arch-gp riscv64 ≤ FrameSemantics.fs-gp (ArchSim.FS (Once.Adequacy.ArchCorrectness.RiscV64.Sim.riscv64-sim o tbl₀ ι callees implements))
  kg = Once.CCC.Target.RiscV64.VCode.Instantiation.kg-riscv64 ι rooms

  -- ★ the simulation's start is `VFlat`'s, at the sim's entry
  start≡ : ArchSim.start (Once.Adequacy.ArchCorrectness.RiscV64.Sim.riscv64-sim o tbl₀ ι callees implements)
         ≡ start-at (rv64-frame-semantics ι rooms) (ArchSim.entry-frame (Once.Adequacy.ArchCorrectness.RiscV64.Sim.riscv64-sim o tbl₀ ι callees implements))
                    (ArchSim.entry-regs (Once.Adequacy.ArchCorrectness.RiscV64.Sim.riscv64-sim o tbl₀ ι callees implements))
  start≡ = refl
