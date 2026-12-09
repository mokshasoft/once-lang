-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Target.RiscV64.VTopLink — plan 0.159 (D750's left-over): ★ THE
-- ARCH'S SIMULATION MEETS THE REGISTER PATH, BY DEFINITION.
--
-- At `A = ArchCorrectness.RiscV64.Sim.riscv64-sim o tbl₀ ι r s a l`:
--   * the arch's register facts (`VRSig.rsig-riscv64`, `VInst.inst-riscv64`,
--     `VInst.kg-riscv64`, stated at `rv64-frame-semantics ι` and
--     `RegSigop.reg-ops`) ARE the ones `VTopFlat` asks at `ArchSim.FS A`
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
-- `VTopFlat` states the flat theorem at `ArchSim.FS A` and `Backend.reg-ops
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
import Once.LinCore.Core
import Once.LinCore.CoreOpt
import Once.LinCore.EmitRegEx
import Once.Target.RiscV64.Backend
import Once.CCC.Target.RiscV64.VRSig
import Once.CCC.Target.RiscV64.VInst
import Once.Adequacy.ArchCorrectness.RiscV64.ResourceBounds
import Once.Adequacy.ArchCorrectness.RiscV64.Sim

module Once.CCC.Target.RiscV64.VTopLink where

module At (o : CanonicalName) (tbl₀ : List IRFun) (ι : Interp)
          (r : Once.Adequacy.ArchCorrectness.RiscV64.ResourceBounds.RegRange o ι)
          (s : Once.Adequacy.ArchCorrectness.RiscV64.ResourceBounds.SlotAddrNoWrap o ι)
          (a : Once.Adequacy.ArchCorrectness.RiscV64.ResourceBounds.AddrNoWrap o ι)
          (l : Once.Adequacy.ArchCorrectness.RiscV64.ResourceBounds.LitFits o ι) where

  -- ★ the arch's register facts, at the simulation's machine and the backend's register SigOps
  rsig : ∀ (σ : Once.LinCore.Core.Sig (fs-numerics (ArchSim.FS (Once.Adequacy.ArchCorrectness.RiscV64.Sim.riscv64-sim o tbl₀ ι r s a l))))
       → Once.LinCore.CoreOpt.isAdd (fs-numerics (ArchSim.FS (Once.Adequacy.ArchCorrectness.RiscV64.Sim.riscv64-sim o tbl₀ ι r s a l))) σ ≡ true
       → FrameSemantics.fs-rsig (ArchSim.FS (Once.Adequacy.ArchCorrectness.RiscV64.Sim.riscv64-sim o tbl₀ ι r s a l)) (Once.LinCore.Core.Sig.info σ) ≡ true
  rsig = Once.CCC.Target.RiscV64.VRSig.rsig-riscv64 ι

  I : Once.LinCore.EmitRegEx.Inst (fs-numerics (ArchSim.FS (Once.Adequacy.ArchCorrectness.RiscV64.Sim.riscv64-sim o tbl₀ ι r s a l)))
        {ArchSim.FS (Once.Adequacy.ArchCorrectness.RiscV64.Sim.riscv64-sim o tbl₀ ι r s a l)} (Backend.reg-ops Once.Target.RiscV64.Backend.backend)
  I = Once.CCC.Target.RiscV64.VInst.inst-riscv64 ι

  kg : arch-gp riscv64 ≤ FrameSemantics.fs-gp (ArchSim.FS (Once.Adequacy.ArchCorrectness.RiscV64.Sim.riscv64-sim o tbl₀ ι r s a l))
  kg = Once.CCC.Target.RiscV64.VInst.kg-riscv64 ι

  -- ★ the simulation's start is `VFlat`'s, at the sim's entry
  start≡ : ArchSim.start (Once.Adequacy.ArchCorrectness.RiscV64.Sim.riscv64-sim o tbl₀ ι r s a l)
         ≡ start-at (rv64-frame-semantics ι) (ArchSim.entry-frame (Once.Adequacy.ArchCorrectness.RiscV64.Sim.riscv64-sim o tbl₀ ι r s a l))
                    (ArchSim.entry-regs (Once.Adequacy.ArchCorrectness.RiscV64.Sim.riscv64-sim o tbl₀ ι r s a l))
  start≡ = refl
