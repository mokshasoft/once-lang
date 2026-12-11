-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Target.X86-32.VCode.TopLink (was `Target.X86-32.VTopLink`, T4b) — plan 0.159 (D750's left-over): ★ THE
-- ARCH'S SIMULATION MEETS THE REGISTER PATH, BY DEFINITION.
--
-- At `A = ArchCorrectness.X86-32.Sim.x86-32-sim o tbl₀ ι r l`:
--   * the arch's register facts (`VCode.RegisterAdd.rsig-x86-32`, `VCode.Instantiation.inst-x86-32`,
--     `VCode.Instantiation.kg-x86-32`, stated at `x86-32-frame-semantics ι` and
--     `RegSigop.reg-ops`) ARE the ones `VCode.Top.Flat` asks at `ArchSim.FS A`
--     and `Backend.reg-ops backend`;
--   * the simulation's start (`ArchSim.start A`) IS `VFlat`'s `start-at`
--     at the sim's entry;
-- each by the definition. Loads the Sim cone and the register facts only
-- (not the lowering's).
--
-- Not here, measured (D700): the image link `ApexImageV.imageV A … ≡
-- ExprImage.imageAtV (fs-numerics (x86-32-frame-semantics ι))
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
open import Once.CCC.Target.X86-32.FrameInstantiation using (x86-32-frame-semantics)
open import Once.Adequacy.ArchCorrectness.Interface using (ArchSim; module ArchSim; start-at)
open import Once.Denotation.Program using (IRFun)
open import Once.Target.Arch using (x86-32; arch-gp)
open import Once.Target.Backend using (module Backend)
import Once.LinCore.Core.Syntax
import Once.LinCore.CoreOpt.Rewrite
import Once.LinCore.VCode.Emit.RegisterResidue
import Once.Target.X86-32.Backend
import Once.CCC.Target.X86-32.VCode.RegisterAdd
import Once.CCC.Target.X86-32.VCode.Instantiation
import Once.Adequacy.ArchCorrectness.X86-32.ResourceBounds
import Once.Adequacy.ArchCorrectness.X86-32.Sim

module Once.CCC.Target.X86-32.VCode.TopLink where

import Once.Adequacy.CPU.X86-32.ABIMachine
import Once.Adequacy.CPU.Implements

module At (o : CanonicalName) (tbl₀ : List IRFun) (ι : Interp)
          (callees : Once.Adequacy.CPU.X86-32.ABIMachine.Callees) (implements : Once.Adequacy.CPU.Implements.Implements ι callees)
          (r : Once.Adequacy.ArchCorrectness.X86-32.ResourceBounds.RegRange o ι)
          (l : Once.Adequacy.ArchCorrectness.X86-32.ResourceBounds.LitFits o ι) where

  -- ★ the arch's register facts, at the simulation's machine and the backend's register SigOps
  rsig : ∀ (s : Once.LinCore.Core.Syntax.Sig (fs-numerics (ArchSim.FS (Once.Adequacy.ArchCorrectness.X86-32.Sim.x86-32-sim o tbl₀ ι callees implements r l))))
       → Once.LinCore.CoreOpt.Rewrite.isAdd (fs-numerics (ArchSim.FS (Once.Adequacy.ArchCorrectness.X86-32.Sim.x86-32-sim o tbl₀ ι callees implements r l))) s ≡ true
       → FrameSemantics.fs-rsig (ArchSim.FS (Once.Adequacy.ArchCorrectness.X86-32.Sim.x86-32-sim o tbl₀ ι callees implements r l)) (Once.LinCore.Core.Syntax.Sig.info s) ≡ true
  rsig = Once.CCC.Target.X86-32.VCode.RegisterAdd.rsig-x86-32 ι

  I : Once.LinCore.VCode.Emit.RegisterResidue.Inst (fs-numerics (ArchSim.FS (Once.Adequacy.ArchCorrectness.X86-32.Sim.x86-32-sim o tbl₀ ι callees implements r l)))
        {ArchSim.FS (Once.Adequacy.ArchCorrectness.X86-32.Sim.x86-32-sim o tbl₀ ι callees implements r l)} (Backend.reg-ops Once.Target.X86-32.Backend.backend)
  I = Once.CCC.Target.X86-32.VCode.Instantiation.inst-x86-32 ι

  kg : arch-gp x86-32 ≤ FrameSemantics.fs-gp (ArchSim.FS (Once.Adequacy.ArchCorrectness.X86-32.Sim.x86-32-sim o tbl₀ ι callees implements r l))
  kg = Once.CCC.Target.X86-32.VCode.Instantiation.kg-x86-32 ι

  -- ★ the simulation's start is `VFlat`'s, at the sim's entry
  start≡ : ArchSim.start (Once.Adequacy.ArchCorrectness.X86-32.Sim.x86-32-sim o tbl₀ ι callees implements r l)
         ≡ start-at (x86-32-frame-semantics ι) (ArchSim.entry-frame (Once.Adequacy.ArchCorrectness.X86-32.Sim.x86-32-sim o tbl₀ ι callees implements r l))
                    (ArchSim.entry-regs (Once.Adequacy.ArchCorrectness.X86-32.Sim.x86-32-sim o tbl₀ ι callees implements r l))
  start≡ = refl
