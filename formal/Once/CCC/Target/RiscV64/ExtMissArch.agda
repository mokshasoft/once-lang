-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Target.RiscV64.ExtMissArch — plan 0.159 (D752): ★ THE ARCH'S
-- SIMULATION READS ONLY ITS TABLE'S KEYS (`ExtMissG.BlockEnvSound`), from
-- `CPU.RiscV64.block-env-sound`; and its world's signatures are `ι`'s, by
-- the definition. With `VExtMiss.ext-missV`, the `--vcode` image's
-- `ExtMissV` at this arch from `ExtNames (Interp.sig ι)`.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Name using (CanonicalName)
open import Data.List using (List)
import Data.List.Relation.Unary.Any
open import Data.Product using (proj₁)
open import Once.IR.Semantics.Trace using (Interp; module Interp)
open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics)
open import Once.Adequacy.ArchCorrectness.Interface using (ArchSim; module ArchSim)
open import Once.Denotation.Program using (IRFun)
open import Once.LinCore.ExtNames using (ExtNames)
open import Once.LinCore.ExtMissG using (BlockEnvSound)
import Once.Adequacy.CPU.RiscV64
import Once.Adequacy.ArchCorrectness.RiscV64.ResourceBounds
import Once.Adequacy.ArchCorrectness.RiscV64.Sim

module Once.CCC.Target.RiscV64.ExtMissArch where

module At (o : CanonicalName) (tbl₀ : List IRFun) (ι : Interp)
          (r : Once.Adequacy.ArchCorrectness.RiscV64.ResourceBounds.RegRange o ι)
          (s : Once.Adequacy.ArchCorrectness.RiscV64.ResourceBounds.SlotAddrNoWrap o ι)
          (a : Once.Adequacy.ArchCorrectness.RiscV64.ResourceBounds.AddrNoWrap o ι)
          (l : Once.Adequacy.ArchCorrectness.RiscV64.ResourceBounds.LitFits o ι) where

  -- ★ what the simulation's table finds is under a key
  bes : BlockEnvSound (Once.Adequacy.ArchCorrectness.RiscV64.Sim.riscv64-sim o tbl₀ ι r s a l)
  bes tb str eq = Data.List.Relation.Unary.Any.map proj₁ (Once.Adequacy.CPU.RiscV64.block-env-sound tb str eq)

  -- ★ the simulation's world's signatures are `ι`'s
  names : ExtNames (Interp.sig ι) → ExtNames (Interp.sig (FrameSemantics.fs-interp (ArchSim.FS (Once.Adequacy.ArchCorrectness.RiscV64.Sim.riscv64-sim o tbl₀ ι r s a l))))
  names h = h
