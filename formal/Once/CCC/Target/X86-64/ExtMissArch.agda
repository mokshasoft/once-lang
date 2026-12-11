-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Target.X86-64.ExtMissArch — plan 0.159 (D752): ★ THE ARCH'S
-- SIMULATION READS ONLY ITS TABLE'S KEYS (`ExtMissG.BlockEnvSound`), from
-- `CPU.X86-64.block-env-sound`. With `VExtMiss.ext-missV`, the `--vcode`
-- image's `ExtMissV` at this arch; with `SlotExtMiss.ext-miss-slot`, the
-- slot image's (`CoreOwed`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Name using (CanonicalName)
open import Data.List using (List)
import Data.List.Relation.Unary.Any
open import Data.Product.Base using (proj₁)
open import Once.IR.Semantics.Trace using (Interp)
open import Once.Denotation.Program using (IRFun)
open import Once.LinCore.Apex.ExternalMiss using (BlockEnvSound)
import Once.Adequacy.CPU.X86-64
import Once.Adequacy.ArchCorrectness.X86-64.ResourceBounds
import Once.Adequacy.ArchCorrectness.X86-64.Sim

module Once.CCC.Target.X86-64.ExtMissArch where

import Once.Adequacy.CPU.X86-64.ABIMachine
import Once.Adequacy.CPU.Implements

module At (o : CanonicalName) (tbl₀ : List IRFun) (ι : Interp)
          (callees : Once.Adequacy.CPU.X86-64.ABIMachine.Callees) (implements : Once.Adequacy.CPU.Implements.Implements ι callees)
          (r : Once.Adequacy.ArchCorrectness.X86-64.ResourceBounds.RegRange o ι)
          (l : Once.Adequacy.ArchCorrectness.X86-64.ResourceBounds.LitFits o ι) where

  -- ★ what the simulation's table finds is under a key
  bes : BlockEnvSound (Once.Adequacy.ArchCorrectness.X86-64.Sim.x86-64-sim o tbl₀ ι callees implements r l)
  bes tb str eq = Data.List.Relation.Unary.Any.map proj₁ (Once.Adequacy.CPU.X86-64.block-env-sound tb str eq)
