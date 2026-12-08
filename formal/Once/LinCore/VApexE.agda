-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VApexE — plan 0.159 (D743 items 2, 3): ★ THE EMISSION'S
-- IMAGE FACTS AT THE APEX INSTANCE. `EmitStepSim.Steps.ImageFacts` applied
-- at the instance (`VApexI.I`'s `fr` and `Pv`, at `VApexFacts.At.image₀`),
-- its image the emission of main and `Pv` (left to unification), with the
-- proved small facts: `lc` (`VApexFacts.lc`), `nu`, `frq`
-- (`VApexFacts.At`). Still premises: the arch's instantiation `I` and
-- register count `kg` (`Target.<arch>.VInst`), and the checker's results
-- `pv` for the program (D743 item 4).
--
-- `IF` is `ImageFacts` at all of them but `pv` (its last parameter):
-- `IF.stepSimR pv` is the step simulation over the instance's program, its
-- per-state residue at reached states (item 6) and its start (item 5)
-- still asked. The image is left to unification (`img = refl`, D700: it is
-- `ImageFacts`' own spelling of `progC mainV Pv`, never compared with
-- another).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _≤_)
open import Relation.Binary.PropositionalEquality using (refl)
open import Once.LinCore.Flat using (Base)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi)
open import Once.CCC.Machine.SMCore

module Once.LinCore.VApexE (Mach : FrameSemantics) (bw : Base → ℕ) where

open import Once.LinCore.Core (fs-numerics Mach) using (One; Defs; LTm)
open import Once.LinCore.Keys (fs-numerics Mach) bw using (univ)
open import Once.LinCore.VLower (fs-numerics Mach) bw using (module ProgramV)
open import Once.LinCore.MachineLit Mach bw using (ldConst)
import Once.LinCore.EmitRegEx
import Once.LinCore.EmitStepSim
import Once.LinCore.EmitStepSimI
import Once.LinCore.VApexI
import Once.LinCore.VApexFacts

module E {Γ} (ds : Defs Γ) (f : LTm Γ One One) (k : ℕ) (ro : RegOps)
         (entry-frame : FrameSemantics.Frame Mach) (entry-regs : Registers Mach)
         -- the arch's (`Target.<arch>.VInst`)
         (I : Once.LinCore.EmitRegEx.Inst (fs-numerics Mach) {Mach} ro)
         (kg : k ≤ FrameSemantics.fs-gp Mach) where

  -- ★★ the emission's image facts at the instance, all but the checker's results `pv` (D743 item 4)
  module IF = Once.LinCore.EmitStepSimI.Steps.ImageFacts (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ldConst
         (Once.LinCore.VApexI.I.fr Mach bw ds f k ro entry-frame entry-regs (Once.LinCore.VApexFacts.At.image₀ Mach bw ds f k ro entry-frame entry-regs))
         (Once.LinCore.VApexI.I.Pv Mach bw ds f k ro entry-frame entry-regs (Once.LinCore.VApexFacts.At.image₀ Mach bw ds f k ro entry-frame entry-regs))
         k ro _ I kg (Once.LinCore.VApexFacts.lc Mach bw)
         (ProgramV.mainV ds f (univ ds f) refl)
         refl
         (Once.LinCore.VApexFacts.At.nu Mach bw ds f k ro entry-frame entry-regs)
         (Once.LinCore.VApexFacts.At.frq Mach bw ds f k ro entry-frame entry-regs)
