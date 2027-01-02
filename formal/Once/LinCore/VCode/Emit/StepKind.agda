-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.StepKind — plan 0.159 step 4a (3e): ★ WHAT A STEP DOES TO THE FRAMES: it moves none; it pushes or pops a
-- word; it returns or leaves; it calls. `StepSimulation.kindC` reads it off a code, `Steady.Mv` says what the step's chain is.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

module Once.LinCore.VCode.Emit.StepKind where

data Kind : Set where
  still words back into : Kind
