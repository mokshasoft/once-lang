-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.Literals — the core's literal load, as the emission's simulation reads it: the machine's
-- (`lc`), and logging nothing (`lit-log`). (Moved from `VCode.Apex.EmissionFacts`: no program in them.)
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

import Data.Nat.Base
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics)
open import Once.LinCore.Core.FlatTypes using (Base; Lit; int; float)

module Once.LinCore.VCode.Emit.Literals (Mach : FrameSemantics) (bw : Base → Data.Nat.Base.ℕ) where

open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Once.LinCore.Machine.Literals Mach bw using (ldConst)
import Once.CCC.Machine.FlatLog
open import Once.CCC.Machine.SMCore using (Output)
open import Once.Type using (fits-int; fits-float)
import Once.LinCore.VCode.Emit.Assemble
open import Once.LinCore.VCode.Emit.FramedStep (fs-numerics Mach) {Mach} using (NoFrame; nf-const)

-- `VCode.Emit.Assemble.Assemble.LitC` (which reads `ldConst` alone) spelled out, so it is passed for `LitC` at any
-- emission parameters without naming them
lc : ∀ {b} (v : Lit b) → ldConst v ≡ Once.LinCore.VCode.Emit.Assemble.litLd (fs-numerics Mach) {Mach} v
lc {int}   z = refl
lc {float} d = refl

-- no SigOp: a literal's step keeps the log (`VCode.Emit.StepSimulationWindowed.LitLog`)
lit-log : ∀ {b} (v : Lit b) → Once.CCC.Machine.FlatLog.LogFree (ldConst v)
lit-log {int}   z = _
lit-log {float} d = _

-- no frame word: a literal's step is the same at a frame laid differently (`Emit.FramedStep.NoFrame`)
nf-lit : ∀ {b} (v : Lit b) → NoFrame (ldConst v)
nf-lit {int}   z = nf-const fits-int z Output
nf-lit {float} d = nf-const fits-float d Output
