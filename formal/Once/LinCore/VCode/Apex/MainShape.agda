-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Apex.MainShape (was `VApexLSM`, T4b) — plan 0.159 (D743 item 4, O3): main's `Shape`
-- over any block evidence, in `VCode.Apex.MainSpelling`'s one spelling (as
-- `VCode.Apex.LoweredFromObligations.O.MainSh` states it), from `VCode.Shape.LoweredProgram.W.mainShW`. Apart from
-- `VCode.Apex.LoweredDischarged` (D700: `VCode.Shape.LoweredProgram.W`'s spelling and `VCode.Apex.MainSpelling`'s compared once,
-- here, 4.7 s, in a slim cone, not under the apex's loading floor).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ)
open import Once.LinCore.Core.FlatTypes using (Base)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi)
open import Once.CCC.Machine.SMCore using (RegOps)

module Once.LinCore.VCode.Apex.MainShape (Mach : FrameSemantics) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax (fs-numerics Mach) using (One; Defs; LTm)
open import Once.LinCore.Machine.Literals Mach bw using (ldConst)
import Once.LinCore.VCode.Apex.MainSpelling
import Once.LinCore.VCode.Shape.LoweredProgram
module M {Γ} (ds : Defs Γ) (f : LTm Γ One One) (k : ℕ) (ro : RegOps) where

  -- (O3) main's shape, over any evidence
  SM : ∀ es → Once.LinCore.VCode.Apex.MainSpelling.M.ShapeT Mach bw ds f k ro es (Once.LinCore.VCode.Apex.MainSpelling.M.mainV Mach bw ds f k ro)
  SM es = Once.LinCore.VCode.Shape.LoweredProgram.W.mainShW (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst k ro es
