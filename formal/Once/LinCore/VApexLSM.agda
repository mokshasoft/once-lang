-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VApexLSM — plan 0.159 (D743 item 4, O3): main's `Shape`
-- over any block evidence, in `VApexMS`'s one spelling (as
-- `VApexLO.O.MainSh` states it), from `VShLProg.W.mainShW`. Apart from
-- `VApexLS` (D700: `VShLProg.W`'s spelling and `VApexMS`'s compared once,
-- here, 4.7 s, in a slim cone, not under the apex's loading floor).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ)
open import Once.LinCore.Flat using (Base)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi)
open import Once.CCC.Machine.SMCore using (RegOps)

module Once.LinCore.VApexLSM (Mach : FrameSemantics) (bw : Base → ℕ) where

open import Once.LinCore.Core (fs-numerics Mach) using (One; Defs; LTm)
open import Once.LinCore.MachineLit Mach bw using (ldConst)
import Once.LinCore.VApexMS
import Once.LinCore.VShLProg

module M {Γ} (ds : Defs Γ) (f : LTm Γ One One) (k : ℕ) (ro : RegOps) where

  -- (O3) main's shape, over any evidence
  SM : ∀ es → Once.LinCore.VApexMS.M.ShapeT Mach bw ds f k ro es (Once.LinCore.VApexMS.M.mainV Mach bw ds f k ro)
  SM es = Once.LinCore.VShLProg.W.mainShW (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst k ro es
