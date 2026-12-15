-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Apex.LoweredImageEquation (was `VImageEqL`, T4b) — plan 0.159 (D749): ★ `VCode.Apex.Lowered.L.image` IS THE
-- COMPILER'S `--vcode` IMAGE (`Compile.ImageAndFile.imageV`), at `Loader`'s widths:
-- `VCode.Apex.ImageEquation.E.image-eqM` at `VCode.Apex.Lowered`'s own spelling of main (`U.mainV-univ`,
-- its universe equation found by unification, never compared).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; _≤_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Bool.Base using (true)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
open import Once.SigOp.Info using (SigOpInfo)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics)
open import Once.CCC.Machine.SMCore using (RegOps; Registers)
open import Once.Denotation.Program using (Declared-at)
import Once.IR.Semantics.Trace
import Once.LinCore.Compile.Loader
import Once.LinCore.VCode.Emit.RegisterResidue
import Once.LinCore.Compile.ImageAndFile
import Once.LinCore.VCode.Apex.Lowered
import Once.LinCore.VCode.Apex.ImageEquation

module Once.LinCore.VCode.Apex.LoweredImageEquation (Mach : FrameSemantics) where

open import Once.LinCore.Core.Syntax (fs-numerics Mach) using (One; Defs; LTm; Sig)
open import Once.LinCore.CoreOpt.Recognise.Table (fs-numerics Mach) using (isOp)
open import Once.LinCore.Image.Universe (fs-numerics Mach) Once.LinCore.Compile.Loader.bw using (module Univ; module Program)

module L {Γ} (ds : Defs Γ) (f : LTm Γ One One)
         (k : ℕ) (ro : RegOps)
         (entry-frame : FrameSemantics.Frame Mach) (entry-regs : Registers Mach)
         (decl : ∀ {s} → s ∈ Univ.ops (Program.U ds f)
               → Declared-at (Once.IR.Semantics.Trace.Interp.sig (FrameSemantics.fs-interp Mach)) (Sig.info s) (SigOpInfo.sem (Sig.info s)))
         (rsig : ∀ e (s : Sig) → isOp e s ≡ true → ∀ ls → FrameSemantics.fs-rsig Mach (Sig.info s) ls ≡ true)
         (I : Once.LinCore.VCode.Emit.RegisterResidue.Inst (fs-numerics Mach) {Mach} ro)
         (kg : k ≤ FrameSemantics.fs-gp Mach) where

  -- ★★ the image the lowering's `Lowered` is about (`VCode.Apex.LoweredFromObligations.O.lowered-image`) is the compiler's
  image-eqL : Once.LinCore.VCode.Apex.Lowered.L.image Mach Once.LinCore.Compile.Loader.bw ds f k ro entry-frame entry-regs decl rsig I kg
            ≡ Once.LinCore.Compile.ImageAndFile.imageV (fs-numerics Mach) ro k ds f
  image-eqL = Once.LinCore.VCode.Apex.ImageEquation.E.image-eqM Mach ds f k ro entry-frame entry-regs
                (Once.LinCore.VCode.Apex.Lowered.L.image₀ Mach Once.LinCore.Compile.Loader.bw ds f k ro entry-frame entry-regs decl rsig I kg)
                (Once.LinCore.VCode.Apex.Lowered.L.mainV Mach Once.LinCore.Compile.Loader.bw ds f k ro entry-frame entry-regs decl rsig I kg)
                (Once.LinCore.VCode.Apex.ImageEquation.U.mainV-univ Mach Once.LinCore.Compile.Loader.bw ds f _ _)
