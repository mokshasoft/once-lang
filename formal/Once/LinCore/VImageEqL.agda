-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VImageEqL — plan 0.159 (D749): ★ `VApexL.L.image` IS THE
-- COMPILER'S `--vcode` IMAGE (`ExprImage.imageV`), at `Loader`'s widths:
-- `VImageEq.E.image-eqM` at `VApexL`'s own spelling of main (`U.mainV-univ`,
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
import Once.LinCore.Loader
import Once.LinCore.EmitRegEx
import Once.LinCore.ExprImage
import Once.LinCore.VApexL
import Once.LinCore.VImageEq

module Once.LinCore.VImageEqL (Mach : FrameSemantics) where

open import Once.LinCore.Core (fs-numerics Mach) using (One; Defs; LTm; Sig)
open import Once.LinCore.CoreOpt (fs-numerics Mach) using (isAdd)
open import Once.LinCore.Keys (fs-numerics Mach) Once.LinCore.Loader.bw using (module Univ; module Program)

module L {Γ} (ds : Defs Γ) (f : LTm Γ One One)
         (k : ℕ) (ro : RegOps)
         (entry-frame : FrameSemantics.Frame Mach) (entry-regs : Registers Mach)
         (decl : ∀ {s} → s ∈ Univ.ops (Program.U ds f)
               → Declared-at (Once.IR.Semantics.Trace.Interp.sig (FrameSemantics.fs-interp Mach)) (Sig.info s) (SigOpInfo.sem (Sig.info s)))
         (rsig : ∀ (s : Sig) → isAdd s ≡ true → FrameSemantics.fs-rsig Mach (Sig.info s) ≡ true)
         (I : Once.LinCore.EmitRegEx.Inst (fs-numerics Mach) {Mach} ro)
         (kg : k ≤ FrameSemantics.fs-gp Mach) where

  -- ★★ the image the lowering's `Lowered` is about (`VApexLO.O.lowered-image`) is the compiler's
  image-eqL : Once.LinCore.VApexL.L.image Mach Once.LinCore.Loader.bw ds f k ro entry-frame entry-regs decl rsig I kg
            ≡ Once.LinCore.ExprImage.imageV (fs-numerics Mach) ro k ds f
  image-eqL = Once.LinCore.VImageEq.E.image-eqM Mach ds f k ro entry-frame entry-regs
                (Once.LinCore.VApexL.L.image₀ Mach Once.LinCore.Loader.bw ds f k ro entry-frame entry-regs decl rsig I kg)
                (Once.LinCore.VApexL.L.mainV Mach Once.LinCore.Loader.bw ds f k ro entry-frame entry-regs decl rsig I kg)
                (Once.LinCore.VImageEq.U.mainV-univ Mach Once.LinCore.Loader.bw ds f _ _)
