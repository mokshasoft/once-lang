-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Apex.FlatImage (was `VFlatI`, T4b) — plan 0.159 (D743 items 4, 7, D749): ★ THE
-- REGISTER LOWERING, ITS IMAGE THE COMPILER'S `Compile.ImageAndFile.imageV`, ITS
-- START THE ENTRY.
--
-- `Lw`: `VCode.Apex.LoweredFromObligations.O.lowered` at the shape unit's O1–O4 (`VCode.Apex.LoweredDischarged.S`'s `LS`,
-- `LR`, `SM`; `VCode.Shape.LoweredProgram.R.mainRetW`), as `VCode.Apex.LoweredDischarged.S.lowered` unfolds, over
-- ANY program `ds`/`f` (a variable: nothing evaluated, D700). Its image is
-- `Compile.ImageAndFile.imageV ro k ds f` (`VCode.Apex.LoweredFromObligations.O.lowered-image`, then
-- `VCode.Apex.LoweredImageEquation.L.image-eqL`, D749) and its start `Interface.start-at` at the
-- entry frame/registers (`VCode.Apex.LoweredFromObligations.O.lowered-start`; `VCode.Emit.Start`'s start is
-- spelled as `start-at`). `VCode.Apex.FlatTheorem` takes exactly these three at the
-- compiler's optimised core; `Target/<arch>/VFlat` meets the two.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; _≤_)
open import Data.List.Base using ([])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Bool.Base using (true)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; trans)
open import Once.SigOp.Info using (SigOpInfo)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi)
open import Once.CCC.Machine.SMCore using (RegOps; Registers)
open import Once.Denotation.Program using (Declared-at)
open import Once.Adequacy.ArchCorrectness.Interface using (start-at)
open import Once.LinCore.Compile.Loader using (bw)
import Once.IR.Semantics.Trace
import Once.LinCore.Core.Syntax
import Once.LinCore.CoreOpt.Recognise.Table
import Once.LinCore.Image.Universe
import Once.LinCore.Machine.Literals
import Once.LinCore.Compile.ImageAndFile
import Once.LinCore.VCode.Emit.RegisterResidue
import Once.LinCore.Apex.Lowered
import Once.LinCore.Events.BudgetSound
import Once.LinCore.VCode.Shape.LoweredProgram
import Once.LinCore.VCode.Apex.Lowered
import Once.LinCore.VCode.Apex.LoweredFromObligations
import Once.LinCore.VCode.Apex.LoweredDischarged
import Once.LinCore.VCode.Apex.LoweredImageEquation

module Once.LinCore.VCode.Apex.FlatImage (Mach : FrameSemantics) where

module F {Γ} (ds : Once.LinCore.Core.Syntax.Defs (fs-numerics Mach) Γ) (f : Once.LinCore.Core.Syntax.LTm (fs-numerics Mach) Γ Once.LinCore.Core.Syntax.One Once.LinCore.Core.Syntax.One)
         (k : ℕ) (ro : RegOps)
         (entry-frame : FrameSemantics.Frame Mach) (entry-regs : Registers Mach)
         (decl : ∀ {s} → s ∈ Once.LinCore.Image.Universe.Univ.ops (Once.LinCore.Image.Universe.Program.U (fs-numerics Mach) bw ds f)
               → Declared-at (Once.IR.Semantics.Trace.Interp.sig (FrameSemantics.fs-interp Mach)) (Once.LinCore.Core.Syntax.Sig.info s) (SigOpInfo.sem (Once.LinCore.Core.Syntax.Sig.info s)))
         (rsig : ∀ e (s : Once.LinCore.Core.Syntax.Sig (fs-numerics Mach)) → Once.LinCore.CoreOpt.Recognise.Table.isOp (fs-numerics Mach) e s ≡ true
               → ∀ ls → FrameSemantics.fs-rsig Mach (Once.LinCore.Core.Syntax.Sig.info s) ls ≡ true)
         (I : Once.LinCore.VCode.Emit.RegisterResidue.Inst (fs-numerics Mach) {Mach} ro)
         (kg : k ≤ FrameSemantics.fs-gp Mach) where

  private
    LS = Once.LinCore.VCode.Apex.LoweredDischarged.S.LS Mach bw ds f k ro entry-frame entry-regs decl rsig I kg
    LR = Once.LinCore.VCode.Apex.LoweredDischarged.S.LR Mach bw ds f k ro entry-frame entry-regs decl rsig I kg
    SM = Once.LinCore.VCode.Apex.LoweredDischarged.S.SM Mach bw ds f k ro entry-frame entry-regs decl rsig I kg
    RM = Once.LinCore.VCode.Shape.LoweredProgram.R.mainRetW (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f (Once.LinCore.Machine.Literals.ldConst Mach bw) k ro

  -- ★ the register lowering, O1–O4 discharged
  Lw : Once.LinCore.Apex.Lowered.Lowered (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f
         (Once.LinCore.Events.BudgetSound.W.Wι (fs-numerics Mach) (fs-ffi Mach) bw (FrameSemantics.fs-interp Mach)) []
  Lw = Once.LinCore.VCode.Apex.LoweredFromObligations.O.lowered Mach bw ds f k ro entry-frame entry-regs decl rsig I kg LS LR SM RM

  -- ★ its image is the compiler's (`Compile.ImageAndFile.imageV`, D749)
  low-image : Once.LinCore.Apex.Lowered.Lowered.image Lw ≡ Once.LinCore.Compile.ImageAndFile.imageV (fs-numerics Mach) ro k ds f
  low-image = trans {i = Once.LinCore.Apex.Lowered.Lowered.image Lw}
                    {j = Once.LinCore.VCode.Apex.Lowered.L.image Mach bw ds f k ro entry-frame entry-regs decl rsig I kg}
                    {k = Once.LinCore.Compile.ImageAndFile.imageV (fs-numerics Mach) ro k ds f}
                (Once.LinCore.VCode.Apex.LoweredFromObligations.O.lowered-image Mach bw ds f k ro entry-frame entry-regs decl rsig I kg LS LR SM RM)
                (Once.LinCore.VCode.Apex.LoweredImageEquation.L.image-eqL Mach ds f k ro entry-frame entry-regs decl rsig I kg)

  -- ★ its start is the entry (`ArchSim.start`)
  low-start : Once.LinCore.Apex.Lowered.Lowered.start-fs Lw ≡ start-at Mach entry-frame entry-regs
  low-start = trans (Once.LinCore.VCode.Apex.LoweredFromObligations.O.lowered-start Mach bw ds f k ro entry-frame entry-regs decl rsig I kg LS LR SM RM) refl
