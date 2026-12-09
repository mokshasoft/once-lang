-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VFlatI — plan 0.159 (D743 items 4, 7, D749): ★ THE
-- REGISTER LOWERING, ITS IMAGE THE COMPILER'S `ExprImage.imageV`, ITS
-- START THE ENTRY.
--
-- `Lw`: `VApexLO.O.lowered` at the shape unit's O1–O4 (`VApexLS.S`'s `LS`,
-- `LR`, `SM`; `VShLProg.R.mainRetW`), as `VApexLS.S.lowered` unfolds, over
-- ANY program `ds`/`f` (a variable: nothing evaluated, D700). Its image is
-- `ExprImage.imageV ro k ds f` (`VApexLO.O.lowered-image`, then
-- `VImageEqL.L.image-eqL`, D749) and its start `Interface.start-at` at the
-- entry frame/registers (`VApexLO.O.lowered-start`; `VEmitStart`'s start is
-- spelled as `start-at`). `VFlatT` takes exactly these three at the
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
open import Once.LinCore.Loader using (bw)
import Once.IR.Semantics.Trace
import Once.LinCore.Core
import Once.LinCore.CoreOpt
import Once.LinCore.Keys
import Once.LinCore.MachineLit
import Once.LinCore.ExprImage
import Once.LinCore.EmitRegEx
import Once.LinCore.Lowered
import Once.LinCore.BudgetSound
import Once.LinCore.VShLProg
import Once.LinCore.VApexL
import Once.LinCore.VApexLO
import Once.LinCore.VApexLS
import Once.LinCore.VImageEqL

module Once.LinCore.VFlatI (Mach : FrameSemantics) where

module F {Γ} (ds : Once.LinCore.Core.Defs (fs-numerics Mach) Γ) (f : Once.LinCore.Core.LTm (fs-numerics Mach) Γ Once.LinCore.Core.One Once.LinCore.Core.One)
         (k : ℕ) (ro : RegOps)
         (entry-frame : FrameSemantics.Frame Mach) (entry-regs : Registers Mach)
         (decl : ∀ {s} → s ∈ Once.LinCore.Keys.Univ.ops (Once.LinCore.Keys.Program.U (fs-numerics Mach) bw ds f)
               → Declared-at (Once.IR.Semantics.Trace.Interp.sig (FrameSemantics.fs-interp Mach)) (Once.LinCore.Core.Sig.info s) (SigOpInfo.sem (Once.LinCore.Core.Sig.info s)))
         (rsig : ∀ (s : Once.LinCore.Core.Sig (fs-numerics Mach)) → Once.LinCore.CoreOpt.isAdd (fs-numerics Mach) s ≡ true
               → FrameSemantics.fs-rsig Mach (Once.LinCore.Core.Sig.info s) ≡ true)
         (I : Once.LinCore.EmitRegEx.Inst (fs-numerics Mach) {Mach} ro)
         (kg : k ≤ FrameSemantics.fs-gp Mach) where

  private
    LS = Once.LinCore.VApexLS.S.LS Mach bw ds f k ro entry-frame entry-regs decl rsig I kg
    LR = Once.LinCore.VApexLS.S.LR Mach bw ds f k ro entry-frame entry-regs decl rsig I kg
    SM = Once.LinCore.VApexLS.S.SM Mach bw ds f k ro entry-frame entry-regs decl rsig I kg
    RM = Once.LinCore.VShLProg.R.mainRetW (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f (Once.LinCore.MachineLit.ldConst Mach bw) k ro

  -- ★ the register lowering, O1–O4 discharged
  Lw : Once.LinCore.Lowered.Lowered (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f
         (Once.LinCore.BudgetSound.W.Wι (fs-numerics Mach) (fs-ffi Mach) bw (FrameSemantics.fs-interp Mach)) []
  Lw = Once.LinCore.VApexLO.O.lowered Mach bw ds f k ro entry-frame entry-regs decl rsig I kg LS LR SM RM

  -- ★ its image is the compiler's (`ExprImage.imageV`, D749)
  low-image : Once.LinCore.Lowered.Lowered.image Lw ≡ Once.LinCore.ExprImage.imageV (fs-numerics Mach) ro k ds f
  low-image = trans {i = Once.LinCore.Lowered.Lowered.image Lw}
                    {j = Once.LinCore.VApexL.L.image Mach bw ds f k ro entry-frame entry-regs decl rsig I kg}
                    {k = Once.LinCore.ExprImage.imageV (fs-numerics Mach) ro k ds f}
                (Once.LinCore.VApexLO.O.lowered-image Mach bw ds f k ro entry-frame entry-regs decl rsig I kg LS LR SM RM)
                (Once.LinCore.VImageEqL.L.image-eqL Mach ds f k ro entry-frame entry-regs decl rsig I kg)

  -- ★ its start is the entry (`ArchSim.start`)
  low-start : Once.LinCore.Lowered.Lowered.start-fs Lw ≡ start-at Mach entry-frame entry-regs
  low-start = trans (Once.LinCore.VApexLO.O.lowered-start Mach bw ds f k ro entry-frame entry-regs decl rsig I kg LS LR SM RM) refl
