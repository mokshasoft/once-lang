-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VFlatT — plan 0.159 (D745, D749): ★ THE FLAT THEOREM AT
-- THE COMPILER'S `--vcode` IMAGE, FROM ANY LOWERING OF THE OPTIMISED CORE
-- WHOSE IMAGE IS `ExprImage.imageV` OF IT.
--
-- The optimised core is spelled throughout as the compiler's image spells
-- it (`ExprImage.imageT`, `VImageEq.T.imageAtV≡`'s right side; written out,
-- never named: D700), so a lowering of it states its image equation in that
-- one spelling and the compiler's `imageAtV` follows by `imageAtV≡`, both
-- ends compared syntactically. `ExprApexO`'s spelling (`dsO`/`fO`) is met
-- only where the comparison is cheap: a `Lowered`'s type (a record type,
-- compared argument-wise, at the variable `bf`) and the ops' declaration
-- (`declT`, `ExprApexO.declO`).
--
-- `ExprApexO.flat-sound`/`flat-ir` (master's meaning of the original
-- program, CoreOpt composed, D745) of the lowering, moved along its image to
-- the compiler's and its start to `Interface.start-at` at the entry (the
-- arch's `ArchSim.start`). The lowering and its two equations are
-- parameters (the register path's: `VFlatI`, met in `Target/<arch>/VFlat`),
-- so this module never loads the lowering's cone.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ)
open import Data.List.Base using (List; [])
open import Data.List.Membership.Propositional using (_∈_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; trans; sym; subst₂)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi; module FrameSemantics)
open import Once.CCC.Machine.SMCore using (RegOps; Registers)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open import Once.Adequacy.ArchCorrectness.Interface using (FlatShows; start-at)
open import Once.IR.Semantics.Trace using (module Interp)
open import Once.Denotation.Program using (IRFun; irProgram; Declared-at)
open import Once.SigOp.Info using (SigOpInfo)
open import Once.LinCore.Loader using (bw)
import Once.IR
import Once.IRTy
import Once.LinCore.Core
import Once.LinCore.Keys
import Once.LinCore.CoreOptL
import Once.LinCore.ExprBuild
import Once.LinCore.MachineLit
import Once.LinCore.ExprApexO
import Once.LinCore.ExprImage
import Once.LinCore.Lowered
import Once.LinCore.BudgetSound
import Once.LinCore.VImageEq

module Once.LinCore.VFlatT (Mach : FrameSemantics) where

module T (tbl : List IRFun) (ir : Once.IR.IR Once.IRTy.Unit Once.IRTy.Unit)
         (bf : Once.LinCore.ExprBuild.Bridged (fs-numerics Mach) (Interp.sig (FrameSemantics.fs-interp Mach)) tbl ir) where

  private
    module ML = Once.LinCore.MachineLit Mach bw
    module XO = Once.LinCore.ExprApexO.ExprApexO Mach bw tbl ir bf ML.wordOf ML.w-int ML.w-float

  -- ★ the optimised core's ops are declared (`ExprApexO.declO`), at the image's spelling of it
  declT : ∀ {s} → s ∈ Once.LinCore.Keys.Univ.ops (Once.LinCore.Keys.Program.U (fs-numerics Mach) bw (Once.LinCore.CoreOptL.optDefs (fs-numerics Mach) (Once.LinCore.ExprBuild.ETProg.defs (Once.LinCore.ExprBuild.exprTable (fs-numerics Mach) (Once.LinCore.ExprBuild.Bridged.tl bf)))) (Once.LinCore.CoreOptL.opt (fs-numerics Mach) (Once.LinCore.ExprBuild.mainCore (fs-numerics Mach) (Once.LinCore.ExprBuild.ETProg.rs (Once.LinCore.ExprBuild.exprTable (fs-numerics Mach) (Once.LinCore.ExprBuild.Bridged.tl bf))) (Once.LinCore.ExprBuild.Bridged.mpm bf))))
        → Declared-at (Interp.sig (FrameSemantics.fs-interp Mach)) (Once.LinCore.Core.Sig.info s) (SigOpInfo.sem (Once.LinCore.Core.Sig.info s))
  declT = XO.declO

  module _ (k : ℕ) (ro : RegOps) (entry-frame : FrameSemantics.Frame Mach) (entry-regs : Registers Mach)
           -- a lowering of it, its image `ExprImage.imageV`, its start the entry
           (Lw : Once.LinCore.Lowered.Lowered (fs-numerics Mach) (fs-ffi Mach) bw {Mach} (Once.LinCore.CoreOptL.optDefs (fs-numerics Mach) (Once.LinCore.ExprBuild.ETProg.defs (Once.LinCore.ExprBuild.exprTable (fs-numerics Mach) (Once.LinCore.ExprBuild.Bridged.tl bf)))) (Once.LinCore.CoreOptL.opt (fs-numerics Mach) (Once.LinCore.ExprBuild.mainCore (fs-numerics Mach) (Once.LinCore.ExprBuild.ETProg.rs (Once.LinCore.ExprBuild.exprTable (fs-numerics Mach) (Once.LinCore.ExprBuild.Bridged.tl bf))) (Once.LinCore.ExprBuild.Bridged.mpm bf))) (Once.LinCore.BudgetSound.W.Wι (fs-numerics Mach) (fs-ffi Mach) bw (FrameSemantics.fs-interp Mach)) [])
           (li : Once.LinCore.Lowered.Lowered.image Lw ≡ Once.LinCore.ExprImage.imageV (fs-numerics Mach) ro k (Once.LinCore.CoreOptL.optDefs (fs-numerics Mach) (Once.LinCore.ExprBuild.ETProg.defs (Once.LinCore.ExprBuild.exprTable (fs-numerics Mach) (Once.LinCore.ExprBuild.Bridged.tl bf)))) (Once.LinCore.CoreOptL.opt (fs-numerics Mach) (Once.LinCore.ExprBuild.mainCore (fs-numerics Mach) (Once.LinCore.ExprBuild.ETProg.rs (Once.LinCore.ExprBuild.exprTable (fs-numerics Mach) (Once.LinCore.ExprBuild.Bridged.tl bf))) (Once.LinCore.ExprBuild.Bridged.mpm bf))))
           (ls : Once.LinCore.Lowered.Lowered.start-fs Lw ≡ start-at Mach entry-frame entry-regs) where

    -- ★ its image is the compiler's `--vcode` image (`ExprImage.imageAtV`, `ApexImageV.imageV`)
    image-eq : Once.LinCore.Lowered.Lowered.image Lw ≡ Once.LinCore.ExprImage.imageAtV (fs-numerics Mach) ro k (Once.LinCore.ExprBuild.Bridged.tl bf) (Once.LinCore.ExprBuild.Bridged.mpm bf)
    image-eq = trans {i = Once.LinCore.Lowered.Lowered.image Lw} {j = Once.LinCore.ExprImage.imageV (fs-numerics Mach) ro k (Once.LinCore.CoreOptL.optDefs (fs-numerics Mach) (Once.LinCore.ExprBuild.ETProg.defs (Once.LinCore.ExprBuild.exprTable (fs-numerics Mach) (Once.LinCore.ExprBuild.Bridged.tl bf)))) (Once.LinCore.CoreOptL.opt (fs-numerics Mach) (Once.LinCore.ExprBuild.mainCore (fs-numerics Mach) (Once.LinCore.ExprBuild.ETProg.rs (Once.LinCore.ExprBuild.exprTable (fs-numerics Mach) (Once.LinCore.ExprBuild.Bridged.tl bf))) (Once.LinCore.ExprBuild.Bridged.mpm bf)))} {k = Once.LinCore.ExprImage.imageAtV (fs-numerics Mach) ro k (Once.LinCore.ExprBuild.Bridged.tl bf) (Once.LinCore.ExprBuild.Bridged.mpm bf)} li (sym (Once.LinCore.VImageEq.T.imageAtV≡ Mach k ro (Once.LinCore.ExprBuild.Bridged.tl bf) (Once.LinCore.ExprBuild.Bridged.mpm bf)))

    -- ★★ THE FLAT THEOREM at the compiler's `--vcode` image, from the arch's start: the machine never faults…
    flat-sound : FlatStepsAPI.Sound {Mach} (Once.LinCore.ExprImage.imageAtV (fs-numerics Mach) ro k (Once.LinCore.ExprBuild.Bridged.tl bf) (Once.LinCore.ExprBuild.Bridged.mpm bf)) (start-at Mach entry-frame entry-regs)
    flat-sound = subst₂ (FlatStepsAPI.Sound {Mach}) {Once.LinCore.Lowered.Lowered.image Lw} {Once.LinCore.ExprImage.imageAtV (fs-numerics Mach) ro k (Once.LinCore.ExprBuild.Bridged.tl bf) (Once.LinCore.ExprBuild.Bridged.mpm bf)} {Once.LinCore.Lowered.Lowered.start-fs Lw} {start-at Mach entry-frame entry-regs} image-eq ls (XO.flat-sound Lw)

    -- …and its events are master's meaning of the original program (CoreOpt composed, D745)
    flat-ir : FlatShows Mach (Once.LinCore.ExprImage.imageAtV (fs-numerics Mach) ro k (Once.LinCore.ExprBuild.Bridged.tl bf) (Once.LinCore.ExprBuild.Bridged.mpm bf)) (start-at Mach entry-frame entry-regs) (irProgram tbl ir)
    flat-ir = subst₂ (λ im s → FlatShows Mach im s (irProgram tbl ir)) {Once.LinCore.Lowered.Lowered.image Lw} {Once.LinCore.ExprImage.imageAtV (fs-numerics Mach) ro k (Once.LinCore.ExprBuild.Bridged.tl bf) (Once.LinCore.ExprBuild.Bridged.mpm bf)} {Once.LinCore.Lowered.Lowered.start-fs Lw} {start-at Mach entry-frame entry-regs} image-eq ls (XO.flat-ir Lw)
