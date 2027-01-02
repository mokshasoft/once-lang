-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Apex.FlatTheorem (was `VFlatT`, T4b) — plan 0.159 (D746, D750): ★ THE FLAT THEOREM AT
-- THE COMPILER'S `--vcode` IMAGE, FROM ANY LOWERING OF THE OPTIMISED CORE
-- WHOSE IMAGE IS `Compile.ImageAndFile.imageV` OF IT.
--
-- The optimised core is spelled throughout as the compiler's image spells
-- it (`Compile.ImageAndFile.imageT`, `VCode.Apex.ImageEquation.T.imageAtV≡`'s right side; written out,
-- never named: D701), so a lowering of it states its image equation in that
-- one spelling and the compiler's `imageAtV` follows by `imageAtV≡`, both
-- ends compared syntactically. `VCode.Apex.OptimisedFlat`'s spelling (`dsO`/`fO`) is met
-- only where the comparison is cheap: a `Lowered`'s type (a record type,
-- compared argument-wise, at the variable `bf`) and the ops' declaration
-- (`declT`, `VCode.Apex.OptimisedFlat.declO`).
--
-- `VCode.Apex.OptimisedFlat.flat-sound`/`flat-ir` (master's meaning of the original
-- program, CoreOpt composed, D746) of the lowering, moved along its image to
-- the compiler's and its start to `Interface.start-at` at the entry (the
-- arch's `ArchSim.start`). The lowering and its two equations are
-- parameters (the register path's: `VCode.Apex.FlatImage`, met in `Target/<arch>/VFlat`),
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
open import Once.LinCore.Compile.Loader using (bw)
import Once.IR
import Once.IRTy
import Once.LinCore.Core.Syntax
import Once.LinCore.Image.Universe
import Once.LinCore.CoreOpt.Pipeline
import Once.LinCore.Bridge.Program.Build
import Once.LinCore.Machine.Literals
import Once.LinCore.VCode.Apex.OptimisedFlat
import Once.LinCore.Compile.ImageAndFile
import Once.LinCore.Apex.Lowered
import Once.LinCore.Events.BudgetSound
import Once.LinCore.VCode.Apex.ImageEquation

module Once.LinCore.VCode.Apex.FlatTheorem (Mach : FrameSemantics) where

module T (tbl : List IRFun) (ir : Once.IR.IR Once.IRTy.Unit Once.IRTy.Unit)
         (bf : Once.LinCore.Bridge.Program.Build.Bridged (fs-numerics Mach) (Interp.sig (FrameSemantics.fs-interp Mach)) tbl ir) where

  private
    module ML = Once.LinCore.Machine.Literals Mach bw using (w-float; w-int; wordOf)
    module XO = Once.LinCore.VCode.Apex.OptimisedFlat.ExprApexO Mach bw tbl ir bf ML.wordOf ML.w-int ML.w-float using (declO; flat-ir; flat-sound)

  -- ★ the optimised core's ops are declared (`VCode.Apex.OptimisedFlat.declO`), at the image's spelling of it
  declT : ∀ {s} → s ∈ Once.LinCore.Image.Universe.Univ.ops (Once.LinCore.Image.Universe.Program.U (fs-numerics Mach) bw (Once.LinCore.CoreOpt.Pipeline.coreDefs (fs-numerics Mach) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics Mach) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf)))) (Once.LinCore.CoreOpt.Pipeline.coreTm (fs-numerics Mach) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics Mach) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.mainCore (fs-numerics Mach) (Once.LinCore.Bridge.Program.Build.ETProg.rs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics Mach) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf))))
        → Declared-at (Interp.sig (FrameSemantics.fs-interp Mach)) (Once.LinCore.Core.Syntax.Sig.info s) (SigOpInfo.sem (Once.LinCore.Core.Syntax.Sig.info s))
  declT = XO.declO

  module _ (k : ℕ) (ro : RegOps) (entry-frame : FrameSemantics.Frame Mach) (entry-regs : Registers Mach)
           -- a lowering of it, its image `Compile.ImageAndFile.imageV`, its start the entry
           (Lw : Once.LinCore.Apex.Lowered.Lowered (fs-numerics Mach) (fs-ffi Mach) bw {Mach} (Once.LinCore.CoreOpt.Pipeline.coreDefs (fs-numerics Mach) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics Mach) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf)))) (Once.LinCore.CoreOpt.Pipeline.coreTm (fs-numerics Mach) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics Mach) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.mainCore (fs-numerics Mach) (Once.LinCore.Bridge.Program.Build.ETProg.rs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics Mach) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf))) (Once.LinCore.Events.BudgetSound.W.Wι (fs-numerics Mach) (fs-ffi Mach) bw (FrameSemantics.fs-interp Mach)) [])
           (li : Once.LinCore.Apex.Lowered.Lowered.image Lw ≡ Once.LinCore.Compile.ImageAndFile.imageV (fs-numerics Mach) ro k (Once.LinCore.CoreOpt.Pipeline.coreDefs (fs-numerics Mach) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics Mach) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf)))) (Once.LinCore.CoreOpt.Pipeline.coreTm (fs-numerics Mach) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics Mach) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.mainCore (fs-numerics Mach) (Once.LinCore.Bridge.Program.Build.ETProg.rs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics Mach) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf))))
           (ls : Once.LinCore.Apex.Lowered.Lowered.start-fs Lw ≡ start-at Mach entry-frame entry-regs) where

    -- ★ its image is the compiler's `--vcode` image (`Compile.ImageAndFile.imageAtV`, `VCode.Apex.Image.imageV`)
    image-eq : Once.LinCore.Apex.Lowered.Lowered.image Lw ≡ Once.LinCore.Compile.ImageAndFile.imageAtV (fs-numerics Mach) ro k (Once.LinCore.Bridge.Program.Build.Bridged.tl bf) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf)
    image-eq = trans {i = Once.LinCore.Apex.Lowered.Lowered.image Lw} {j = Once.LinCore.Compile.ImageAndFile.imageV (fs-numerics Mach) ro k (Once.LinCore.CoreOpt.Pipeline.coreDefs (fs-numerics Mach) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics Mach) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf)))) (Once.LinCore.CoreOpt.Pipeline.coreTm (fs-numerics Mach) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics Mach) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.mainCore (fs-numerics Mach) (Once.LinCore.Bridge.Program.Build.ETProg.rs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics Mach) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf)))} {k = Once.LinCore.Compile.ImageAndFile.imageAtV (fs-numerics Mach) ro k (Once.LinCore.Bridge.Program.Build.Bridged.tl bf) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf)} li (sym (Once.LinCore.VCode.Apex.ImageEquation.T.imageAtV≡ Mach k ro (Once.LinCore.Bridge.Program.Build.Bridged.tl bf) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf)))

    -- ★★ THE FLAT THEOREM at the compiler's `--vcode` image, from the arch's start: the machine never faults…
    flat-sound : FlatStepsAPI.Sound {Mach} (Once.LinCore.Compile.ImageAndFile.imageAtV (fs-numerics Mach) ro k (Once.LinCore.Bridge.Program.Build.Bridged.tl bf) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf)) (start-at Mach entry-frame entry-regs)
    flat-sound = subst₂ (FlatStepsAPI.Sound {Mach}) {Once.LinCore.Apex.Lowered.Lowered.image Lw} {Once.LinCore.Compile.ImageAndFile.imageAtV (fs-numerics Mach) ro k (Once.LinCore.Bridge.Program.Build.Bridged.tl bf) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf)} {Once.LinCore.Apex.Lowered.Lowered.start-fs Lw} {start-at Mach entry-frame entry-regs} image-eq ls (XO.flat-sound Lw)

    -- …and its events are master's meaning of the original program (CoreOpt composed, D746)
    flat-ir : FlatShows Mach (Once.LinCore.Compile.ImageAndFile.imageAtV (fs-numerics Mach) ro k (Once.LinCore.Bridge.Program.Build.Bridged.tl bf) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf)) (start-at Mach entry-frame entry-regs) (irProgram tbl ir)
    flat-ir = subst₂ (λ im s → FlatShows Mach im s (irProgram tbl ir)) {Once.LinCore.Apex.Lowered.Lowered.image Lw} {Once.LinCore.Compile.ImageAndFile.imageAtV (fs-numerics Mach) ro k (Once.LinCore.Bridge.Program.Build.Bridged.tl bf) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf)} {Once.LinCore.Apex.Lowered.Lowered.start-fs Lw} {start-at Mach entry-frame entry-regs} image-eq ls (XO.flat-ir Lw)
