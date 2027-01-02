-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Apex.FlatImage — plan 0.159 P1: ★ THE COMPILER'S IMAGE IS A LOWERING OF ITS CORE (`Lw`), where the
-- program it is emitted from is covered (`VCode.Passes.Compiled.Covered`): the emission simulates that program
-- (`VCode.Apex.Lowered`), given that it follows the source (`Follows`); its image the compiler's (`low-image`), its
-- start the entry (`low-start`).
--
-- (D810) `Follows` is a PARAMETER, stated over the trace's types: `VCode.Top.Flat` gives it
-- (`VCode.Passes.Owed.G.follows`). Computing it here loaded the source's whole simulation (`Apex.MachineWorld`, 497
-- modules) into this module and exhausted the heap: an apex piece states its theorem over its hypotheses' types, only
-- `Top` composes.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; _≤_)
open import Data.List.Base using ([])
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi)
open import Once.CCC.Machine.SMCore using (RegOps; Registers)
open import Once.Adequacy.ArchCorrectness.Interface using (start-at)
open import Once.LinCore.Compile.Loader using (bw; ldConst)
open import Data.Product.Base using (Σ; _×_; proj₁; proj₂)
import Once.LinCore.Core.Syntax
import Once.LinCore.Compile.ImageAndFile
import Once.LinCore.VCode.Emit.RegisterResidue
import Once.LinCore.Apex.Lowered
import Once.LinCore.Events.BudgetSound
import Once.LinCore.VCode.Passes.Compiled
import Once.LinCore.VCode.Apex.Lowered
import Once.LinCore.VCode.Trace.LoweredWithTrace
import Once.LinCore.VCode.Layers

module Once.LinCore.VCode.Apex.FlatImage (Mach : FrameSemantics) where

module F {Γ} (ds : Once.LinCore.Core.Syntax.Defs (fs-numerics Mach) Γ) (f : Once.LinCore.Core.Syntax.LTm (fs-numerics Mach) Γ Once.LinCore.Core.Syntax.One Once.LinCore.Core.Syntax.One)
         (k : ℕ) (ro : RegOps)
         (entry-frame : FrameSemantics.Frame Mach) (entry-regs : Registers Mach)
         (I : Once.LinCore.VCode.Emit.RegisterResidue.Inst (fs-numerics Mach) {Mach} ro)
         (kg : k ≤ FrameSemantics.fs-gp Mach)
         (ok : Once.LinCore.VCode.Passes.Compiled.PushCovered Mach (Once.LinCore.VCode.Passes.Compiled.compiled Mach ds f k ro)) where

  private
    c = Once.LinCore.VCode.Passes.Compiled.compiled Mach ds f k ro
    module L = Once.LinCore.VCode.Apex.Lowered.L Mach bw k ro (Once.LinCore.VCode.Passes.Compiled.Compiled.H c) (Once.LinCore.VCode.Passes.Compiled.Compiled.free c) (Once.LinCore.VCode.Passes.Compiled.Compiled.N c)
                 (Once.LinCore.VCode.Passes.Compiled.Compiled.mainF c) (Once.LinCore.VCode.Passes.Compiled.Compiled.VP c) ok entry-frame entry-regs I kg using (fr; lowered; v₀)
    module T = Once.LinCore.VCode.Trace.LoweredWithTrace.T (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ldConst L.fr
    module V = Once.LinCore.VCode.Layers (fs-numerics Mach) (fs-ffi Mach) bw using (module VLowered)

  -- the source's run followed, by the emitted program from its start (`VCode.Passes.Owed.G.Follows`)
  Follows : Set₁
  Follows = Σ (T.VLoweredT ds f (Once.LinCore.Events.BudgetSound.W.Wι (fs-numerics Mach) (fs-ffi Mach) bw (FrameSemantics.fs-interp Mach)) [])
              λ VT → V.VLowered.vprog (T.VLoweredT.V VT) ≡ Once.LinCore.VCode.Passes.Compiled.Compiled.VP c
                   × V.VLowered.v-start (T.VLoweredT.V VT) ≡ L.v₀

  module _ (fo : Follows) where

    Lw : Once.LinCore.Apex.Lowered.Lowered (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f
           (Once.LinCore.Events.BudgetSound.W.Wι (fs-numerics Mach) (fs-ffi Mach) bw (FrameSemantics.fs-interp Mach)) []
    Lw = L.lowered (proj₁ fo) (proj₁ (proj₂ fo)) (proj₂ (proj₂ fo))

    -- ★ its image is the compiler's
    low-image : Once.LinCore.Apex.Lowered.Lowered.image Lw ≡ Once.LinCore.Compile.ImageAndFile.imageV (fs-numerics Mach) ro k ds f
    low-image = Once.LinCore.VCode.Passes.Compiled.Compiled.imageR c

    -- ★ its start is the entry (`ArchSim.start`)
    low-start : Once.LinCore.Apex.Lowered.Lowered.start-fs Lw ≡ start-at Mach entry-frame entry-regs
    low-start = refl
