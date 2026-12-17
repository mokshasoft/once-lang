-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Apex.FlatImage — plan 0.159 P1: ★ THE COMPILER'S IMAGE IS A LOWERING OF ITS CORE (`Lw`), where the
-- program it is emitted from is covered (`VCode.Passes.Compiled.Covered`): the emission simulates that program
-- (`VCode.Apex.Lowered`), which follows the source (`VCode.Passes.Owed.follows`, the passes'); its image the
-- compiler's (`low-image`), its start the entry (`low-start`).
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
import Once.LinCore.Image.Universe
import Once.LinCore.Machine.Literals
import Once.LinCore.Compile.ImageAndFile
import Once.LinCore.VCode.Emit.RegisterResidue
import Once.LinCore.Apex.Lowered
import Once.LinCore.Events.BudgetSound
open import Data.Product.Base using (proj₁; proj₂)
import Once.LinCore.VCode.Passes.Compiled
import Once.LinCore.VCode.Passes.Owed
import Once.LinCore.VCode.Apex.Lowered

module Once.LinCore.VCode.Apex.FlatImage (Mach : FrameSemantics) where

module F {Γ} (ds : Once.LinCore.Core.Syntax.Defs (fs-numerics Mach) Γ) (f : Once.LinCore.Core.Syntax.LTm (fs-numerics Mach) Γ Once.LinCore.Core.Syntax.One Once.LinCore.Core.Syntax.One)
         (k : ℕ) (ro : RegOps)
         (entry-frame : FrameSemantics.Frame Mach) (entry-regs : Registers Mach)
         (decl : ∀ {s} → s ∈ Once.LinCore.Image.Universe.Univ.ops (Once.LinCore.Image.Universe.Program.U (fs-numerics Mach) bw ds f)
               → Declared-at (Once.IR.Semantics.Trace.Interp.sig (FrameSemantics.fs-interp Mach)) (Once.LinCore.Core.Syntax.Sig.info s) (SigOpInfo.sem (Once.LinCore.Core.Syntax.Sig.info s)))
         (I : Once.LinCore.VCode.Emit.RegisterResidue.Inst (fs-numerics Mach) {Mach} ro)
         (kg : k ≤ FrameSemantics.fs-gp Mach)
         (ok : Once.LinCore.VCode.Passes.Compiled.Covered Mach (Once.LinCore.VCode.Passes.Compiled.compiled Mach ds f k ro)) where

  private
    c = Once.LinCore.VCode.Passes.Compiled.compiled Mach ds f k ro
    module L = Once.LinCore.VCode.Apex.Lowered.L Mach bw k ro (Once.LinCore.VCode.Passes.Compiled.Compiled.H c) (Once.LinCore.VCode.Passes.Compiled.Compiled.free c) (Once.LinCore.VCode.Passes.Compiled.Compiled.N c)
                 (Once.LinCore.VCode.Passes.Compiled.Compiled.mainF c) (Once.LinCore.VCode.Passes.Compiled.Compiled.VP c) ok entry-frame entry-regs I kg
    fo = Once.LinCore.VCode.Passes.Owed.G.follows Mach ds f k ro ok entry-frame entry-regs I kg decl

  Lw : Once.LinCore.Apex.Lowered.Lowered (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f
         (Once.LinCore.Events.BudgetSound.W.Wι (fs-numerics Mach) (fs-ffi Mach) bw (FrameSemantics.fs-interp Mach)) []
  Lw = L.lowered (proj₁ fo) (proj₁ (proj₂ fo)) (proj₂ (proj₂ fo))

  -- ★ its image is the compiler's
  low-image : Once.LinCore.Apex.Lowered.Lowered.image Lw ≡ Once.LinCore.Compile.ImageAndFile.imageV (fs-numerics Mach) ro k ds f
  low-image = Once.LinCore.VCode.Passes.Compiled.Compiled.image≡ c

  -- ★ its start is the entry (`ArchSim.start`)
  low-start : Once.LinCore.Apex.Lowered.Lowered.start-fs Lw ≡ start-at Mach entry-frame entry-regs
  low-start = refl
