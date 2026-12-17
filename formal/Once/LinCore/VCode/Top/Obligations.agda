-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Top.Obligations (was `VTopOs`, T4b) — plan 0.159 (D743 item 4, D748): ★ O1–O3 IN THE
-- IMAGE FACTS' OWN SPELLING (`VCode.Image.Equation.G.IP`, the copy `VCode.Image.Facts` reads),
-- at the compiler's block evidence (`ProgramW.blocks-all`).
--
-- Over a variable program `ds`/`f` (D700, measured): stated at the
-- compiled program, the evidence's type is elaborated in `VCode.Shape.LoweredProgram`'s copy
-- of `Image.Universe.univ` and Agda evaluates the universe (killed at 60 s); over a
-- variable program the copies meet stuck. `VCode.Top.ImageFacts` instantiates it by
-- module application, so nothing is compared at the compiled program.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Name using (CanonicalName)
open import Data.Nat.Base using (ℕ)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi; module FrameSemantics)
open import Once.CCC.Machine.SMCore using (RegOps)
open import Once.LinCore.Compile.Loader using (bw)
import Once.LinCore.Compile.Loader
import Once.LinCore.Core.Syntax
import Once.LinCore.Image.Universe
import Once.LinCore.VCode.Image.Equation
import Once.LinCore.VCode.Shape.LoweredProgram
module Once.LinCore.VCode.Top.Obligations (o : CanonicalName) (FS : FrameSemantics) (slot-size : ℕ) (word-eq : FrameSemantics.frame-word FS ≡ slot-size) where

module G {Γ} (ds : Once.LinCore.Core.Syntax.Defs (fs-numerics FS) Γ)
         (f : Once.LinCore.Core.Syntax.LTm (fs-numerics FS) Γ Once.LinCore.Core.Syntax.One Once.LinCore.Core.Syntax.One)
         (k : ℕ) (ro : RegOps) where
  -- (O1) every key's code shaped, the program's instructions covered (plan 0.159)
  ls : Once.LinCore.VCode.Image.Equation.G.IP.SG.NoPush o FS slot-size word-eq ds f k ro (Once.LinCore.VCode.Image.Equation.G.IP.VP o FS slot-size word-eq ds f k ro)
     → Once.LinCore.VCode.Image.Equation.G.IP.SG.LowShE o FS slot-size word-eq ds f k ro
  ls = Once.LinCore.VCode.Shape.LoweredProgram.W.lowShW (fs-numerics FS) (fs-ffi FS) bw {FS} ds f Once.LinCore.Compile.Loader.ldConst k ro
         (Once.LinCore.Image.Universe.ProgramW.blocks-all (fs-numerics FS) bw ds f (Once.LinCore.Image.Universe.univ (fs-numerics FS) bw ds f) refl)
  -- (O2) its returns of the key's widths
  lr : Once.LinCore.VCode.Image.Equation.G.IP.SG.LowRetE o FS slot-size word-eq ds f k ro
  lr = Once.LinCore.VCode.Shape.LoweredProgram.W.lowRetW (fs-numerics FS) (fs-ffi FS) bw {FS} ds f Once.LinCore.Compile.Loader.ldConst k ro
         (Once.LinCore.Image.Universe.ProgramW.blocks-all (fs-numerics FS) bw ds f (Once.LinCore.Image.Universe.univ (fs-numerics FS) bw ds f) refl)
  -- (O3) main's shape (the one cross-copy `Shape` comparison, VApexMS's note)
  sm : Once.LinCore.VCode.Image.Equation.G.IP.SG.ShapeE o FS slot-size word-eq ds f k ro (Once.LinCore.VCode.Image.Equation.G.IP.mainV o FS slot-size word-eq ds f k ro)
  sm = Once.LinCore.VCode.Shape.LoweredProgram.W.mainShW (fs-numerics FS) (fs-ffi FS) bw {FS} ds f Once.LinCore.Compile.Loader.ldConst k ro
         (Once.LinCore.Image.Universe.ProgramW.blocks-all (fs-numerics FS) bw ds f (Once.LinCore.Image.Universe.univ (fs-numerics FS) bw ds f) refl)
