-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Image.SymbolsSpelling (was `VImgSymO`, T4b) — plan 0.159 (D743 item 7, D535): ★ THE SYMBOL
-- INVARIANTS IN THE IMAGE FACTS' OWN SPELLING (`VCode.Image.Equation.G.IP`, the copy
-- `VCode.Image.Facts` reads), at the compiler's block evidence
-- (`ProgramW.blocks-all`) and literal loads (`Loader`), O1–O3 discharged
-- (`VCode.Top.Obligations.G`), over a variable program `ds`/`f` (D700, as `VCode.Top.Obligations`: the
-- copies meet stuck). `Uo` is the universe whose blocks the file carries
-- (for the compiler: the original core's, `Compile.ImageAndFile.blocksAt`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Name using (CanonicalName)
open import Data.Nat.Base using (ℕ)
open import Data.List.Membership.Propositional using (_∈_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi; module FrameSemantics)
open import Once.CCC.Machine.SMCore using (RegOps)
open import Once.Arith.SigOp.AsBlock using (Canonical)
open import Once.LinCore.Compile.Loader using (bw)
import Once.LinCore.Compile.Loader
import Once.LinCore.Core.Syntax
import Once.LinCore.Image.Universe
import Once.LinCore.VCode.Compile.Emit
import Once.LinCore.VCode.Image.EveryInstruction
import Once.LinCore.VCode.Image.EmittedFields
import Once.LinCore.VCode.Image.Equation
import Once.LinCore.VCode.Top.Obligations
import Once.LinCore.VCode.Image.Symbols
import Once.LinCore.ImageSyms
import Once.LinCore.Image.ArithBlocks

module Once.LinCore.VCode.Image.SymbolsSpelling (o : CanonicalName) (FS : FrameSemantics) (slot-size : ℕ) (word-eq : FrameSemantics.frame-word FS ≡ slot-size) where

module G {Γ} (ds : Once.LinCore.Core.Syntax.Defs (fs-numerics FS) Γ)
         (f : Once.LinCore.Core.Syntax.LTm (fs-numerics FS) Γ Once.LinCore.Core.Syntax.One Once.LinCore.Core.Syntax.One)
         (k : ℕ) (ro : RegOps)
         (Uo : Once.LinCore.Image.Universe.Univ (fs-numerics FS) bw)
         (incl : ∀ {s} → s ∈ Once.LinCore.Image.Universe.Univ.ops (Once.LinCore.Image.Universe.univ (fs-numerics FS) bw ds f)
                       → s ∈ Once.LinCore.Image.Universe.Univ.ops Uo)
         (canon : ∀ {s} → s ∈ Once.LinCore.Image.Universe.Univ.ops Uo → Canonical (Once.LinCore.Core.Syntax.Sig.info s)) where

  -- ★★ the symbol invariants of the image at main's frame, past its start
  sym : Once.LinCore.ImageSyms.Inv.SymInv (fs-numerics FS) (fs-ffi FS) bw {FS} (Once.LinCore.Image.ArithBlocks.imageBlocks (fs-numerics FS) bw Uo)
          (Once.LinCore.VCode.Compile.Emit.EmitAt.Prog.frOf (fs-numerics FS) Once.LinCore.Compile.Loader.ldConst k ro (Once.LinCore.VCode.Image.Equation.G.IP.free o FS slot-size word-eq ds f k ro) (Once.LinCore.VCode.Image.Equation.G.IP.mainV o FS slot-size word-eq ds f k ro))
          (Once.LinCore.VCode.Image.EveryInstruction.Forms.tailOf (fs-numerics FS) {FS} Once.LinCore.Compile.Loader.ldConst k ro
             (Once.LinCore.VCode.Image.Equation.G.IP.free o FS slot-size word-eq ds f k ro) (Once.LinCore.VCode.Image.Equation.G.IP.mainV o FS slot-size word-eq ds f k ro) (Once.LinCore.VCode.Image.Equation.G.IP.VP o FS slot-size word-eq ds f k ro))
  sym = Once.LinCore.VCode.Image.Symbols.P.R.sym-inv o FS slot-size word-eq bw ds f
          Once.LinCore.Compile.Loader.ldConst (Once.LinCore.VCode.Image.EmittedFields.ld-loader (fs-numerics FS) {FS}) k ro
          (Once.LinCore.Image.Universe.ProgramW.blocks-all (fs-numerics FS) bw ds f (Once.LinCore.Image.Universe.univ (fs-numerics FS) bw ds f) refl)
          Uo incl canon
          (Once.LinCore.VCode.Top.Obligations.G.ls o FS slot-size word-eq ds f k ro)
          (Once.LinCore.VCode.Top.Obligations.G.lr o FS slot-size word-eq ds f k ro)
          (Once.LinCore.VCode.Top.Obligations.G.sm o FS slot-size word-eq ds f k ro)
