-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Image.Equation (was `VImgEq`, T4b) — plan 0.159 (D743 item 7, D749): ★ `VCode.Image.AtProgram`'s
-- image at the compiler's evidence (`ProgramW.blocks-all`) IS the compiler's
-- `Compile.ImageAndFile.imageV`, over a variable program: main in the same spelling,
-- the program by `VCode.Sim.Owed.Function.GV.prog≡` at the universe's own equation, given
-- explicitly; `cong₂`'s and `trans`'s ends given (D700: the equation's
-- `V`/`eV` left to unification, or the image compared by `refl`, reduces
-- both sides into the evidence; measured, over the 60 s cap).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Name using (CanonicalName)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi; module FrameSemantics)
open import Data.Nat.Base using (ℕ)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; trans; cong₂; sym; subst)
open import Data.Bool.Base using (true)
import Once.LinCore.VCode.Compile.FreeFunctions

module Once.LinCore.VCode.Image.Equation (o : CanonicalName) (FS : FrameSemantics) (slot-size : ℕ)
                           (word-eq : FrameSemantics.frame-word FS ≡ slot-size) where

open import Once.CCC.Machine.SMCore using (RegOps)
open import Once.LinCore.Compile.Loader using (bw)
import Once.LinCore.Compile.Loader
import Once.LinCore.Core.Syntax
import Once.LinCore.Image.Universe
import Once.LinCore.VCode.Compile.Lower
import Once.LinCore.VCode.Compile.Emit
import Once.LinCore.VCode.Sim.Owed.Function
import Once.LinCore.Compile.ImageAndFile
import Once.LinCore.VCode.Image.EmittedFields
import Once.LinCore.VCode.Image.Owed

module G {Γ} (ds : Once.LinCore.Core.Syntax.Defs (fs-numerics FS) Γ)
         (f : Once.LinCore.Core.Syntax.LTm (fs-numerics FS) Γ Once.LinCore.Core.Syntax.One Once.LinCore.Core.Syntax.One)
         (k : ℕ) (ro : RegOps) where

  -- (`VCode.Image.Owed`'s copy of the image module, the one its `owed` is of: a second copy's `Owed` is compared by
  -- unfolding, over the cap)
  module IO = Once.LinCore.VCode.Image.Owed.P o FS slot-size word-eq bw ds f
                Once.LinCore.Compile.Loader.ldConst (Once.LinCore.VCode.Image.EmittedFields.ld-loader (fs-numerics FS) {FS}) k ro
                (Once.LinCore.Image.Universe.ProgramW.blocks-all (fs-numerics FS) bw ds f (Once.LinCore.Image.Universe.univ (fs-numerics FS) bw ds f) refl)
  module IP = IO.IP

  private
    mainO = Once.LinCore.VCode.Compile.Lower.ProgramV.mainV (fs-numerics FS) bw ds f (Once.LinCore.Image.Universe.univ (fs-numerics FS) bw ds f) refl
    progO = Once.LinCore.VCode.Compile.Lower.ProgramV.vprog (fs-numerics FS) bw ds f (Once.LinCore.Image.Universe.univ (fs-numerics FS) bw ds f) refl

  -- the evidence's program is `vprog`
  vp≡ : IP.VP ≡ progO
  vp≡ = Once.LinCore.VCode.Sim.Owed.Function.GV.prog≡ (fs-numerics FS) (fs-ffi FS) bw ds f (Once.LinCore.Image.Universe.univ (fs-numerics FS) bw ds f) refl

  -- ★ the image is the compiler's
  image≡ : IP.image ≡ Once.LinCore.Compile.ImageAndFile.imageV (fs-numerics FS) ro k ds f
  image≡ =
    trans {i = IP.image} {j = Once.LinCore.VCode.Compile.Emit.EmitAt.Prog.progC (fs-numerics FS) Once.LinCore.Compile.Loader.ldConst k ro IP.free mainO progO}
          {k = Once.LinCore.Compile.ImageAndFile.imageV (fs-numerics FS) ro k ds f}
      (cong₂ (Once.LinCore.VCode.Compile.Emit.EmitAt.Prog.progC (fs-numerics FS) Once.LinCore.Compile.Loader.ldConst k ro IP.free) {IP.mainV} {mainO} {IP.VP} {progO} refl vp≡)
      refl

  -- ★ the compiler's free set is valid over the image's program (`ProgramV.freeFns-valid`, along `vp≡`)
  vd : Once.LinCore.VCode.Compile.FreeFunctions.valid (fs-numerics FS) IP.free IP.mainV IP.VP ≡ true
  vd = subst (λ X → Once.LinCore.VCode.Compile.FreeFunctions.valid (fs-numerics FS) IP.free IP.mainV X ≡ true) (sym vp≡)
             (Once.LinCore.VCode.Compile.Lower.ProgramV.freeFns-valid (fs-numerics FS) bw ds f (Once.LinCore.Image.Universe.univ (fs-numerics FS) bw ds f) refl)
