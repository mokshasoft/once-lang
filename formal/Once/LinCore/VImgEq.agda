-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VImgEq — plan 0.159 (D743 item 7, D749): ★ `VImgProgE`'s
-- image at the compiler's evidence (`ProgramW.blocks-all`) IS the compiler's
-- `ExprImage.imageV`, over a variable program: main in the same spelling,
-- the program by `VFnOwed.GV.prog≡` at the universe's own equation, given
-- explicitly; `cong₂`'s and `trans`'s ends given (D700: the equation's
-- `V`/`eV` left to unification, or the image compared by `refl`, reduces
-- both sides into the evidence; measured, over the 60 s cap).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Name using (CanonicalName)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi; module FrameSemantics)
open import Data.Nat.Base using (ℕ)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; trans; cong₂)

module Once.LinCore.VImgEq (o : CanonicalName) (FS : FrameSemantics) (slot-size : ℕ)
                           (word-eq : FrameSemantics.frame-word FS ≡ slot-size) where

open import Once.CCC.Machine.SMCore using (RegOps)
open import Once.LinCore.Loader using (bw)
import Once.LinCore.Loader
import Once.LinCore.Core
import Once.LinCore.Keys
import Once.LinCore.VLower
import Once.LinCore.VEmit
import Once.LinCore.VFnOwed
import Once.LinCore.ExprImage
import Once.LinCore.VImgEm
import Once.LinCore.VImgOwed

module G {Γ} (ds : Once.LinCore.Core.Defs (fs-numerics FS) Γ)
         (f : Once.LinCore.Core.LTm (fs-numerics FS) Γ Once.LinCore.Core.One Once.LinCore.Core.One)
         (k : ℕ) (ro : RegOps) where

  -- (`VImgOwed`'s copy of the image module, the one its `owed` is of: a second copy's `Owed` is compared by
  -- unfolding, over the cap)
  module IO = Once.LinCore.VImgOwed.P o FS slot-size word-eq bw ds f
                Once.LinCore.Loader.ldConst (Once.LinCore.VImgEm.ld-loader (fs-numerics FS) {FS}) k ro
                (Once.LinCore.Keys.ProgramW.blocks-all (fs-numerics FS) bw ds f (Once.LinCore.Keys.univ (fs-numerics FS) bw ds f) refl)
  module IP = IO.IP

  private
    mainO = Once.LinCore.VLower.ProgramV.mainV (fs-numerics FS) bw ds f (Once.LinCore.Keys.univ (fs-numerics FS) bw ds f) refl
    progO = Once.LinCore.VLower.ProgramV.vprog (fs-numerics FS) bw ds f (Once.LinCore.Keys.univ (fs-numerics FS) bw ds f) refl

  -- the evidence's program is `vprog`
  vp≡ : IP.VP ≡ progO
  vp≡ = Once.LinCore.VFnOwed.GV.prog≡ (fs-numerics FS) (fs-ffi FS) bw ds f (Once.LinCore.Keys.univ (fs-numerics FS) bw ds f) refl

  -- ★ the image is the compiler's
  image≡ : IP.image ≡ Once.LinCore.ExprImage.imageV (fs-numerics FS) ro k ds f
  image≡ =
    trans {i = IP.image} {j = Once.LinCore.VEmit.Emit.progC (fs-numerics FS) Once.LinCore.Loader.ldConst k ro mainO progO}
          {k = Once.LinCore.ExprImage.imageV (fs-numerics FS) ro k ds f}
      (cong₂ (Once.LinCore.VEmit.Emit.progC (fs-numerics FS) Once.LinCore.Loader.ldConst k ro) {IP.mainV} {mainO} {IP.VP} {progO} refl vp≡)
      refl
