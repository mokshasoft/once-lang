-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VTopOs — plan 0.159 (D743 item 4, D748): ★ O1–O3 IN THE
-- IMAGE FACTS' OWN SPELLING (`VImgEq.G.IP`, the copy `VImgFactsV` reads),
-- at the compiler's block evidence (`ProgramW.blocks-all`).
--
-- Over a variable program `ds`/`f` (D700, measured): stated at the
-- compiled program, the evidence's type is elaborated in `VShLProg`'s copy
-- of `Keys.univ` and Agda evaluates the universe (killed at 60 s); over a
-- variable program the copies meet stuck. `VTopFacts` instantiates it by
-- module application, so nothing is compared at the compiled program.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Name using (CanonicalName)
open import Data.Nat.Base using (ℕ)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi; module FrameSemantics)
open import Once.CCC.Machine.SMCore using (RegOps)
open import Once.LinCore.Loader using (bw)
import Once.LinCore.Loader
import Once.LinCore.Core
import Once.LinCore.Keys
import Once.LinCore.VImgEq
import Once.LinCore.VShLProg

module Once.LinCore.VTopOs (o : CanonicalName) (FS : FrameSemantics) (slot-size : ℕ) (word-eq : FrameSemantics.frame-word FS ≡ slot-size) where

module G {Γ} (ds : Once.LinCore.Core.Defs (fs-numerics FS) Γ)
         (f : Once.LinCore.Core.LTm (fs-numerics FS) Γ Once.LinCore.Core.One Once.LinCore.Core.One)
         (k : ℕ) (ro : RegOps) where
  -- (O1) every key's code shaped
  ls : Once.LinCore.VImgEq.G.IP.SG.LowShE o FS slot-size word-eq ds f k ro
  ls = Once.LinCore.VShLProg.W.lowShW (fs-numerics FS) (fs-ffi FS) bw {FS} ds f Once.LinCore.Loader.ldConst k ro
         (Once.LinCore.Keys.ProgramW.blocks-all (fs-numerics FS) bw ds f (Once.LinCore.Keys.univ (fs-numerics FS) bw ds f) refl)
  -- (O2) its returns of the key's widths
  lr : Once.LinCore.VImgEq.G.IP.SG.LowRetE o FS slot-size word-eq ds f k ro
  lr = Once.LinCore.VShLProg.W.lowRetW (fs-numerics FS) (fs-ffi FS) bw {FS} ds f Once.LinCore.Loader.ldConst k ro
         (Once.LinCore.Keys.ProgramW.blocks-all (fs-numerics FS) bw ds f (Once.LinCore.Keys.univ (fs-numerics FS) bw ds f) refl)
  -- (O3) main's shape (the one cross-copy `Shape` comparison, VApexMS's note)
  sm : Once.LinCore.VImgEq.G.IP.SG.ShapeE o FS slot-size word-eq ds f k ro (Once.LinCore.VImgEq.G.IP.mainV o FS slot-size word-eq ds f k ro)
  sm = Once.LinCore.VShLProg.W.mainShW (fs-numerics FS) (fs-ffi FS) bw {FS} ds f Once.LinCore.Loader.ldConst k ro
         (Once.LinCore.Keys.ProgramW.blocks-all (fs-numerics FS) bw ds f (Once.LinCore.Keys.univ (fs-numerics FS) bw ds f) refl)
