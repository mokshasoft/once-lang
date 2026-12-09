-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VImgSymO — plan 0.159 (D743 item 7, D535): ★ THE SYMBOL
-- INVARIANTS IN THE IMAGE FACTS' OWN SPELLING (`VImgEq.G.IP`, the copy
-- `VImgFactsV` reads), at the compiler's block evidence
-- (`ProgramW.blocks-all`) and literal loads (`Loader`), O1–O3 discharged
-- (`VTopOs.G`), over a variable program `ds`/`f` (D700, as `VTopOs`: the
-- copies meet stuck). `Uo` is the universe whose blocks the file carries
-- (for the compiler: the original core's, `ExprImage.blocksAt`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Name using (CanonicalName)
open import Data.Nat.Base using (ℕ)
open import Data.List.Membership.Propositional using (_∈_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi; module FrameSemantics)
open import Once.CCC.Machine.SMCore using (RegOps)
open import Once.Arith.SigOp.AsBlock using (Canonical)
open import Once.LinCore.Loader using (bw)
import Once.LinCore.Loader
import Once.LinCore.Core
import Once.LinCore.Keys
import Once.LinCore.VEmit
import Once.LinCore.VImgQ
import Once.LinCore.VImgEm
import Once.LinCore.VImgEq
import Once.LinCore.VTopOs
import Once.LinCore.VImgSym
import Once.LinCore.ImageSyms
import Once.LinCore.ImageBlocks

module Once.LinCore.VImgSymO (o : CanonicalName) (FS : FrameSemantics) (slot-size : ℕ) (word-eq : FrameSemantics.frame-word FS ≡ slot-size) where

module G {Γ} (ds : Once.LinCore.Core.Defs (fs-numerics FS) Γ)
         (f : Once.LinCore.Core.LTm (fs-numerics FS) Γ Once.LinCore.Core.One Once.LinCore.Core.One)
         (k : ℕ) (ro : RegOps)
         (Uo : Once.LinCore.Keys.Univ (fs-numerics FS) bw)
         (incl : ∀ {s} → s ∈ Once.LinCore.Keys.Univ.ops (Once.LinCore.Keys.univ (fs-numerics FS) bw ds f)
                       → s ∈ Once.LinCore.Keys.Univ.ops Uo)
         (canon : ∀ {s} → s ∈ Once.LinCore.Keys.Univ.ops Uo → Canonical (Once.LinCore.Core.Sig.info s)) where

  -- ★★ the symbol invariants of the image at main's frame, past its start
  sym : Once.LinCore.ImageSyms.Inv.SymInv (fs-numerics FS) (fs-ffi FS) bw {FS} (Once.LinCore.ImageBlocks.imageBlocks (fs-numerics FS) bw Uo)
          (Once.LinCore.VEmit.Emit.frOf (fs-numerics FS) Once.LinCore.Loader.ldConst k ro (Once.LinCore.VImgEq.G.IP.mainV o FS slot-size word-eq ds f k ro))
          (Once.LinCore.VImgQ.Forms.tailOf (fs-numerics FS) {FS} Once.LinCore.Loader.ldConst k ro
             (Once.LinCore.VImgEq.G.IP.mainV o FS slot-size word-eq ds f k ro) (Once.LinCore.VImgEq.G.IP.VP o FS slot-size word-eq ds f k ro))
  sym = Once.LinCore.VImgSym.P.R.sym-inv o FS slot-size word-eq bw ds f
          Once.LinCore.Loader.ldConst (Once.LinCore.VImgEm.ld-loader (fs-numerics FS) {FS}) k ro
          (Once.LinCore.Keys.ProgramW.blocks-all (fs-numerics FS) bw ds f (Once.LinCore.Keys.univ (fs-numerics FS) bw ds f) refl)
          Uo incl canon
          (Once.LinCore.VTopOs.G.ls o FS slot-size word-eq ds f k ro)
          (Once.LinCore.VTopOs.G.lr o FS slot-size word-eq ds f k ro)
          (Once.LinCore.VTopOs.G.sm o FS slot-size word-eq ds f k ro)
