-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VImgSymTop — plan 0.159 (D743 item 7, D535): ★ THE
-- COMPILED PROGRAM'S --vcode IMAGE FACTS WITH NOTHING OPEN:
-- `VTopFacts.factsT` (O1–O3 discharged) at `VImgSymT.symT` (the symbol
-- invariants). Over a variable `ArchSim` and bridge (D700).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Name using (CanonicalName)
open import Once.Adequacy.ArchCorrectness.Interface using (ArchSim; module ArchSim)
open import Once.Target.Backend using (Backend; module Backend)
open import Data.Nat using (ℕ)
open import Data.List using (List)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi; module FrameSemantics)
open import Once.IR.Semantics.Trace using (module Interp)
open import Once.Denotation.Program using (IRFun)
open import Once.LinCore.ApexImageV using (ImgFactsV)
import Once.LinCore.Loader
import Once.LinCore.ExprBuild
import Once.LinCore.ApexImageV
import Once.LinCore.VEmit
import Once.LinCore.VImgQ
import Once.LinCore.VImgFactsV
import Once.LinCore.VTopFacts
import Once.LinCore.VImgSymT
import Once.IR
import Once.IRTy

module Once.LinCore.VImgSymTop {o : CanonicalName} {B : Backend} (A : ArchSim o B) (tbl : List IRFun)
       (ir : Once.IR.IR Once.IRTy.Unit Once.IRTy.Unit)
       (bf : Once.LinCore.ExprBuild.Bridged (fs-numerics (ArchSim.FS A)) (Interp.sig (FrameSemantics.fs-interp (ArchSim.FS A))) tbl ir)
       (k : ℕ) where

-- ★★ the compiled program's `--vcode` image facts (`ApexImageV.ImgFactsV`), every field proved
factsS : ImgFactsV A tbl ir bf (Once.LinCore.ApexImageV.imageV A tbl ir bf k)
           (Once.LinCore.VEmit.Emit.frOf (fs-numerics (ArchSim.FS A)) Once.LinCore.Loader.ldConst k (Backend.reg-ops B) (Once.LinCore.VImgFactsV.IP.mainV A tbl ir bf k))
           (Once.LinCore.VImgQ.Forms.tailOf (fs-numerics (ArchSim.FS A)) {(ArchSim.FS A)} Once.LinCore.Loader.ldConst k (Backend.reg-ops B) (Once.LinCore.VImgFactsV.IP.mainV A tbl ir bf k) (Once.LinCore.VImgFactsV.IP.VP A tbl ir bf k))
factsS = Once.LinCore.VTopFacts.factsT A tbl ir bf k (Once.LinCore.VImgSymT.symT A tbl ir bf k)
