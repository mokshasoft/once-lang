-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VTopFacts — plan 0.159 (D743 item 7, D748, D750's
-- left-over): ★ THE `--vcode` IMAGE'S FACTS AT ANY ARCH, O1–O3
-- DISCHARGED: only the symbol invariants (D535) open.
--
-- `VImgFactsV.factsV` at the shape unit's O1–O3 for the compiled program
-- (its optimised core, `CoreOptL`'s passes over the bridge's table and main),
-- at the compiler's own block evidence (`ProgramW.blocks-all`, spelled as
-- `VImgEq` spells it, so the evidence is met syntactically, D748):
--   * O1–O3 `VTopOs.G` (`VShLProg.W`'s, in `VImgEq`'s copy, over a
--     variable program), applied here by module application only.
-- Over a variable `ArchSim` (no Sim cone) and a variable bridge (D700: no
-- concrete program compared). Every term is spelled in place, never named.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Name using (CanonicalName)
open import Once.Adequacy.ArchCorrectness.Interface using (ArchSim; module ArchSim)
open import Once.Target.Backend using (Backend; module Backend)
open import Data.Nat.Base using (ℕ)
open import Data.List.Base using (List)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi; module FrameSemantics)
open import Once.IR.Semantics.Trace using (module Interp)
open import Once.Denotation.Program using (IRFun)
open import Once.LinCore.Loader using (bw)
open import Once.LinCore.ApexImageV using (ImgFactsV)
import Once.LinCore.Loader
import Once.LinCore.ExprBuild
import Once.LinCore.CoreOptL
import Once.LinCore.ImageSyms
import Once.LinCore.ApexImageV
import Once.LinCore.VEmit
import Once.LinCore.VImgQ
import Once.LinCore.VTopOs
import Once.LinCore.VImgFactsV
import Once.IR
import Once.IRTy

module Once.LinCore.VTopFacts {o : CanonicalName} {B : Backend} (A : ArchSim o B) (tbl : List IRFun)
       (ir : Once.IR.IR Once.IRTy.Unit Once.IRTy.Unit)
       (bf : Once.LinCore.ExprBuild.Bridged (fs-numerics (ArchSim.FS A)) (Interp.sig (FrameSemantics.fs-interp (ArchSim.FS A))) tbl ir)
       (k : ℕ) where

-- ★★ the compiled program's `--vcode` image facts, from the symbol invariants alone; at main's budget and
-- the image past its start (`VImgFactsV`'s)
factsT : Once.LinCore.ImageSyms.Inv.SymInv (fs-numerics (ArchSim.FS A)) (fs-ffi (ArchSim.FS A)) bw {(ArchSim.FS A)} (Once.LinCore.ApexImageV.bsV A tbl ir bf)
           (Once.LinCore.VEmit.Emit.frOf (fs-numerics (ArchSim.FS A)) Once.LinCore.Loader.ldConst k (Backend.reg-ops B) (Once.LinCore.VImgFactsV.IP.mainV A tbl ir bf k))
           (Once.LinCore.VImgQ.Forms.tailOf (fs-numerics (ArchSim.FS A)) {(ArchSim.FS A)} Once.LinCore.Loader.ldConst k (Backend.reg-ops B) (Once.LinCore.VImgFactsV.IP.mainV A tbl ir bf k) (Once.LinCore.VImgFactsV.IP.VP A tbl ir bf k))
       → ImgFactsV A tbl ir bf (Once.LinCore.ApexImageV.imageV A tbl ir bf k)
           (Once.LinCore.VEmit.Emit.frOf (fs-numerics (ArchSim.FS A)) Once.LinCore.Loader.ldConst k (Backend.reg-ops B) (Once.LinCore.VImgFactsV.IP.mainV A tbl ir bf k))
           (Once.LinCore.VImgQ.Forms.tailOf (fs-numerics (ArchSim.FS A)) {(ArchSim.FS A)} Once.LinCore.Loader.ldConst k (Backend.reg-ops B) (Once.LinCore.VImgFactsV.IP.mainV A tbl ir bf k) (Once.LinCore.VImgFactsV.IP.VP A tbl ir bf k))
factsT = Once.LinCore.VImgFactsV.factsV A tbl ir bf k
  -- (O1) every key's code shaped, at the compiler's evidence
  (Once.LinCore.VTopOs.G.ls o (ArchSim.FS A) (ArchSim.slot-size A) (ArchSim.word-eq A)
     (Once.LinCore.CoreOptL.optDefs (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.ETProg.defs (Once.LinCore.ExprBuild.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.Bridged.tl bf))))
     (Once.LinCore.CoreOptL.opt (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.mainCore (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.ETProg.rs (Once.LinCore.ExprBuild.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.Bridged.tl bf))) (Once.LinCore.ExprBuild.Bridged.mpm bf)))
     k (Backend.reg-ops B))
  -- (O2) its returns of the key's widths
  (Once.LinCore.VTopOs.G.lr o (ArchSim.FS A) (ArchSim.slot-size A) (ArchSim.word-eq A)
     (Once.LinCore.CoreOptL.optDefs (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.ETProg.defs (Once.LinCore.ExprBuild.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.Bridged.tl bf))))
     (Once.LinCore.CoreOptL.opt (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.mainCore (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.ETProg.rs (Once.LinCore.ExprBuild.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.Bridged.tl bf))) (Once.LinCore.ExprBuild.Bridged.mpm bf)))
     k (Backend.reg-ops B))
  -- (O3) main's shape
  (Once.LinCore.VTopOs.G.sm o (ArchSim.FS A) (ArchSim.slot-size A) (ArchSim.word-eq A)
     (Once.LinCore.CoreOptL.optDefs (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.ETProg.defs (Once.LinCore.ExprBuild.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.Bridged.tl bf))))
     (Once.LinCore.CoreOptL.opt (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.mainCore (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.ETProg.rs (Once.LinCore.ExprBuild.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.Bridged.tl bf))) (Once.LinCore.ExprBuild.Bridged.mpm bf)))
     k (Backend.reg-ops B))
