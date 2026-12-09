-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VImgSymT — plan 0.159 (D743 item 7, D535): ★ THE --vcode
-- IMAGE'S SYMBOL INVARIANTS FOR THE COMPILED PROGRAM, in the spelling
-- `VTopFacts.factsT` takes (`VImgFactsV.IP`'s main and program, the table's
-- blocks `ApexImageV.bsV`): `VImgSymO.G.sym` at the optimised core
-- (`CoreOptL`'s passes over the bridge's table and main), the universe
-- the file's blocks are of the original core's (`Keys.univ`), its ops
-- covering the optimised core's (`CoreOptOps.ops-opt`), canonical
-- (`ExprOps.Table.decl-ok`, D464), as `VImgFactsV`'s `named-op`.
-- Over a variable `ArchSim` and bridge (D700); every term spelled in place.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Name using (CanonicalName)
open import Once.Adequacy.ArchCorrectness.Interface using (ArchSim; module ArchSim)
open import Once.Target.Backend using (Backend; module Backend)
open import Data.Nat.Base using (ℕ)
open import Data.List.Base using (List)
open import Data.Product.Base using (proj₂)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi; module FrameSemantics)
open import Once.IR.Semantics.Trace using (module Interp)
open import Once.Denotation.Program using (IRFun)
open import Once.LinCore.Loader using (bw)
import Once.LinCore.Loader
import Once.LinCore.Keys
import Once.LinCore.ExprBuild
import Once.LinCore.ExprOps
import Once.LinCore.CoreOptL
import Once.LinCore.CoreOptOps
import Once.LinCore.ImageSyms
import Once.LinCore.ApexImageV
import Once.LinCore.VEmit
import Once.LinCore.VImgQ
import Once.LinCore.VImgFactsV
import Once.LinCore.VImgSymO
import Once.IR
import Once.IRTy

module Once.LinCore.VImgSymT {o : CanonicalName} {B : Backend} (A : ArchSim o B) (tbl : List IRFun)
       (ir : Once.IR.IR Once.IRTy.Unit Once.IRTy.Unit)
       (bf : Once.LinCore.ExprBuild.Bridged (fs-numerics (ArchSim.FS A)) (Interp.sig (FrameSemantics.fs-interp (ArchSim.FS A))) tbl ir)
       (k : ℕ) where

-- ★★ the compiled program's `--vcode` image: its symbol invariants (D535), at main's budget and the image
-- past its start (`VTopFacts.factsT`'s argument)
symT : Once.LinCore.ImageSyms.Inv.SymInv (fs-numerics (ArchSim.FS A)) (fs-ffi (ArchSim.FS A)) bw {(ArchSim.FS A)} (Once.LinCore.ApexImageV.bsV A tbl ir bf)
         (Once.LinCore.VEmit.Emit.frOf (fs-numerics (ArchSim.FS A)) Once.LinCore.Loader.ldConst k (Backend.reg-ops B) (Once.LinCore.VImgFactsV.IP.mainV A tbl ir bf k))
         (Once.LinCore.VImgQ.Forms.tailOf (fs-numerics (ArchSim.FS A)) {(ArchSim.FS A)} Once.LinCore.Loader.ldConst k (Backend.reg-ops B) (Once.LinCore.VImgFactsV.IP.mainV A tbl ir bf k) (Once.LinCore.VImgFactsV.IP.VP A tbl ir bf k))
symT = Once.LinCore.VImgSymO.G.sym o (ArchSim.FS A) (ArchSim.slot-size A) (ArchSim.word-eq A)
  (Once.LinCore.CoreOptL.optDefs (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.ETProg.defs (Once.LinCore.ExprBuild.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.Bridged.tl bf))))
  (Once.LinCore.CoreOptL.opt (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.mainCore (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.ETProg.rs (Once.LinCore.ExprBuild.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.Bridged.tl bf))) (Once.LinCore.ExprBuild.Bridged.mpm bf)))
  k (Backend.reg-ops B)
  -- the file's blocks: the original core's universe
  (Once.LinCore.Keys.univ (fs-numerics (ArchSim.FS A)) bw (Once.LinCore.ExprBuild.ETProg.defs (Once.LinCore.ExprBuild.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.Bridged.tl bf))) (Once.LinCore.ExprBuild.mainCore (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.ETProg.rs (Once.LinCore.ExprBuild.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.Bridged.tl bf))) (Once.LinCore.ExprBuild.Bridged.mpm bf)))
  -- its ops cover the optimised core's
  (Once.LinCore.CoreOptOps.ops-opt (fs-numerics (ArchSim.FS A)) bw (Once.LinCore.ExprBuild.ETProg.defs (Once.LinCore.ExprBuild.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.Bridged.tl bf))) (Once.LinCore.ExprBuild.mainCore (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.ETProg.rs (Once.LinCore.ExprBuild.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.Bridged.tl bf))) (Once.LinCore.ExprBuild.Bridged.mpm bf)))
  -- canonical
  (λ m → proj₂ (Once.LinCore.ExprOps.Table.decl-ok (fs-numerics (ArchSim.FS A)) bw (Interp.sig (FrameSemantics.fs-interp (ArchSim.FS A))) (Once.LinCore.ExprBuild.Bridged.tl bf) (Once.LinCore.ExprBuild.Bridged.sd bf) (Once.LinCore.ExprBuild.Bridged.mpm bf) m))
