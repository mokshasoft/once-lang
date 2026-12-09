-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VImgFactsV — plan 0.159 (D743 item 7, D748): ★ THE --vcode
-- IMAGE'S FACTS (`ApexImageV.ImgFactsV`) for the compiled program: its
-- optimised core (`CoreOptL`'s passes over the bridge's table and main), the
-- arch's register ops, `Loader`'s literal loads, the block evidence the
-- compiler's own (`ProgramW.blocks-all`), over the variable bridge (D700: no
-- concrete program compared).
--
--   * `image-eq`: `VImgEq.G.image≡` (the image is `imageV` of the optimised
--     core), then `refl` (`ApexImageV.imageV` unfolds to `ExprImage.imageAtV`,
--     that to `imageV` at the passes' output: the same spelling as here);
--   * `emitted`: `VImgProgE.P.emitted` at O1–O3 (`LS`, `LR`, `SM`: the arch
--     layer's, `VApexLS`/`VApexMS`) and `VImgOwed.P.owed`;
--   * `named-op`: `VImgOwed.P.named-op` at the original core's universe (the
--     table's, `ExprImage.blocksAt`), its ops covering the optimised core's
--     (`CoreOptOps.ops-opt`), canonical (`ExprOps.Table.decl-ok`, D464);
--   * `no-lrec`, `no-srec`: `VImgProgE` (any emitted program);
--   * `sym-inv`: a parameter (the symbol invariants, D535; open).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Name using (CanonicalName)
open import Once.Adequacy.ArchCorrectness.Interface using (ArchSim; module ArchSim)
open import Once.Target.Backend using (Backend; module Backend)
open import Data.Nat using (ℕ)
open import Data.List using (List)
open import Data.Product using (proj₂)
open import Relation.Binary.PropositionalEquality using (refl; trans)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi; module FrameSemantics)
open import Once.IR.Semantics.Trace using (module Interp)
open import Once.Denotation.Program using (IRFun)
open import Once.LinCore.Loader using (bw)
open import Once.LinCore.ApexImageV using (ImgFactsV)
import Once.LinCore.Loader
import Once.LinCore.Keys
import Once.LinCore.ExprBuild
import Once.LinCore.ExprOps
import Once.LinCore.CoreOptL
import Once.LinCore.CoreOptOps
import Once.LinCore.ImageSyms
import Once.LinCore.VEmit
import Once.LinCore.VImgQ
import Once.LinCore.VImgOwed
import Once.LinCore.VImgEq
import Once.LinCore.ExprImage
import Once.IR
import Once.IRTy

module Once.LinCore.VImgFactsV {o : CanonicalName} {B : Backend} (A : ArchSim o B) (tbl : List IRFun)
       (ir : Once.IR.IR Once.IRTy.Unit Once.IRTy.Unit)
       (bf : Once.LinCore.ExprBuild.Bridged (fs-numerics (ArchSim.FS A)) (Interp.sig (FrameSemantics.fs-interp (ArchSim.FS A))) tbl ir)
       (k : ℕ) where

-- (every term spelled in place, in the public spelling `ApexImageV.imageV` unfolds to, and one copy of the
-- image module, `VImgEq`'s: a named alias, or a second copy's `Owed`, is compared by unfolding into the
-- lowering, D700; measured over the cap)

-- ★ the image at the compiler's evidence (the optimised core, `CoreOptL`), the compiler's (`VImgEq`)
module IE = Once.LinCore.VImgEq.G o (ArchSim.FS A) (ArchSim.slot-size A) (ArchSim.word-eq A)
              (Once.LinCore.CoreOptL.optDefs (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.ETProg.defs (Once.LinCore.ExprBuild.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.Bridged.tl bf))))
              (Once.LinCore.CoreOptL.opt (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.mainCore (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.ETProg.rs (Once.LinCore.ExprBuild.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.Bridged.tl bf))) (Once.LinCore.ExprBuild.Bridged.mpm bf)))
              k (Backend.reg-ops B)
module IP = IE.IP
module IO = IE.IO

-- ★★ the image's facts, from O1–O3 (the arch layer's) and the symbol invariants; at main's budget and the
-- image past its start
factsV : IP.SG.LowShE → IP.SG.LowRetE → IP.SG.ShapeE IP.mainV
       → Once.LinCore.ImageSyms.Inv.SymInv (fs-numerics (ArchSim.FS A)) (fs-ffi (ArchSim.FS A)) bw {(ArchSim.FS A)} (Once.LinCore.ApexImageV.bsV A tbl ir bf)
           (Once.LinCore.VEmit.Emit.frOf (fs-numerics (ArchSim.FS A)) Once.LinCore.Loader.ldConst k (Backend.reg-ops B) IP.mainV)
           (Once.LinCore.VImgQ.Forms.tailOf (fs-numerics (ArchSim.FS A)) {(ArchSim.FS A)} Once.LinCore.Loader.ldConst k (Backend.reg-ops B) IP.mainV IP.VP)
       → ImgFactsV A tbl ir bf (Once.LinCore.ApexImageV.imageV A tbl ir bf k)
           (Once.LinCore.VEmit.Emit.frOf (fs-numerics (ArchSim.FS A)) Once.LinCore.Loader.ldConst k (Backend.reg-ops B) IP.mainV)
           (Once.LinCore.VImgQ.Forms.tailOf (fs-numerics (ArchSim.FS A)) {(ArchSim.FS A)} Once.LinCore.Loader.ldConst k (Backend.reg-ops B) IP.mainV IP.VP)
factsV LS LR SM si = record
  { image-eq = trans {i = IP.image} {j = Once.LinCore.ExprImage.imageV (fs-numerics (ArchSim.FS A)) (Backend.reg-ops B) k (Once.LinCore.CoreOptL.optDefs (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.ETProg.defs (Once.LinCore.ExprBuild.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.Bridged.tl bf)))) (Once.LinCore.CoreOptL.opt (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.mainCore (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.ETProg.rs (Once.LinCore.ExprBuild.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.Bridged.tl bf))) (Once.LinCore.ExprBuild.Bridged.mpm bf)))}
                     {k = Once.LinCore.ApexImageV.imageV A tbl ir bf k} IE.image≡ refl
  ; emitted  = IP.emitted LS LR SM IO.owed
  ; named-op = IO.named-op (Once.LinCore.Keys.univ (fs-numerics (ArchSim.FS A)) bw (Once.LinCore.ExprBuild.ETProg.defs (Once.LinCore.ExprBuild.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.Bridged.tl bf))) (Once.LinCore.ExprBuild.mainCore (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.ETProg.rs (Once.LinCore.ExprBuild.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.Bridged.tl bf))) (Once.LinCore.ExprBuild.Bridged.mpm bf)))
                 (Once.LinCore.CoreOptOps.ops-opt (fs-numerics (ArchSim.FS A)) bw (Once.LinCore.ExprBuild.ETProg.defs (Once.LinCore.ExprBuild.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.Bridged.tl bf))) (Once.LinCore.ExprBuild.mainCore (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.ETProg.rs (Once.LinCore.ExprBuild.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.Bridged.tl bf))) (Once.LinCore.ExprBuild.Bridged.mpm bf)))
                 (λ m → proj₂ (Once.LinCore.ExprOps.Table.decl-ok (fs-numerics (ArchSim.FS A)) bw (Interp.sig (FrameSemantics.fs-interp (ArchSim.FS A))) (Once.LinCore.ExprBuild.Bridged.tl bf) (Once.LinCore.ExprBuild.Bridged.sd bf) (Once.LinCore.ExprBuild.Bridged.mpm bf) m))
  ; no-lrec  = IP.no-lrec
  ; no-srec  = IP.no-srec
  ; sym-inv  = si }
