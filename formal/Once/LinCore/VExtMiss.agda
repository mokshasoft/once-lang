-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VExtMiss — plan 0.159 (D752): ★ THE `--vcode` IMAGE'S
-- EXTERNAL OPS MISS ITS FILE'S ARITH TABLE (`VTopRoute.ExtMissV`), at any
-- `ArchSim` whose table reads only its keys, in a world whose signatures
-- declare lexer names (`ExtNames`).
--
-- Every op call of the room-checked image is an op of the optimised core's
-- universe, lowered (`VImgOwed.P.sigops`: itself, or a comparison's block,
-- `Lower.opSig`), hence of the bridge's program's (`CoreOptOps.ops-opt`),
-- whose external ops are named as declared (`ExtOps.Table.ext-ok`); so
-- each external call's symbol is no block's, and the table misses it
-- (`ExtMissG.ext-miss`). The image is `VImgEq.G`'s at the compiler's
-- evidence, moved to `ApexImageV.imageV` along `image≡` (as
-- `VImgFactsV.factsV`'s `image-eq`). Over variables (D700).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Name using (CanonicalName)
open import Once.Adequacy.ArchCorrectness.Interface using (ArchSim; module ArchSim; ExtMiss)
open import Once.Target.Backend using (Backend; module Backend; file-table)
open import Data.Nat using (ℕ)
open import Data.List using (List)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi; module FrameSemantics)
open import Once.CCC.Machine.SMCore using (instr-sigop)
open import Once.CCC.Codegen.RoomChecks using (room-checks)
open import Once.IR.Semantics.Trace using (module Interp)
open import Once.Denotation.Program using (IRFun)
open import Once.SigOp.Info using (SigOpInfo)
open import Once.Arith.SigOp.Compare using (CmpAt; int-c; flt-c)
open import Once.LinCore.Loader using (bw)
open import Once.LinCore.ExtNames using (ExtNames; ExtOK)
open import Once.LinCore.ExtMissG using (BlockEnvSound; ext-miss)
import Once.LinCore.Core
import Once.LinCore.Lower
import Once.LinCore.Loader
import Once.LinCore.Keys
import Once.LinCore.ExprBuild
import Once.LinCore.ExtOps
import Once.LinCore.CoreOptL
import Once.LinCore.CoreOptOps
import Once.LinCore.VImgEq
import Once.LinCore.ExprImage
import Once.LinCore.ApexImageV
import Once.IR
import Once.IRTy

module Once.LinCore.VExtMiss {o : CanonicalName} {B : Backend} (A : ArchSim o B) (tbl : List IRFun)
       (ir : Once.IR.IR Once.IRTy.Unit Once.IRTy.Unit)
       (bf : Once.LinCore.ExprBuild.Bridged (fs-numerics (ArchSim.FS A)) (Interp.sig (FrameSemantics.fs-interp (ArchSim.FS A))) tbl ir)
       (k : ℕ) where

-- (spelled as `VImgFactsV`: one copy of the image module, `VImgEq`'s, every term in place)
module IE = Once.LinCore.VImgEq.G o (ArchSim.FS A) (ArchSim.slot-size A) (ArchSim.word-eq A)
              (Once.LinCore.CoreOptL.optDefs (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.ETProg.defs (Once.LinCore.ExprBuild.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.Bridged.tl bf))))
              (Once.LinCore.CoreOptL.opt (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.mainCore (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.ETProg.rs (Once.LinCore.ExprBuild.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.Bridged.tl bf))) (Once.LinCore.ExprBuild.Bridged.mpm bf)))
              k (Backend.reg-ops B)
module IP = IE.IP
module IO = IE.IO

private
  -- a lowered op: itself, or a comparison's block (internal)
  opSig-ext : ∀ (s : Once.LinCore.Core.Sig (fs-numerics (ArchSim.FS A))) (m : Maybe (CmpAt (Once.LinCore.Core.Sig.sA s)))
            → ExtOK (Once.LinCore.Core.Sig.info s)
            → ExtOK (Once.LinCore.Core.Sig.info (Once.LinCore.Lower.opSig (fs-numerics (ArchSim.FS A)) bw s m))
  opSig-ext s nothing          h = h
  opSig-ext s (just (int-c c)) h ()
  opSig-ext s (just (flt-c c)) h ()

  -- ★ every op call of the room-checked image: an external one is named no block's symbol
  calls-ok : ExtNames (Interp.sig (FrameSemantics.fs-interp (ArchSim.FS A)))
           → ∀ {X Y} (si : SigOpInfo X Y) → instr-sigop si ∈ room-checks IP.image → ExtOK si
  calls-ok ex si m =
    subst (λ t → ExtOK (Once.LinCore.Core.Sig.info t)) (sym (proj₂ (proj₂ (IO.sigops si m))))
      (opSig-ext (proj₁ (IO.sigops si m)) (Once.LinCore.Lower.cmpOf (fs-numerics (ArchSim.FS A)) bw (proj₁ (IO.sigops si m)))
        (Once.LinCore.ExtOps.Table.ext-ok (fs-numerics (ArchSim.FS A)) bw (Interp.sig (FrameSemantics.fs-interp (ArchSim.FS A))) ex
          (Once.LinCore.ExprBuild.Bridged.tl bf) (Once.LinCore.ExprBuild.Bridged.sd bf) (Once.LinCore.ExprBuild.Bridged.mpm bf)
          (Once.LinCore.CoreOptOps.ops-opt (fs-numerics (ArchSim.FS A)) bw
            (Once.LinCore.ExprBuild.ETProg.defs (Once.LinCore.ExprBuild.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.Bridged.tl bf)))
            (Once.LinCore.ExprBuild.mainCore (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.ETProg.rs (Once.LinCore.ExprBuild.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.Bridged.tl bf))) (Once.LinCore.ExprBuild.Bridged.mpm bf))
            (proj₁ (proj₂ (IO.sigops si m))))))

  -- the compiler's image is `VImgEq`'s (`VImgFactsV.factsV`'s `image-eq`, the other way)
  img≡ : IP.image ≡ Once.LinCore.ApexImageV.imageV A tbl ir bf k
  img≡ = trans {i = IP.image} {j = Once.LinCore.ExprImage.imageV (fs-numerics (ArchSim.FS A)) (Backend.reg-ops B) k (Once.LinCore.CoreOptL.optDefs (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.ETProg.defs (Once.LinCore.ExprBuild.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.Bridged.tl bf)))) (Once.LinCore.CoreOptL.opt (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.mainCore (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.ETProg.rs (Once.LinCore.ExprBuild.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.Bridged.tl bf))) (Once.LinCore.ExprBuild.Bridged.mpm bf)))}
                 {k = Once.LinCore.ApexImageV.imageV A tbl ir bf k} IE.image≡ refl

-- ★★ THE `--vcode` IMAGE'S EXTERNAL OPS MISS ITS FILE'S ARITH TABLE (`VTopRoute.ExtMissV A tbl ir bf k`, unfolded)
ext-missV : BlockEnvSound A → ExtNames (Interp.sig (FrameSemantics.fs-interp (ArchSim.FS A)))
          → ExtMiss (ArchSim.FS A) (ArchSim.block-env A (file-table (Backend.payload B) (Once.LinCore.ApexImageV.bsV A tbl ir bf)))
                    (room-checks (Once.LinCore.ApexImageV.imageV A tbl ir bf k))
ext-missV bes ex =
  subst (λ im → ExtMiss (ArchSim.FS A) (ArchSim.block-env A (file-table (Backend.payload B) (Once.LinCore.ApexImageV.bsV A tbl ir bf))) (room-checks im))
        {IP.image} {Once.LinCore.ApexImageV.imageV A tbl ir bf k} img≡
        (ext-miss A bes (Once.LinCore.ApexImageV.bsV A tbl ir bf) (room-checks IP.image) (calls-ok ex))
