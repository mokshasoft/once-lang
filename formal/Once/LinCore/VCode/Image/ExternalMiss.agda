-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Image.ExternalMiss (was `VExtMiss`, T4b) — plan 0.159 (D752): ★ THE `--vcode` IMAGE'S
-- EXTERNAL OPS MISS ITS FILE'S ARITH TABLE (`VCode.Top.Route.ExtMissV`), at any
-- `ArchSim` whose table reads only its keys (the external ops are named by
-- the program's references, word names: `Bridge.Program.ExternalNames.word-nb`, D753 amended).
--
-- Every op call of the room-checked image is an op of the optimised core's
-- universe, lowered (`VCode.Image.Owed.P.sigops`: itself, or a comparison's block,
-- `Lower.opSig`), hence of the bridge's program's (`CoreOpt.LentOpsKept.ops-core`),
-- whose external ops are named as declared (`Bridge.Program.ExternalOps.Table.ext-ok`); so
-- each external call's symbol is no block's, and the table misses it
-- (`Apex.ExternalMiss.ext-miss`). The image is `VCode.Image.Equation.G`'s at the compiler's
-- evidence, moved to `VCode.Apex.Image.imageV` along `image≡` (as
-- `VCode.Image.Facts.factsV`'s `image-eq`). Over variables (D700).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Name using (CanonicalName)
open import Once.Adequacy.ArchCorrectness.Interface using (ArchSim; module ArchSim; ExtMiss)
open import Once.Target.Backend using (Backend; module Backend; file-table)
open import Data.Nat.Base using (ℕ)
open import Data.Bool.Base using (Bool)
open import Data.List.Base using (List)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; subst)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; module FrameSemantics)
open import Once.CCC.Machine.SMCore using (instr-sigop)
open import Once.CCC.Codegen.RoomChecks using (module Rooms)
open import Once.IR.Semantics.Trace using (module Interp)
open import Once.Denotation.Program using (IRFun)
open import Once.SigOp.Info using (SigOpInfo)
open import Once.Arith.SigOp.Compare using (CmpAt; int-c; flt-c)
open import Once.LinCore.Compile.Loader using (bw)
open import Once.LinCore.Bridge.Program.ExternalNames using (ExtOK)
open import Once.LinCore.Apex.ExternalMiss using (BlockEnvSound; ext-miss)
import Once.LinCore.Core.Syntax
import Once.LinCore.Lower
import Once.LinCore.Bridge.Program.Build
import Once.LinCore.Bridge.Program.ExternalOps
import Once.LinCore.CoreOpt.Pipeline
import Once.LinCore.CoreOpt.LentOpsKept
import Once.LinCore.VCode.Image.Equation
import Once.LinCore.Compile.ImageAndFile
import Once.LinCore.VCode.Apex.Image
import Once.IR
import Once.IRTy
import Once.CCC.Codegen.AllocExpandClasses

module Once.LinCore.VCode.Image.ExternalMiss {o : CanonicalName} {B : Backend} (A : ArchSim o B) (tbl : List IRFun)
       (ir : Once.IR.IR Once.IRTy.Unit Once.IRTy.Unit)
       (bf : Once.LinCore.Bridge.Program.Build.Bridged (fs-numerics (ArchSim.FS A)) (Interp.sig (FrameSemantics.fs-interp (ArchSim.FS A))) tbl ir)
       (k : ℕ) (inl : Bool) (al : Once.CCC.Codegen.AllocExpandClasses.Alloc) where

-- (spelled as `VCode.Image.Facts`: one copy of the image module, `VCode.Image.Equation`'s, every term in place)
private
  module IE = Once.LinCore.VCode.Image.Equation.G o (ArchSim.FS A) (ArchSim.slot-size A) (ArchSim.word-eq A)
                (Once.LinCore.CoreOpt.Pipeline.coreDefs (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))))
                (Once.LinCore.CoreOpt.Pipeline.coreTm (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.mainCore (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.rs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf)))
                k (Once.LinCore.Compile.ImageAndFile.opsAt (fs-numerics (ArchSim.FS A)) inl al (Backend.reg-ops B))
  module IP = IE.IP
  module IO = IE.IO

  -- a lowered op: itself, or a comparison's block (internal)
  opSig-ext : ∀ (s : Once.LinCore.Core.Syntax.Sig (fs-numerics (ArchSim.FS A))) (m : Maybe (CmpAt (Once.LinCore.Core.Syntax.Sig.sA s)))
            → ExtOK (Interp.sig (FrameSemantics.fs-interp (ArchSim.FS A))) (Once.LinCore.Core.Syntax.Sig.info s)
            → ExtOK (Interp.sig (FrameSemantics.fs-interp (ArchSim.FS A))) (Once.LinCore.Core.Syntax.Sig.info (Once.LinCore.Lower.opSig (fs-numerics (ArchSim.FS A)) bw s m))
  opSig-ext s nothing          h = h
  opSig-ext s (just (int-c c)) h ()
  opSig-ext s (just (flt-c c)) h ()

  -- ★ every op call of the room-checked image: an external one is named no block's symbol
  calls-ok : ∀ {X Y} (si : SigOpInfo X Y) → instr-sigop si ∈ Rooms.room-checks (FrameSemantics.fs-rooms (ArchSim.FS A)) IP.image → ExtOK (Interp.sig (FrameSemantics.fs-interp (ArchSim.FS A))) si
  calls-ok si m =
    subst (λ t → ExtOK (Interp.sig (FrameSemantics.fs-interp (ArchSim.FS A))) (Once.LinCore.Core.Syntax.Sig.info t)) (sym (proj₂ (proj₂ (IO.sigops si m))))
      (opSig-ext (proj₁ (IO.sigops si m)) (Once.LinCore.Lower.cmpOf (fs-numerics (ArchSim.FS A)) bw (proj₁ (IO.sigops si m)))
        (Once.LinCore.Bridge.Program.ExternalOps.Table.ext-ok (fs-numerics (ArchSim.FS A)) bw (Interp.sig (FrameSemantics.fs-interp (ArchSim.FS A)))
          (Once.LinCore.Bridge.Program.Build.Bridged.tl bf) (Once.LinCore.Bridge.Program.Build.Bridged.sd bf) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf) (Once.LinCore.Bridge.Program.Build.Bridged.mf bf)
          (Once.LinCore.CoreOpt.LentOpsKept.ops-core (fs-numerics (ArchSim.FS A)) bw
            (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf)))
            (Once.LinCore.Bridge.Program.Build.mainCore (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.rs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf))
            (proj₁ (proj₂ (IO.sigops si m))))))

  -- the compiler's image is `VCode.Image.Equation`'s (`VCode.Image.Facts.factsV`'s `image-eq`, the other way)
  img≡ : IP.image ≡ Once.LinCore.VCode.Apex.Image.imageV A tbl ir bf k inl al
  img≡ = trans {i = IP.image} {j = Once.LinCore.Compile.ImageAndFile.imageV (fs-numerics (ArchSim.FS A)) (Once.LinCore.Compile.ImageAndFile.opsAt (fs-numerics (ArchSim.FS A)) inl al (Backend.reg-ops B)) k (Once.LinCore.CoreOpt.Pipeline.coreDefs (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf)))) (Once.LinCore.CoreOpt.Pipeline.coreTm (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.mainCore (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.rs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf)))}
                 {k = Once.LinCore.VCode.Apex.Image.imageV A tbl ir bf k inl al} IE.image≡ refl

-- ★★ THE `--vcode` IMAGE'S EXTERNAL OPS MISS ITS FILE'S ARITH TABLE (`VCode.Top.Route.ExtMissV A tbl ir bf k inl al`, unfolded)
ext-missV : BlockEnvSound A
          → ExtMiss (ArchSim.FS A) (ArchSim.block-env A (file-table (Backend.payload B) (Once.LinCore.VCode.Apex.Image.bsV A tbl ir bf)))
                    (Rooms.room-checks (FrameSemantics.fs-rooms (ArchSim.FS A)) (Once.LinCore.VCode.Apex.Image.imageV A tbl ir bf k inl al))
ext-missV bes =
  subst (λ im → ExtMiss (ArchSim.FS A) (ArchSim.block-env A (file-table (Backend.payload B) (Once.LinCore.VCode.Apex.Image.bsV A tbl ir bf))) (Rooms.room-checks (FrameSemantics.fs-rooms (ArchSim.FS A)) im))
        {IP.image} {Once.LinCore.VCode.Apex.Image.imageV A tbl ir bf k inl al} img≡
        (ext-miss A bes (Once.LinCore.VCode.Apex.Image.bsV A tbl ir bf) (Rooms.room-checks (FrameSemantics.fs-rooms (ArchSim.FS A)) IP.image) calls-ok)
