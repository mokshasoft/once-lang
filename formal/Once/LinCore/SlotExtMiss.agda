-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.SlotExtMiss — plan 0.159 (D752): ★ THE SLOT PATH'S
-- `ext-miss`, PROVED: `ArchCorrectness.CoreOwed.<arch>.ext-miss`'s statement
-- (`ExtMiss FS (Apex.Arch.Image.NewImage.env … (Chosen.apex …)) (Apex.Arch.Image.NewImage.P′ …)`,
-- here unfolded: the table of `Compile.ImageAndFile.blocksAt`, the room-checked image
-- of `Apex.ImageInterface.apexCore` at `Chosen.apex`), given the arch's table reading
-- only its keys (`Apex.ExternalMiss.BlockEnvSound`; per arch
-- `Target/<arch>/ExtMissArch.bes`); the external ops are named by the
-- program's references, word names (`Bridge.Program.ExternalNames.word-nb`, D753 amended).
-- `CoreOwed` is it, at each arch.
--
-- As `VCode.Image.ExternalMiss` for `--vcode`: every op call of the room-checked slot image
-- is an op of the bridge's program's universe, lowered (`ImageAll.sigops`
-- at `ApexSlot.At`'s `IA`, whose universe is `FlatTop`'s `Program.U ds f₀`,
-- the one `Bridge.Program.OpsDeclared.Table.decl-ok` and `Bridge.Program.ExternalOps.Table.ext-ok` read), so its
-- external calls are named no block's symbol (`Apex.ExternalMiss.ext-miss`). The
-- route's record is opaque (`apexCore`): moved along `apexCore-image`.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Name using (CanonicalName)
open import Once.Adequacy.ArchCorrectness.Interface using (ArchSim; module ArchSim; ExtMiss)
open import Once.Target.Backend using (Backend; module Backend; file-table)
open import Data.List using (List)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi; module FrameSemantics)
open import Once.CCC.Machine.SMCore using (instr-sigop)
open import Once.CCC.Codegen.RoomChecks using (room-checks)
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
import Once.LinCore.Compile.ImageAndFile
import Once.LinCore.Apex.ImageInterface
import Once.LinCore.ApexSlot
import Once.LinCore.Chosen
import Once.IR
import Once.IRTy

module Once.LinCore.SlotExtMiss (o : CanonicalName) {B : Backend} (A : ArchSim o B)
       (rd : Once.LinCore.ApexSlot.SlotRounded o A) (tbl : List IRFun)
       (ir : Once.IR.IR Once.IRTy.Unit Once.IRTy.Unit)
       (bf : Once.LinCore.Bridge.Program.Build.Bridged (fs-numerics (ArchSim.FS A)) (Interp.sig (FrameSemantics.fs-interp (ArchSim.FS A))) tbl ir) where

module SA = Once.LinCore.ApexSlot.At o A tbl ir bf

private
  -- a lowered op: itself, or a comparison's block (internal)
  opSig-ext : ∀ (s : Once.LinCore.Core.Syntax.Sig (fs-numerics (ArchSim.FS A))) (m : Maybe (CmpAt (Once.LinCore.Core.Syntax.Sig.sA s)))
            → ExtOK (Interp.sig (FrameSemantics.fs-interp (ArchSim.FS A))) (Once.LinCore.Core.Syntax.Sig.info s)
            → ExtOK (Interp.sig (FrameSemantics.fs-interp (ArchSim.FS A))) (Once.LinCore.Core.Syntax.Sig.info (Once.LinCore.Lower.opSig (fs-numerics (ArchSim.FS A)) bw s m))
  opSig-ext s nothing          h = h
  opSig-ext s (just (int-c c)) h ()
  opSig-ext s (just (flt-c c)) h ()

  -- ★ every op call of the room-checked slot image: an external one is named no block's symbol
  calls-ok : ∀ {X Y} (si : SigOpInfo X Y) → instr-sigop si ∈ room-checks (Once.LinCore.Apex.ImageInterface.ApexImage.image (Once.LinCore.Chosen.apex o A rd tbl ir bf))
           → ExtOK (Interp.sig (FrameSemantics.fs-interp (ArchSim.FS A))) si
  calls-ok si m =
    subst (λ t → ExtOK (Interp.sig (FrameSemantics.fs-interp (ArchSim.FS A))) (Once.LinCore.Core.Syntax.Sig.info t)) (sym (proj₂ (proj₂ (SA.IA.sigops si m))))
      (opSig-ext (proj₁ (SA.IA.sigops si m)) (Once.LinCore.Lower.cmpOf (fs-numerics (ArchSim.FS A)) bw (proj₁ (SA.IA.sigops si m)))
        (Once.LinCore.Bridge.Program.ExternalOps.Table.ext-ok (fs-numerics (ArchSim.FS A)) bw (Interp.sig (FrameSemantics.fs-interp (ArchSim.FS A)))
          (Once.LinCore.Bridge.Program.Build.Bridged.tl bf) (Once.LinCore.Bridge.Program.Build.Bridged.sd bf) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf) (Once.LinCore.Bridge.Program.Build.Bridged.mf bf)
          (proj₁ (proj₂ (SA.IA.sigops si m)))))

-- ★★ THE SLOT IMAGE'S EXTERNAL OPS MISS ITS FILE'S ARITH TABLE (`CoreOwed.ext-miss`'s statement, unfolded)
ext-miss-slot : BlockEnvSound A
              → ExtMiss (ArchSim.FS A)
                        (ArchSim.block-env A (file-table (Backend.payload B) (Once.LinCore.Compile.ImageAndFile.blocksAt (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf))))
                        (room-checks (Once.LinCore.Apex.ImageInterface.ImageCore.image (Once.LinCore.Apex.ImageInterface.apexCore A tbl ir bf (Once.LinCore.Chosen.apex o A rd tbl ir bf))))
ext-miss-slot bes =
  subst (λ im → ExtMiss (ArchSim.FS A)
                        (ArchSim.block-env A (file-table (Backend.payload B) (Once.LinCore.Compile.ImageAndFile.blocksAt (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf))))
                        (room-checks im))
        {Once.LinCore.Apex.ImageInterface.ApexImage.image (Once.LinCore.Chosen.apex o A rd tbl ir bf)}
        {Once.LinCore.Apex.ImageInterface.ImageCore.image (Once.LinCore.Apex.ImageInterface.apexCore A tbl ir bf (Once.LinCore.Chosen.apex o A rd tbl ir bf))}
        (sym (Once.LinCore.Apex.ImageInterface.apexCore-image A tbl ir bf (Once.LinCore.Chosen.apex o A rd tbl ir bf)))
        (ext-miss A bes (Once.LinCore.Compile.ImageAndFile.blocksAt (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf))
                  (room-checks (Once.LinCore.Apex.ImageInterface.ApexImage.image (Once.LinCore.Chosen.apex o A rd tbl ir bf))) calls-ok)
