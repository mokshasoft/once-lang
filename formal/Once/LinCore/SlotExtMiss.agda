-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.SlotExtMiss — plan 0.159 (D752): ★ THE SLOT PATH'S
-- `ext-miss`, PROVED: `ArchCorrectness.CoreOwed.<arch>.ext-miss`'s statement
-- (`ExtMiss FS (Apex.NewImage.env … (Chosen.apex …)) (Apex.NewImage.P′ …)`,
-- here unfolded: the table of `ExprImage.blocksAt`, the room-checked image
-- of `ApexImage.apexCore` at `Chosen.apex`), with the world's name premise
-- (`ExtNames`) and the arch's table reading only its keys
-- (`ExtMissG.BlockEnvSound`; per arch `Target/<arch>/ExtMissArch.bes`).
-- Not wired (D752: `CoreOwed`'s postulates go when it is).
--
-- As `VExtMiss` for `--vcode`: every op call of the room-checked slot image
-- is an op of the bridge's program's universe, lowered (`ImageAll.sigops`
-- at `ApexSlot.At`'s `IA`, whose universe is `FlatTop`'s `Program.U ds f₀`,
-- the one `ExprOps.Table.decl-ok` and `ExtOps.Table.ext-ok` read), so its
-- external calls are named no block's symbol (`ExtMissG.ext-miss`). The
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
open import Once.LinCore.Loader using (bw)
open import Once.LinCore.ExtNames using (ExtNames; ExtOK)
open import Once.LinCore.ExtMissG using (BlockEnvSound; ext-miss)
import Once.LinCore.Core
import Once.LinCore.Lower
import Once.LinCore.ExprBuild
import Once.LinCore.ExtOps
import Once.LinCore.ExprImage
import Once.LinCore.ApexImage
import Once.LinCore.ApexSlot
import Once.LinCore.Chosen
import Once.IR
import Once.IRTy

module Once.LinCore.SlotExtMiss (o : CanonicalName) {B : Backend} (A : ArchSim o B) (tbl : List IRFun)
       (ir : Once.IR.IR Once.IRTy.Unit Once.IRTy.Unit)
       (bf : Once.LinCore.ExprBuild.Bridged (fs-numerics (ArchSim.FS A)) (Interp.sig (FrameSemantics.fs-interp (ArchSim.FS A))) tbl ir) where

module SA = Once.LinCore.ApexSlot.At o A tbl ir bf

private
  -- a lowered op: itself, or a comparison's block (internal)
  opSig-ext : ∀ (s : Once.LinCore.Core.Sig (fs-numerics (ArchSim.FS A))) (m : Maybe (CmpAt (Once.LinCore.Core.Sig.sA s)))
            → ExtOK (Once.LinCore.Core.Sig.info s)
            → ExtOK (Once.LinCore.Core.Sig.info (Once.LinCore.Lower.opSig (fs-numerics (ArchSim.FS A)) bw s m))
  opSig-ext s nothing          h = h
  opSig-ext s (just (int-c c)) h ()
  opSig-ext s (just (flt-c c)) h ()

  -- ★ every op call of the room-checked slot image: an external one is named no block's symbol
  calls-ok : ExtNames (Interp.sig (FrameSemantics.fs-interp (ArchSim.FS A)))
           → ∀ {X Y} (si : SigOpInfo X Y) → instr-sigop si ∈ room-checks (Once.LinCore.ApexImage.ApexImage.image (Once.LinCore.Chosen.apex o A tbl ir bf))
           → ExtOK si
  calls-ok ex si m =
    subst (λ t → ExtOK (Once.LinCore.Core.Sig.info t)) (sym (proj₂ (proj₂ (SA.IA.sigops si m))))
      (opSig-ext (proj₁ (SA.IA.sigops si m)) (Once.LinCore.Lower.cmpOf (fs-numerics (ArchSim.FS A)) bw (proj₁ (SA.IA.sigops si m)))
        (Once.LinCore.ExtOps.Table.ext-ok (fs-numerics (ArchSim.FS A)) bw (Interp.sig (FrameSemantics.fs-interp (ArchSim.FS A))) ex
          (Once.LinCore.ExprBuild.Bridged.tl bf) (Once.LinCore.ExprBuild.Bridged.sd bf) (Once.LinCore.ExprBuild.Bridged.mpm bf)
          (proj₁ (proj₂ (SA.IA.sigops si m)))))

-- ★★ THE SLOT IMAGE'S EXTERNAL OPS MISS ITS FILE'S ARITH TABLE (`CoreOwed.ext-miss`'s statement, unfolded)
ext-miss-slot : BlockEnvSound A → ExtNames (Interp.sig (FrameSemantics.fs-interp (ArchSim.FS A)))
              → ExtMiss (ArchSim.FS A)
                        (ArchSim.block-env A (file-table (Backend.payload B) (Once.LinCore.ExprImage.blocksAt (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.Bridged.tl bf) (Once.LinCore.ExprBuild.Bridged.mpm bf))))
                        (room-checks (Once.LinCore.ApexImage.ImageCore.image (Once.LinCore.ApexImage.apexCore A tbl ir bf (Once.LinCore.Chosen.apex o A tbl ir bf))))
ext-miss-slot bes ex =
  subst (λ im → ExtMiss (ArchSim.FS A)
                        (ArchSim.block-env A (file-table (Backend.payload B) (Once.LinCore.ExprImage.blocksAt (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.Bridged.tl bf) (Once.LinCore.ExprBuild.Bridged.mpm bf))))
                        (room-checks im))
        {Once.LinCore.ApexImage.ApexImage.image (Once.LinCore.Chosen.apex o A tbl ir bf)}
        {Once.LinCore.ApexImage.ImageCore.image (Once.LinCore.ApexImage.apexCore A tbl ir bf (Once.LinCore.Chosen.apex o A tbl ir bf))}
        (sym (Once.LinCore.ApexImage.apexCore-image A tbl ir bf (Once.LinCore.Chosen.apex o A tbl ir bf)))
        (ext-miss A bes (Once.LinCore.ExprImage.blocksAt (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.Bridged.tl bf) (Once.LinCore.ExprBuild.Bridged.mpm bf))
                  (room-checks (Once.LinCore.ApexImage.ApexImage.image (Once.LinCore.Chosen.apex o A tbl ir bf))) (calls-ok ex))
