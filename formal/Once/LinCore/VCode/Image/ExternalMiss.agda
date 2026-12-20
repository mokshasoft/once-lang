-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Image.ExternalMiss — plan 0.159 (D752; P1): ★ THE `--vcode` IMAGE'S EXTERNAL OPS MISS ITS FILE'S
-- ARITH TABLE (`VCode.Top.Route.ExtMissV`), at any `ArchSim` whose table reads only its keys (the external ops are named
-- by the program's references, word names: `Bridge.Program.ExternalNames.word-nb`, D753 amended); for an image emitted
-- from a covered program (`c`, `ok`) whose ops are the optimised core's (`ops`).
--
-- Every op call of the room-checked image is an op of the optimised core's universe, lowered
-- (`VCode.Image.OfProgram.P.Ops.sigops`: itself, or a comparison's block, `Lower.opSig`), hence of the bridge's program's
-- (`CoreOpt.LentOpsKept.ops-core`), whose external ops are named as declared (`Bridge.Program.ExternalOps.Table.ext-tab`);
-- so each external call's symbol is no block's, and the table misses it (`Apex.ExternalMiss.ext-miss`).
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
open import Once.CCC.Machine.SMCore using (AbstractTrace; instr-sigop)
open import Once.CCC.Codegen.RoomChecks using (module Rooms)
open import Once.IR.Semantics.Trace using (module Interp)
open import Once.Denotation.Program using (IRFun)
open import Once.SigOp.Info using (SigOpInfo)
open import Once.Arith.SigOp.Compare using (CmpAt; int-c; flt-c)
open import Once.LinCore.Compile.Loader using (bw)
open import Once.LinCore.Bridge.Program.ExternalNames using (ExtOK)
open import Once.LinCore.Apex.ExternalMiss using (BlockEnvSound; ext-miss)
import Once.LinCore.Core.Syntax
import Once.LinCore.Image.Universe
import Once.LinCore.Lower
import Once.LinCore.Bridge.Program.Build
import Once.LinCore.Bridge.Program.ExternalOps
import Once.LinCore.CoreOpt.Pipeline
import Once.LinCore.CoreOpt.LentOpsKept
import Once.LinCore.Compile.ImageAndFile
import Once.LinCore.VCode.Apex.Image
import Once.IR
import Once.IRTy
import Once.CCC.Codegen.AllocExpandClasses

import Once.LinCore.VCode.Image.EveryInstruction
import Once.LinCore.VCode.Image.OfProgram
import Once.LinCore.VCode.Image.Ops
import Once.LinCore.VCode.Passes.Compiled
import Once.LinCore.VCode.Compile.Emit

module Once.LinCore.VCode.Image.ExternalMiss {o : CanonicalName} {B : Backend} (A : ArchSim o B) (tbl : List IRFun)
       (ir : Once.IR.IR Once.IRTy.Unit Once.IRTy.Unit)
       (bf : Once.LinCore.Bridge.Program.Build.Bridged (fs-numerics (ArchSim.FS A)) (Interp.sig (FrameSemantics.fs-interp (ArchSim.FS A))) tbl ir)
       (k : ℕ) (inl : Bool) (al : Once.CCC.Codegen.AllocExpandClasses.Alloc) where

-- (every term spelled in place: a named alias is compared by unfolding into the lowering, D700)
private
  -- a lowered op: itself, or a comparison's block (internal)
  opSig-ext : ∀ (s : Once.LinCore.Core.Syntax.Sig (fs-numerics (ArchSim.FS A))) (m : Maybe (CmpAt (Once.LinCore.Core.Syntax.Sig.sA s)))
            → ExtOK (Interp.sig (FrameSemantics.fs-interp (ArchSim.FS A))) (Once.LinCore.Core.Syntax.Sig.info s)
            → ExtOK (Interp.sig (FrameSemantics.fs-interp (ArchSim.FS A))) (Once.LinCore.Core.Syntax.Sig.info (Once.LinCore.Lower.opSig (fs-numerics (ArchSim.FS A)) bw s m))
  opSig-ext s nothing          h = h
  opSig-ext s (just (int-c c)) h ()
  opSig-ext s (just (flt-c c)) h ()

module _ {im : AbstractTrace} (c : Once.LinCore.VCode.Passes.Compiled.Compiled (ArchSim.FS A) k (Once.LinCore.Compile.ImageAndFile.opsAt (fs-numerics (ArchSim.FS A)) inl al (Backend.reg-ops B)) im)
         (ok : Once.LinCore.VCode.Passes.Compiled.PushCovered (ArchSim.FS A) c)
         (ops : Once.LinCore.VCode.Image.Ops.OpsIn (fs-numerics (ArchSim.FS A)) bw {ArchSim.FS A} (Once.LinCore.Image.Universe.univ (fs-numerics (ArchSim.FS A)) bw (Once.LinCore.CoreOpt.Pipeline.coreDefs (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf)))) (Once.LinCore.CoreOpt.Pipeline.coreTm (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.mainCore (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.rs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf)))) (Once.LinCore.VCode.Passes.Compiled.Compiled.mainF c) (Once.LinCore.VCode.Passes.Compiled.Compiled.VP c)) where

  private
    module OP = Once.LinCore.VCode.Image.OfProgram.P o (ArchSim.FS A) (ArchSim.slot-size A) (ArchSim.word-eq A) bw Once.LinCore.Compile.Loader.ldConst (Once.LinCore.VCode.Image.EveryInstruction.ld-loader (fs-numerics (ArchSim.FS A)) {ArchSim.FS A}) k (Once.LinCore.Compile.ImageAndFile.opsAt (fs-numerics (ArchSim.FS A)) inl al (Backend.reg-ops B)) (Once.LinCore.VCode.Passes.Compiled.Compiled.H c) (Once.LinCore.VCode.Passes.Compiled.Compiled.free c) (Once.LinCore.VCode.Passes.Compiled.Compiled.N c) (Once.LinCore.VCode.Passes.Compiled.Compiled.mainF c) (Once.LinCore.VCode.Passes.Compiled.Compiled.VP c) ok

    image : AbstractTrace
    image = OP.image

    -- ★ every op call of the room-checked image: an external one is named no block's symbol
    calls-ok : ∀ {X Y} (si : SigOpInfo X Y) → instr-sigop si ∈ Rooms.room-checks (FrameSemantics.fs-rooms (ArchSim.FS A)) image → ExtOK (Interp.sig (FrameSemantics.fs-interp (ArchSim.FS A))) si
    calls-ok si m =
      subst (λ t → ExtOK (Interp.sig (FrameSemantics.fs-interp (ArchSim.FS A))) (Once.LinCore.Core.Syntax.Sig.info t)) (sym (proj₂ (proj₂ (OP.Ops.sigops (Once.LinCore.Image.Universe.univ (fs-numerics (ArchSim.FS A)) bw (Once.LinCore.CoreOpt.Pipeline.coreDefs (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf)))) (Once.LinCore.CoreOpt.Pipeline.coreTm (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.mainCore (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.rs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf)))) ops si m))))
        (opSig-ext (proj₁ (OP.Ops.sigops (Once.LinCore.Image.Universe.univ (fs-numerics (ArchSim.FS A)) bw (Once.LinCore.CoreOpt.Pipeline.coreDefs (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf)))) (Once.LinCore.CoreOpt.Pipeline.coreTm (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.mainCore (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.rs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf)))) ops si m)) (Once.LinCore.Lower.cmpOf (fs-numerics (ArchSim.FS A)) bw (proj₁ (OP.Ops.sigops (Once.LinCore.Image.Universe.univ (fs-numerics (ArchSim.FS A)) bw (Once.LinCore.CoreOpt.Pipeline.coreDefs (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf)))) (Once.LinCore.CoreOpt.Pipeline.coreTm (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.mainCore (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.rs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf)))) ops si m)))
          (Once.LinCore.Bridge.Program.ExternalOps.Table.ext-tab (fs-numerics (ArchSim.FS A)) bw (Interp.sig (FrameSemantics.fs-interp (ArchSim.FS A)))
            (Once.LinCore.Bridge.Program.Build.Bridged.tl bf) (Once.LinCore.Bridge.Program.Build.Bridged.sd bf) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf) (Once.LinCore.Bridge.Program.Build.Bridged.mf bf)
            (Once.LinCore.CoreOpt.LentOpsKept.ops-core (fs-numerics (ArchSim.FS A)) bw
              (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf)))
              (Once.LinCore.Bridge.Program.Build.mainCore (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.rs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf))
              (proj₁ (proj₂ (OP.Ops.sigops (Once.LinCore.Image.Universe.univ (fs-numerics (ArchSim.FS A)) bw (Once.LinCore.CoreOpt.Pipeline.coreDefs (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf)))) (Once.LinCore.CoreOpt.Pipeline.coreTm (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.mainCore (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.rs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf)))) ops si m))))))

  -- ★★ the image's external ops miss its file's arith table (`VCode.Top.Route.ExtMissV`, unfolded, at `im`)
  ext-missV : BlockEnvSound A
            → ExtMiss (ArchSim.FS A) (ArchSim.block-env A (file-table (Backend.payload B) (Once.LinCore.VCode.Apex.Image.bsV A tbl ir bf)))
                      (Rooms.room-checks (FrameSemantics.fs-rooms (ArchSim.FS A)) im)
  ext-missV bes =
    subst (λ im → ExtMiss (ArchSim.FS A) (ArchSim.block-env A (file-table (Backend.payload B) (Once.LinCore.VCode.Apex.Image.bsV A tbl ir bf))) (Rooms.room-checks (FrameSemantics.fs-rooms (ArchSim.FS A)) im))
          (Once.LinCore.VCode.Passes.Compiled.imageP≡ (ArchSim.FS A) c ok)
          (ext-miss A bes (Once.LinCore.VCode.Apex.Image.bsV A tbl ir bf) (Rooms.room-checks (FrameSemantics.fs-rooms (ArchSim.FS A)) image) calls-ok)
