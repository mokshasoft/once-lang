-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Image.Facts — plan 0.159 (D743 item 7, D748; P1): ★ THE --vcode IMAGE'S FACTS
-- (`VCode.Apex.Image.ImgFactsV`) of an image emitted from a covered program (`VCode.Passes.Compiled`: `c`, `ok`) whose
-- ops are the optimised core's (`ops`): `VCode.Image.OfProgram`'s, at the bridge's table.
--
--   * `named-op`, `sym-inv`: at the original core's universe (the table's, `Compile.ImageAndFile.blocksAt`), its ops
--     covering the optimised core's (`CoreOpt.LentOpsKept.ops-core`), canonical (`OpsDeclared.Table.decl-ok`, D464);
--   * `image-eq`: the image's equation, so nothing here names the compiler's image (D700).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Name using (CanonicalName)
open import Once.Adequacy.ArchCorrectness.Interface using (ArchSim; module ArchSim)
open import Once.Target.Backend using (Backend; module Backend)
open import Data.Nat.Base using (ℕ)
open import Data.Bool.Base using (Bool; true)
open import Data.List.Base using (List)
open import Data.Product.Base using (proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; trans)
open import Once.CCC.Machine.SMCore using (AbstractTrace; module RegOps)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi; module FrameSemantics)
open import Once.IR.Semantics.Trace using (module Interp)
open import Once.Denotation.Program using (IRFun)
open import Once.LinCore.Compile.Loader using (bw)
open import Once.LinCore.VCode.Apex.Image using (ImgFactsV)
import Once.LinCore.Compile.Loader
import Once.LinCore.Image.Universe
import Once.LinCore.Bridge.Program.Build
import Once.LinCore.Bridge.Program.OpsDeclared
import Once.LinCore.CoreOpt.Pipeline
import Once.LinCore.CoreOpt.LentOpsKept
import Once.LinCore.ImageSyms
import Once.LinCore.VCode.Compile.Emit
import Once.LinCore.Compile.ImageAndFile
import Once.IR
import Once.IRTy
import Once.CCC.Codegen.AllocExpandClasses

import Once.LinCore.VCode.Image.EveryInstruction
import Once.LinCore.VCode.Image.OfProgram
import Once.LinCore.VCode.Image.ProgramVia
import Once.LinCore.VCode.Image.Ops
import Once.LinCore.VCode.Passes.Compiled

module Once.LinCore.VCode.Image.Facts {o : CanonicalName} {B : Backend} (A : ArchSim o B) (tbl : List IRFun)
       (ir : Once.IR.IR Once.IRTy.Unit Once.IRTy.Unit)
       (bf : Once.LinCore.Bridge.Program.Build.Bridged (fs-numerics (ArchSim.FS A)) (Interp.sig (FrameSemantics.fs-interp (ArchSim.FS A))) tbl ir)
       (k : ℕ) (inl : Bool) (al : Once.CCC.Codegen.AllocExpandClasses.Alloc) where

-- (every term spelled in place: a named alias is compared by unfolding into the lowering, D700)

module _ {im : AbstractTrace} (c : Once.LinCore.VCode.Passes.Compiled.Compiled (ArchSim.FS A) k (Once.LinCore.Compile.ImageAndFile.opsAt (fs-numerics (ArchSim.FS A)) inl al (Backend.reg-ops B)) im)
         (ok : Once.LinCore.VCode.Passes.Compiled.PushCovered (ArchSim.FS A) c)
         (ops : Once.LinCore.VCode.Image.Ops.OpsIn (fs-numerics (ArchSim.FS A)) bw {ArchSim.FS A} (Once.LinCore.Image.Universe.univ (fs-numerics (ArchSim.FS A)) bw (Once.LinCore.CoreOpt.Pipeline.coreDefs (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf)))) (Once.LinCore.CoreOpt.Pipeline.coreTm (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.mainCore (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.rs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf)))) (Once.LinCore.VCode.Passes.Compiled.Compiled.mainF c) (Once.LinCore.VCode.Passes.Compiled.Compiled.VP c)) where

  factsV : (RegOps.mem-opnd (Backend.reg-ops B) ≡ true → FrameSemantics.fs-memop (ArchSim.FS A) ≡ true) → (RegOps.imm-opnd (Backend.reg-ops B) ≡ true → FrameSemantics.fs-immop (ArchSim.FS A) ≡ true)
         → ImgFactsV A tbl ir bf inl im
             (Once.LinCore.VCode.Compile.Emit.EmitAt.Prog.frOf (fs-numerics (ArchSim.FS A)) Once.LinCore.Compile.Loader.ldConst k (Once.LinCore.Compile.ImageAndFile.opsAt (fs-numerics (ArchSim.FS A)) inl al (Backend.reg-ops B)) (Once.LinCore.VCode.Passes.Compiled.Compiled.H c) (Once.LinCore.VCode.Passes.Compiled.Compiled.free c) (Once.LinCore.VCode.Passes.Compiled.Compiled.mainF c))
             (Once.LinCore.VCode.Image.ProgramVia.Image.tailR (fs-numerics (ArchSim.FS A)) (fs-ffi (ArchSim.FS A)) bw {ArchSim.FS A} Once.LinCore.Compile.Loader.ldConst (Once.LinCore.VCode.Image.EveryInstruction.ld-loader (fs-numerics (ArchSim.FS A)) {ArchSim.FS A}) k (Once.LinCore.Compile.ImageAndFile.opsAt (fs-numerics (ArchSim.FS A)) inl al (Backend.reg-ops B)) (Once.LinCore.VCode.Passes.Compiled.Compiled.H c) (Once.LinCore.VCode.Passes.Compiled.Compiled.free c) (Once.LinCore.VCode.Passes.Compiled.Compiled.mainF c) (Once.LinCore.VCode.Passes.Compiled.Compiled.VP c))
  factsV mo io = record
    { image-eq = Once.LinCore.VCode.Passes.Compiled.Compiled.imageR c
    ; emitted  = OP.emitted (ArchSim.align-eq A)
    ; named-op = OP.Ops.named-op (Once.LinCore.Image.Universe.univ (fs-numerics (ArchSim.FS A)) bw (Once.LinCore.CoreOpt.Pipeline.coreDefs (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf)))) (Once.LinCore.CoreOpt.Pipeline.coreTm (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.mainCore (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.rs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf)))) ops (Once.LinCore.Image.Universe.univ (fs-numerics (ArchSim.FS A)) bw (Once.LinCore.CoreOpt.Pipeline.coreDefs (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf)))) (Once.LinCore.CoreOpt.Pipeline.coreTm (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.mainCore (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.rs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf)))) (λ m → m)
                   (λ m → proj₂ (Once.LinCore.Bridge.Program.OpsDeclared.Table.decl-tab (fs-numerics (ArchSim.FS A)) bw (Interp.sig (FrameSemantics.fs-interp (ArchSim.FS A))) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf) (Once.LinCore.Bridge.Program.Build.Bridged.sd bf) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf) (Once.LinCore.CoreOpt.LentOpsKept.ops-core (fs-numerics (ArchSim.FS A)) bw (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.mainCore (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.rs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf)) m)))
    ; no-lrec  = OP.no-lrec
    ; no-srec  = OP.no-srec
    ; no-list  = OP.no-list
    ; sym-inv  = OP.Ops.R.sym-inv (Once.LinCore.Image.Universe.univ (fs-numerics (ArchSim.FS A)) bw (Once.LinCore.CoreOpt.Pipeline.coreDefs (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf)))) (Once.LinCore.CoreOpt.Pipeline.coreTm (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.mainCore (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.rs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf)))) ops (Once.LinCore.Image.Universe.univ (fs-numerics (ArchSim.FS A)) bw (Once.LinCore.CoreOpt.Pipeline.coreDefs (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf)))) (Once.LinCore.CoreOpt.Pipeline.coreTm (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.mainCore (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.rs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf)))) (λ m → m)
                   (λ m → proj₂ (Once.LinCore.Bridge.Program.OpsDeclared.Table.decl-tab (fs-numerics (ArchSim.FS A)) bw (Interp.sig (FrameSemantics.fs-interp (ArchSim.FS A))) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf) (Once.LinCore.Bridge.Program.Build.Bridged.sd bf) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf) (Once.LinCore.CoreOpt.LentOpsKept.ops-core (fs-numerics (ArchSim.FS A)) bw (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.mainCore (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.rs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf)) m)))
    ; alloc-to = OP.alloc-to
    ; core-fit = OP.core-fit mo io }
    where module OP = Once.LinCore.VCode.Image.OfProgram.P o (ArchSim.FS A) (ArchSim.slot-size A) (ArchSim.word-eq A) bw Once.LinCore.Compile.Loader.ldConst (Once.LinCore.VCode.Image.EveryInstruction.ld-loader (fs-numerics (ArchSim.FS A)) {ArchSim.FS A}) k (Once.LinCore.Compile.ImageAndFile.opsAt (fs-numerics (ArchSim.FS A)) inl al (Backend.reg-ops B)) (Once.LinCore.VCode.Passes.Compiled.Compiled.H c) (Once.LinCore.VCode.Passes.Compiled.Compiled.free c) (Once.LinCore.VCode.Passes.Compiled.Compiled.N c) (Once.LinCore.VCode.Passes.Compiled.Compiled.mainF c) (Once.LinCore.VCode.Passes.Compiled.Compiled.VP c) ok
