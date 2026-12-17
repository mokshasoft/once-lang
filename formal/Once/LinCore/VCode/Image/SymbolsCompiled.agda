-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Image.SymbolsCompiled (was `VImgSymT`, T4b) — plan 0.159 (D743 item 7, D535): ★ THE --vcode
-- IMAGE'S SYMBOL INVARIANTS FOR THE COMPILED PROGRAM, in the spelling
-- `VCode.Top.ImageFacts.factsT` takes (`VCode.Image.Facts.IP`'s main and program, the table's
-- blocks `VCode.Apex.Image.bsV`): `VCode.Image.SymbolsSpelling.G.sym` at the optimised core
-- (`CoreOpt.Pipeline`'s passes over the bridge's table and main), the universe
-- the file's blocks are of the original core's (`Image.Universe.univ`), its ops
-- covering the optimised core's (`CoreOpt.LentOpsKept.ops-core`), canonical
-- (`Bridge.Program.OpsDeclared.Table.decl-ok`, D464), as `VCode.Image.Facts`'s `named-op`.
-- Over a variable `ArchSim` and bridge (D700); every term spelled in place.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Name using (CanonicalName)
open import Once.Adequacy.ArchCorrectness.Interface using (ArchSim; module ArchSim)
open import Once.Target.Backend using (Backend; module Backend)
open import Data.Nat.Base using (ℕ)
open import Data.Bool.Base using (Bool)
open import Data.List.Base using (List)
open import Data.Product.Base using (proj₂)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi; module FrameSemantics)
open import Once.IR.Semantics.Trace using (module Interp)
open import Once.Denotation.Program using (IRFun)
open import Once.LinCore.Compile.Loader using (bw)
import Once.LinCore.Compile.Loader
import Once.LinCore.Image.Universe
import Once.LinCore.Bridge.Program.Build
import Once.LinCore.Compile.ImageAndFile
import Once.LinCore.Bridge.Program.OpsDeclared
import Once.LinCore.CoreOpt.Pipeline
import Once.LinCore.CoreOpt.LentOpsKept
import Once.LinCore.ImageSyms
import Once.LinCore.VCode.Apex.Image
import Once.LinCore.VCode.Compile.Emit
import Once.LinCore.VCode.Image.EveryInstruction
import Once.LinCore.VCode.Image.Facts
import Once.LinCore.VCode.Image.SymbolsSpelling
import Once.IR
import Once.IRTy
import Once.CCC.Codegen.AllocExpandClasses

module Once.LinCore.VCode.Image.SymbolsCompiled {o : CanonicalName} {B : Backend} (A : ArchSim o B) (tbl : List IRFun)
       (ir : Once.IR.IR Once.IRTy.Unit Once.IRTy.Unit)
       (bf : Once.LinCore.Bridge.Program.Build.Bridged (fs-numerics (ArchSim.FS A)) (Interp.sig (FrameSemantics.fs-interp (ArchSim.FS A))) tbl ir)
       (k : ℕ) (inl : Bool) (al : Once.CCC.Codegen.AllocExpandClasses.Alloc) where

-- ★★ the compiled program's `--vcode` image: its symbol invariants (D535), at main's budget and the image
-- past its start (`VCode.Top.ImageFacts.factsT`'s argument)
symT : Once.LinCore.ImageSyms.Inv.SymInv (fs-numerics (ArchSim.FS A)) (fs-ffi (ArchSim.FS A)) bw {(ArchSim.FS A)} (Once.LinCore.VCode.Apex.Image.bsV A tbl ir bf)
         (Once.LinCore.VCode.Compile.Emit.EmitAt.Prog.frOf (fs-numerics (ArchSim.FS A)) Once.LinCore.Compile.Loader.ldConst k (Once.LinCore.Compile.ImageAndFile.opsAt (fs-numerics (ArchSim.FS A)) inl al (Backend.reg-ops B)) (Once.LinCore.VCode.Image.Facts.IP.free A tbl ir bf k inl al) (Once.LinCore.VCode.Image.Facts.IP.mainV A tbl ir bf k inl al))
         (Once.LinCore.VCode.Image.EveryInstruction.Forms.tailOf (fs-numerics (ArchSim.FS A)) {(ArchSim.FS A)} Once.LinCore.Compile.Loader.ldConst k (Once.LinCore.Compile.ImageAndFile.opsAt (fs-numerics (ArchSim.FS A)) inl al (Backend.reg-ops B)) (Once.LinCore.VCode.Image.Facts.IP.free A tbl ir bf k inl al) (Once.LinCore.VCode.Image.Facts.IP.mainV A tbl ir bf k inl al) (Once.LinCore.VCode.Image.Facts.IP.VP A tbl ir bf k inl al))
symT = Once.LinCore.VCode.Image.SymbolsSpelling.G.sym o (ArchSim.FS A) (ArchSim.slot-size A) (ArchSim.word-eq A)
  (Once.LinCore.CoreOpt.Pipeline.coreDefs (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))))
  (Once.LinCore.CoreOpt.Pipeline.coreTm (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.mainCore (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.rs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf)))
  k (Once.LinCore.Compile.ImageAndFile.opsAt (fs-numerics (ArchSim.FS A)) inl al (Backend.reg-ops B))
  -- the file's blocks: the original core's universe
  (Once.LinCore.Image.Universe.univ (fs-numerics (ArchSim.FS A)) bw (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.mainCore (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.rs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf)))
  -- its ops cover the optimised core's
  (Once.LinCore.CoreOpt.LentOpsKept.ops-core (fs-numerics (ArchSim.FS A)) bw (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.mainCore (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.rs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf)))
  -- canonical
  (λ m → proj₂ (Once.LinCore.Bridge.Program.OpsDeclared.Table.decl-ok (fs-numerics (ArchSim.FS A)) bw (Interp.sig (FrameSemantics.fs-interp (ArchSim.FS A))) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf) (Once.LinCore.Bridge.Program.Build.Bridged.sd bf) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf) m))
