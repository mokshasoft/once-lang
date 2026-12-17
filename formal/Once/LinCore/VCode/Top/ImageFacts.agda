-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Top.ImageFacts (was `VTopFacts`, T4b) — plan 0.159 (D743 item 7, D748, D750's
-- left-over): ★ THE `--vcode` IMAGE'S FACTS AT ANY ARCH, O1–O3
-- DISCHARGED: only the symbol invariants (D535) open.
--
-- `VCode.Image.Facts.factsV` at the shape unit's O1–O3 for the compiled program
-- (its optimised core, `CoreOpt.Pipeline`'s passes over the bridge's table and main),
-- at the compiler's own block evidence (`ProgramW.blocks-all`, spelled as
-- `VCode.Image.Equation` spells it, so the evidence is met syntactically, D748):
--   * O1–O3 `VCode.Top.Obligations.G` (`VCode.Shape.LoweredProgram.W`'s, in `VCode.Image.Equation`'s copy, over a
--     variable program), applied here by module application only.
-- Over a variable `ArchSim` (no Sim cone) and a variable bridge (D700: no
-- concrete program compared). Every term is spelled in place, never named.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Name using (CanonicalName)
open import Once.Adequacy.ArchCorrectness.Interface using (ArchSim; module ArchSim)
open import Once.Target.Backend using (Backend; module Backend)
open import Data.Nat.Base using (ℕ)
open import Data.Bool.Base using (Bool; true)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
open import Once.CCC.Machine.SMCore using (module RegOps)
open import Data.List.Base using (List)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi; module FrameSemantics)
open import Once.IR.Semantics.Trace using (module Interp)
open import Once.Denotation.Program using (IRFun)
open import Once.LinCore.Compile.Loader using (bw)
open import Once.LinCore.VCode.Apex.Image using (ImgFactsV)
import Once.LinCore.Compile.Loader
import Once.LinCore.Bridge.Program.Build
import Once.LinCore.Compile.ImageAndFile
import Once.LinCore.CoreOpt.Pipeline
import Once.LinCore.ImageSyms
import Once.LinCore.VCode.Apex.Image
import Once.LinCore.VCode.Compile.Emit
import Once.LinCore.VCode.Image.EveryInstruction
import Once.LinCore.VCode.Top.Obligations
import Once.LinCore.VCode.Image.Facts
import Once.IR
import Once.IRTy
import Once.CCC.Codegen.AllocExpandClasses

module Once.LinCore.VCode.Top.ImageFacts {o : CanonicalName} {B : Backend} (A : ArchSim o B) (tbl : List IRFun)
       (ir : Once.IR.IR Once.IRTy.Unit Once.IRTy.Unit)
       (bf : Once.LinCore.Bridge.Program.Build.Bridged (fs-numerics (ArchSim.FS A)) (Interp.sig (FrameSemantics.fs-interp (ArchSim.FS A))) tbl ir)
       (k : ℕ) (inl : Bool) (al : Once.CCC.Codegen.AllocExpandClasses.Alloc) where

-- ★★ the compiled program's `--vcode` image facts, from the symbol invariants alone; at main's budget and
-- the image past its start (`VCode.Image.Facts`'s)
factsT : (RegOps.mem-opnd (Backend.reg-ops B) ≡ true → FrameSemantics.fs-memop (ArchSim.FS A) ≡ true) → (RegOps.imm-opnd (Backend.reg-ops B) ≡ true → FrameSemantics.fs-memop (ArchSim.FS A) ≡ true)
       → Once.LinCore.VCode.Image.Facts.IP.NoList A tbl ir bf k inl al
       → Once.LinCore.ImageSyms.Inv.SymInv (fs-numerics (ArchSim.FS A)) (fs-ffi (ArchSim.FS A)) bw {(ArchSim.FS A)} (Once.LinCore.VCode.Apex.Image.bsV A tbl ir bf)
           (Once.LinCore.VCode.Compile.Emit.EmitAt.Prog.frOf (fs-numerics (ArchSim.FS A)) Once.LinCore.Compile.Loader.ldConst k (Once.LinCore.Compile.ImageAndFile.opsAt (fs-numerics (ArchSim.FS A)) inl al (Backend.reg-ops B)) (Once.LinCore.VCode.Image.Facts.IP.free A tbl ir bf k inl al) (Once.LinCore.VCode.Image.Facts.IP.mainV A tbl ir bf k inl al))
           (Once.LinCore.VCode.Image.EveryInstruction.Forms.tailOf (fs-numerics (ArchSim.FS A)) {(ArchSim.FS A)} Once.LinCore.Compile.Loader.ldConst k (Once.LinCore.Compile.ImageAndFile.opsAt (fs-numerics (ArchSim.FS A)) inl al (Backend.reg-ops B)) (Once.LinCore.VCode.Image.Facts.IP.free A tbl ir bf k inl al) (Once.LinCore.VCode.Image.Facts.IP.mainV A tbl ir bf k inl al) (Once.LinCore.VCode.Image.Facts.IP.VP A tbl ir bf k inl al))
       → ImgFactsV A tbl ir bf inl (Once.LinCore.VCode.Apex.Image.imageV A tbl ir bf k inl al)
           (Once.LinCore.VCode.Compile.Emit.EmitAt.Prog.frOf (fs-numerics (ArchSim.FS A)) Once.LinCore.Compile.Loader.ldConst k (Once.LinCore.Compile.ImageAndFile.opsAt (fs-numerics (ArchSim.FS A)) inl al (Backend.reg-ops B)) (Once.LinCore.VCode.Image.Facts.IP.free A tbl ir bf k inl al) (Once.LinCore.VCode.Image.Facts.IP.mainV A tbl ir bf k inl al))
           (Once.LinCore.VCode.Image.EveryInstruction.Forms.tailOf (fs-numerics (ArchSim.FS A)) {(ArchSim.FS A)} Once.LinCore.Compile.Loader.ldConst k (Once.LinCore.Compile.ImageAndFile.opsAt (fs-numerics (ArchSim.FS A)) inl al (Backend.reg-ops B)) (Once.LinCore.VCode.Image.Facts.IP.free A tbl ir bf k inl al) (Once.LinCore.VCode.Image.Facts.IP.mainV A tbl ir bf k inl al) (Once.LinCore.VCode.Image.Facts.IP.VP A tbl ir bf k inl al))
factsT mo im nl = Once.LinCore.VCode.Image.Facts.factsV A tbl ir bf k inl al mo im nl
  -- (O1) every key's code shaped, at the compiler's evidence
  (Once.LinCore.VCode.Top.Obligations.G.ls o (ArchSim.FS A) (ArchSim.slot-size A) (ArchSim.word-eq A)
     (Once.LinCore.CoreOpt.Pipeline.coreDefs (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))))
     (Once.LinCore.CoreOpt.Pipeline.coreTm (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.mainCore (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.rs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf)))
     k (Once.LinCore.Compile.ImageAndFile.opsAt (fs-numerics (ArchSim.FS A)) inl al (Backend.reg-ops B)))
  -- (O2) its returns of the key's widths
  (Once.LinCore.VCode.Top.Obligations.G.lr o (ArchSim.FS A) (ArchSim.slot-size A) (ArchSim.word-eq A)
     (Once.LinCore.CoreOpt.Pipeline.coreDefs (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))))
     (Once.LinCore.CoreOpt.Pipeline.coreTm (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.mainCore (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.rs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf)))
     k (Once.LinCore.Compile.ImageAndFile.opsAt (fs-numerics (ArchSim.FS A)) inl al (Backend.reg-ops B)))
  -- (O3) main's shape
  (Once.LinCore.VCode.Top.Obligations.G.sm o (ArchSim.FS A) (ArchSim.slot-size A) (ArchSim.word-eq A)
     (Once.LinCore.CoreOpt.Pipeline.coreDefs (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))))
     (Once.LinCore.CoreOpt.Pipeline.coreTm (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.mainCore (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.rs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf)))
     k (Once.LinCore.Compile.ImageAndFile.opsAt (fs-numerics (ArchSim.FS A)) inl al (Backend.reg-ops B)))
