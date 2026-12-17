-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Image.Facts (was `VImgFactsV`, T4b) — plan 0.159 (D743 item 7, D748): ★ THE --vcode
-- IMAGE'S FACTS (`VCode.Apex.Image.ImgFactsV`) for the compiled program: its
-- optimised core (`CoreOpt.Pipeline`'s passes over the bridge's table and main), the
-- arch's register ops, `Loader`'s literal loads, the block evidence the
-- compiler's own (`ProgramW.blocks-all`), over the variable bridge (D700: no
-- concrete program compared).
--
--   * `image-eq`: `VCode.Image.Equation.G.image≡` (the image is `imageV` of the optimised
--     core), then `refl` (`VCode.Apex.Image.imageV` unfolds to `Compile.ImageAndFile.imageAtV`,
--     that to `imageV` at the passes' output: the same spelling as here);
--   * `emitted`: `VCode.Image.AtProgram.P.emitted` at O1–O3 (`LS`, `LR`, `SM`: the arch
--     layer's, `VCode.Apex.LoweredDischarged`/`VCode.Apex.MainSpelling`) and `VCode.Image.Owed.P.owed`;
--   * `named-op`: `VCode.Image.Owed.P.named-op` at the original core's universe (the
--     table's, `Compile.ImageAndFile.blocksAt`), its ops covering the optimised core's
--     (`CoreOpt.LentOpsKept.ops-core`), canonical (`Bridge.Program.OpsDeclared.Table.decl-ok`, D464);
--   * `no-lrec`, `no-srec`: `VCode.Image.AtProgram` (any emitted program);
--   * `sym-inv`: a parameter (the symbol invariants, D535; open).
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
open import Once.CCC.Machine.SMCore using (module RegOps)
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
import Once.LinCore.VCode.Image.EveryInstruction
import Once.LinCore.VCode.Image.Equation
import Once.LinCore.Compile.ImageAndFile
import Once.IR
import Once.IRTy
import Once.CCC.Codegen.AllocExpandClasses

module Once.LinCore.VCode.Image.Facts {o : CanonicalName} {B : Backend} (A : ArchSim o B) (tbl : List IRFun)
       (ir : Once.IR.IR Once.IRTy.Unit Once.IRTy.Unit)
       (bf : Once.LinCore.Bridge.Program.Build.Bridged (fs-numerics (ArchSim.FS A)) (Interp.sig (FrameSemantics.fs-interp (ArchSim.FS A))) tbl ir)
       (k : ℕ) (inl : Bool) (al : Once.CCC.Codegen.AllocExpandClasses.Alloc) where

-- (every term spelled in place, in the public spelling `VCode.Apex.Image.imageV` unfolds to, and one copy of the
-- image module, `VCode.Image.Equation`'s: a named alias, or a second copy's `Owed`, is compared by unfolding into the
-- lowering, D700; measured over the cap)

-- ★ the image at the compiler's evidence (the optimised core, `CoreOpt.Pipeline`), the compiler's (`VCode.Image.Equation`)
private
  module IE = Once.LinCore.VCode.Image.Equation.G o (ArchSim.FS A) (ArchSim.slot-size A) (ArchSim.word-eq A)
                (Once.LinCore.CoreOpt.Pipeline.coreDefs (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))))
                (Once.LinCore.CoreOpt.Pipeline.coreTm (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.mainCore (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.rs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf)))
                k (Once.LinCore.Compile.ImageAndFile.opsAt (fs-numerics (ArchSim.FS A)) inl al (Backend.reg-ops B))
module IP = IE.IP
private
  module IO = IE.IO

-- ★★ the image's facts, from O1–O3 (the arch layer's) and the symbol invariants; at main's budget and the
-- image past its start
factsV : (RegOps.mem-opnd (Backend.reg-ops B) ≡ true → FrameSemantics.fs-memop (ArchSim.FS A) ≡ true) → (RegOps.imm-opnd (Backend.reg-ops B) ≡ true → FrameSemantics.fs-memop (ArchSim.FS A) ≡ true)
       → IP.NoList → IP.SG.LowShE → IP.SG.LowRetE → IP.SG.ShapeE IP.mainV
       → Once.LinCore.ImageSyms.Inv.SymInv (fs-numerics (ArchSim.FS A)) (fs-ffi (ArchSim.FS A)) bw {(ArchSim.FS A)} (Once.LinCore.VCode.Apex.Image.bsV A tbl ir bf)
           (Once.LinCore.VCode.Compile.Emit.EmitAt.Prog.frOf (fs-numerics (ArchSim.FS A)) Once.LinCore.Compile.Loader.ldConst k (Once.LinCore.Compile.ImageAndFile.opsAt (fs-numerics (ArchSim.FS A)) inl al (Backend.reg-ops B)) IP.free IP.mainV)
           (Once.LinCore.VCode.Image.EveryInstruction.Forms.tailOf (fs-numerics (ArchSim.FS A)) {(ArchSim.FS A)} Once.LinCore.Compile.Loader.ldConst k (Once.LinCore.Compile.ImageAndFile.opsAt (fs-numerics (ArchSim.FS A)) inl al (Backend.reg-ops B)) IP.free IP.mainV IP.VP)
       → ImgFactsV A tbl ir bf inl (Once.LinCore.VCode.Apex.Image.imageV A tbl ir bf k inl al)
           (Once.LinCore.VCode.Compile.Emit.EmitAt.Prog.frOf (fs-numerics (ArchSim.FS A)) Once.LinCore.Compile.Loader.ldConst k (Once.LinCore.Compile.ImageAndFile.opsAt (fs-numerics (ArchSim.FS A)) inl al (Backend.reg-ops B)) IP.free IP.mainV)
           (Once.LinCore.VCode.Image.EveryInstruction.Forms.tailOf (fs-numerics (ArchSim.FS A)) {(ArchSim.FS A)} Once.LinCore.Compile.Loader.ldConst k (Once.LinCore.Compile.ImageAndFile.opsAt (fs-numerics (ArchSim.FS A)) inl al (Backend.reg-ops B)) IP.free IP.mainV IP.VP)
factsV mo im nl LS LR SM si = record
  { image-eq = trans {i = IP.image} {j = Once.LinCore.Compile.ImageAndFile.imageV (fs-numerics (ArchSim.FS A)) (Once.LinCore.Compile.ImageAndFile.opsAt (fs-numerics (ArchSim.FS A)) inl al (Backend.reg-ops B)) k (Once.LinCore.CoreOpt.Pipeline.coreDefs (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf)))) (Once.LinCore.CoreOpt.Pipeline.coreTm (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.mainCore (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.rs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf)))}
                     {k = Once.LinCore.VCode.Apex.Image.imageV A tbl ir bf k inl al} IE.image≡ refl
  ; emitted  = IP.emitted LS LR SM IO.owed IE.vd (ArchSim.align-eq A)
  ; named-op = IO.named-op (Once.LinCore.Image.Universe.univ (fs-numerics (ArchSim.FS A)) bw (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.mainCore (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.rs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf)))
                 (Once.LinCore.CoreOpt.LentOpsKept.ops-core (fs-numerics (ArchSim.FS A)) bw (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.mainCore (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.rs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf)))
                 (λ m → proj₂ (Once.LinCore.Bridge.Program.OpsDeclared.Table.decl-ok (fs-numerics (ArchSim.FS A)) bw (Interp.sig (FrameSemantics.fs-interp (ArchSim.FS A))) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf) (Once.LinCore.Bridge.Program.Build.Bridged.sd bf) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf) m))
  ; no-lrec  = IP.no-lrec
  ; no-srec  = IP.no-srec
  ; no-list  = nl
  ; sym-inv  = si
  ; alloc-to = IP.alloc-to
  ; core-fit = IP.core-fit mo im }
