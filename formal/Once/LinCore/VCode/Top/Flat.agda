-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Top.Flat (was `VTopFlat`, T4b) — plan 0.159 (D743 item 7, D745, D750): ★ THE
-- FIRST CATA'S FLAT THEOREM AT ANY `ArchSim`, IN THE APEX ROUTE'S
-- SPELLING.
--
-- `Target/<arch>/VFlat`'s composition (`VCode.Apex.FlatImage.F` → `VCode.Apex.FlatTheorem.T`) at the
-- simulation's own flat machine (`ArchSim.FS A`), the backend's register
-- SigOps (`Backend.reg-ops B`) and the simulation's entry frame/registers:
-- so the image is the compiler's `--vcode` image exactly as
-- `VCode.Apex.Image.imageV A tbl ir bf k inl al` unfolds (`ExprImage.imageAtV
-- (fs-numerics (ArchSim.FS A)) (Once.LinCore.Compile.ImageAndFile.opsAt (fs-numerics (ArchSim.FS A)) inl al (Backend.reg-ops B)) k tl mpm`) and the start
-- is `ArchSim.start A` (`= start-at FS entry-frame entry-regs`, by its
-- definition). No arch is named (no Sim cone); the arch supplies only its
-- register facts (`I`, `kg`; per arch `VCode.Instantiation`, at the sim's
-- `FS` by unfolding). The optimised core is written out as the compiler's
-- image spells it, never named (D700).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Name using (CanonicalName)
open import Data.Nat.Base using (ℕ; _≤_)
open import Data.List.Base using (List)
open import Data.Bool.Base using (Bool; true)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
open import Once.IR.Semantics.Trace using (module Interp)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; module FrameSemantics)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open import Once.Adequacy.ArchCorrectness.Interface using (ArchSim; module ArchSim; FlatShows; start-at)
open import Once.Target.Backend using (Backend; module Backend)
open import Once.Denotation.Program using (IRFun; irProgram)
import Once.IR
import Once.IRTy
import Once.LinCore.Core.Syntax
import Once.LinCore.CoreOpt.Pipeline
import Once.LinCore.VCode.Emit.RegisterResidue
import Once.LinCore.Bridge.Program.Build
import Once.LinCore.Compile.ImageAndFile
import Once.LinCore.VCode.Apex.FlatImage
import Once.LinCore.VCode.Passes.Owed
import Once.LinCore.VCode.Apex.FlatTheorem
import Once.LinCore.VCode.Apex.Instantiation
import Once.LinCore.VCode.Top.FlatFacts
import Once.CCC.Codegen.AllocExpandClasses

module Once.LinCore.VCode.Top.Flat {o : CanonicalName} {B : Backend} (A : ArchSim o B) (tbl : List IRFun)
       (ir : Once.IR.IR Once.IRTy.Unit Once.IRTy.Unit)
       (bf : Once.LinCore.Bridge.Program.Build.Bridged (fs-numerics (ArchSim.FS A)) (Interp.sig (FrameSemantics.fs-interp (ArchSim.FS A))) tbl ir)
       (k : ℕ)
       -- the arch's register facts, at the simulation's machine and the backend's register SigOps
       (I : Once.LinCore.VCode.Emit.RegisterResidue.Inst (fs-numerics (ArchSim.FS A)) {ArchSim.FS A} (Backend.reg-ops B))
       (kg : k ≤ FrameSemantics.fs-gp (ArchSim.FS A)) where

private
  -- the arch's facts at the mode's register operations
  Iat : (inl : Bool) (al : Once.CCC.Codegen.AllocExpandClasses.Alloc) → Once.LinCore.VCode.Emit.RegisterResidue.Inst (fs-numerics (ArchSim.FS A)) {ArchSim.FS A} (Once.LinCore.Compile.ImageAndFile.opsAt (fs-numerics (ArchSim.FS A)) inl al (Backend.reg-ops B))
  Iat inl al = Once.LinCore.VCode.Apex.Instantiation.inst-at (fs-numerics (ArchSim.FS A)) {ArchSim.FS A} (Backend.reg-ops B) inl al I

  -- (D809) the source followed by the emitted program, once (`VCode.Passes.Owed.G.follows`): `Apex.FlatImage` takes it
  fol : (inl : Bool) (al : Once.CCC.Codegen.AllocExpandClasses.Alloc) (ok : Once.LinCore.VCode.Top.FlatFacts.PushCovered A tbl ir bf k inl al)
      → Once.LinCore.VCode.Apex.FlatImage.F.Follows (ArchSim.FS A) (Once.LinCore.CoreOpt.Pipeline.coreDefs (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf)))) (Once.LinCore.CoreOpt.Pipeline.coreTm (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.mainCore (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.rs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf))) k (Once.LinCore.Compile.ImageAndFile.opsAt (fs-numerics (ArchSim.FS A)) inl al (Backend.reg-ops B)) (ArchSim.entry-frame A) (ArchSim.entry-regs A) (Iat inl al) kg ok
  fol inl al ok = Once.LinCore.VCode.Passes.Owed.G.follows (ArchSim.FS A) (Once.LinCore.CoreOpt.Pipeline.coreDefs (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf)))) (Once.LinCore.CoreOpt.Pipeline.coreTm (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.mainCore (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.rs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf))) k (Once.LinCore.Compile.ImageAndFile.opsAt (fs-numerics (ArchSim.FS A)) inl al (Backend.reg-ops B)) ok (ArchSim.entry-frame A) (ArchSim.entry-regs A) (Iat inl al) kg
                    (Once.LinCore.VCode.Apex.FlatTheorem.T.declT (ArchSim.FS A) tbl ir bf)

-- ★★ the machine never faults on the compiler's `--vcode` image, from the simulation's start…
flat-sound : Once.LinCore.VCode.Top.FlatFacts.FlatSound A tbl ir bf k
flat-sound inl al ok = Once.LinCore.VCode.Apex.FlatTheorem.T.flat-sound (ArchSim.FS A) tbl ir bf k (Once.LinCore.Compile.ImageAndFile.opsAt (fs-numerics (ArchSim.FS A)) inl al (Backend.reg-ops B)) (ArchSim.entry-frame A) (ArchSim.entry-regs A)
               (Once.LinCore.VCode.Apex.FlatImage.F.Lw (ArchSim.FS A) (Once.LinCore.CoreOpt.Pipeline.coreDefs (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf)))) (Once.LinCore.CoreOpt.Pipeline.coreTm (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.mainCore (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.rs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf))) k (Once.LinCore.Compile.ImageAndFile.opsAt (fs-numerics (ArchSim.FS A)) inl al (Backend.reg-ops B)) (ArchSim.entry-frame A) (ArchSim.entry-regs A)
                 (Iat inl al) kg ok (fol inl al ok))
               (Once.LinCore.VCode.Apex.FlatImage.F.low-image (ArchSim.FS A) (Once.LinCore.CoreOpt.Pipeline.coreDefs (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf)))) (Once.LinCore.CoreOpt.Pipeline.coreTm (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.mainCore (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.rs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf))) k (Once.LinCore.Compile.ImageAndFile.opsAt (fs-numerics (ArchSim.FS A)) inl al (Backend.reg-ops B)) (ArchSim.entry-frame A) (ArchSim.entry-regs A)
                 (Iat inl al) kg ok (fol inl al ok))
               (Once.LinCore.VCode.Apex.FlatImage.F.low-start (ArchSim.FS A) (Once.LinCore.CoreOpt.Pipeline.coreDefs (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf)))) (Once.LinCore.CoreOpt.Pipeline.coreTm (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.mainCore (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.rs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf))) k (Once.LinCore.Compile.ImageAndFile.opsAt (fs-numerics (ArchSim.FS A)) inl al (Backend.reg-ops B)) (ArchSim.entry-frame A) (ArchSim.entry-regs A)
                 (Iat inl al) kg ok (fol inl al ok))

-- ★★ …and its flat events are master's meaning of the program (CoreOpt composed, D745)
flat-ir : Once.LinCore.VCode.Top.FlatFacts.FlatIr A tbl ir bf k
flat-ir inl al ok = Once.LinCore.VCode.Apex.FlatTheorem.T.flat-ir (ArchSim.FS A) tbl ir bf k (Once.LinCore.Compile.ImageAndFile.opsAt (fs-numerics (ArchSim.FS A)) inl al (Backend.reg-ops B)) (ArchSim.entry-frame A) (ArchSim.entry-regs A)
            (Once.LinCore.VCode.Apex.FlatImage.F.Lw (ArchSim.FS A) (Once.LinCore.CoreOpt.Pipeline.coreDefs (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf)))) (Once.LinCore.CoreOpt.Pipeline.coreTm (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.mainCore (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.rs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf))) k (Once.LinCore.Compile.ImageAndFile.opsAt (fs-numerics (ArchSim.FS A)) inl al (Backend.reg-ops B)) (ArchSim.entry-frame A) (ArchSim.entry-regs A)
              (Iat inl al) kg ok (fol inl al ok))
            (Once.LinCore.VCode.Apex.FlatImage.F.low-image (ArchSim.FS A) (Once.LinCore.CoreOpt.Pipeline.coreDefs (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf)))) (Once.LinCore.CoreOpt.Pipeline.coreTm (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.mainCore (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.rs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf))) k (Once.LinCore.Compile.ImageAndFile.opsAt (fs-numerics (ArchSim.FS A)) inl al (Backend.reg-ops B)) (ArchSim.entry-frame A) (ArchSim.entry-regs A)
              (Iat inl al) kg ok (fol inl al ok))
            (Once.LinCore.VCode.Apex.FlatImage.F.low-start (ArchSim.FS A) (Once.LinCore.CoreOpt.Pipeline.coreDefs (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf)))) (Once.LinCore.CoreOpt.Pipeline.coreTm (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.mainCore (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.rs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf))) k (Once.LinCore.Compile.ImageAndFile.opsAt (fs-numerics (ArchSim.FS A)) inl al (Backend.reg-ops B)) (ArchSim.entry-frame A) (ArchSim.entry-regs A)
              (Iat inl al) kg ok (fol inl al ok))
