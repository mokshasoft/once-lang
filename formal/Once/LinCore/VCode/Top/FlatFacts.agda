-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Top.FlatFacts — plan 0.159: ★ WHAT THE FILE'S ROUTE TAKES FROM THE FLAT
-- THEOREM: at the compiler's `--vcode` image, in either allocator mode, the machine never faults and
-- its flat events are the program's meaning. (Two definitions, not a record: checking the record
-- declaration unfolds the image and fills the heap.)
--
-- Proved by `VCode.Top.Flat`; read by `VCode.Top.File` (and each arch's
-- `Adequacy.VCodeCorrect.<arch>.File`) as a parameter, and joined only at the roots
-- `Adequacy.VCodeCorrect.<arch>`: the flat theorem's proofs and the image's, loaded together, do not
-- fit a module's heap (2.45 GB live for the first alone, measured 2026-12-16), and a root has the
-- apex's cap (`Makefile`, `APEX_ROOTS`). So no module below a root may import both
-- `VCode.Top.Flat` and `VCode.Top.File`.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Name using (CanonicalName)
open import Data.Nat.Base using (ℕ)
open import Data.List.Base using (List)
open import Data.Bool.Base using (Bool)
open import Once.IR.Semantics.Trace using (module Interp)
open import Once.CCC.FrameSemantics using (fs-numerics; module FrameSemantics)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open import Once.Adequacy.ArchCorrectness.Interface using (ArchSim; module ArchSim; FlatShows; start-at)
open import Once.Target.Backend using (Backend; module Backend)
open import Once.Denotation.Program using (IRFun; irProgram)
import Once.IR
import Once.IRTy
import Once.LinCore.Bridge.Program.Build
import Once.LinCore.Compile.ImageAndFile
import Once.CCC.Codegen.AllocExpandClasses
import Once.LinCore.CoreOpt.Pipeline
import Once.LinCore.VCode.Passes.Compiled

module Once.LinCore.VCode.Top.FlatFacts {o : CanonicalName} {B : Backend} (A : ArchSim o B) (tbl : List IRFun)
       (ir : Once.IR.IR Once.IRTy.Unit Once.IRTy.Unit)
       (bf : Once.LinCore.Bridge.Program.Build.Bridged (fs-numerics (ArchSim.FS A)) (Interp.sig (FrameSemantics.fs-interp (ArchSim.FS A))) tbl ir)
       (k : ℕ) where

-- ★ the program the compiler's image is emitted from, and whether the proofs cover it (`VCode.Passes.Compiled`)
Emits : Bool → Once.CCC.Codegen.AllocExpandClasses.Alloc → Set
Emits inl al = Once.LinCore.VCode.Passes.Compiled.Compiled (ArchSim.FS A) k (Once.LinCore.Compile.ImageAndFile.opsAt (fs-numerics (ArchSim.FS A)) inl al (Backend.reg-ops B)) (Once.LinCore.Compile.ImageAndFile.imageV (fs-numerics (ArchSim.FS A)) (Once.LinCore.Compile.ImageAndFile.opsAt (fs-numerics (ArchSim.FS A)) inl al (Backend.reg-ops B)) k (Once.LinCore.CoreOpt.Pipeline.coreDefs (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf)))) (Once.LinCore.CoreOpt.Pipeline.coreTm (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.mainCore (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.rs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf))))

emits : ∀ inl al → Emits inl al
emits inl al = Once.LinCore.VCode.Passes.Compiled.compiled (ArchSim.FS A) (Once.LinCore.CoreOpt.Pipeline.coreDefs (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf)))) (Once.LinCore.CoreOpt.Pipeline.coreTm (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.mainCore (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.rs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf))) k (Once.LinCore.Compile.ImageAndFile.opsAt (fs-numerics (ArchSim.FS A)) inl al (Backend.reg-ops B))

Covered : Bool → Once.CCC.Codegen.AllocExpandClasses.Alloc → Set
Covered inl al = Once.LinCore.VCode.Passes.Compiled.Covered (ArchSim.FS A) (emits inl al)

-- (plan 0.159 arm 2) …or in the push mode besides (`VCode.Passes.Compiled.PushCovered`): the flat theorem's cover
PushCovered : Bool → Once.CCC.Codegen.AllocExpandClasses.Alloc → Set
PushCovered inl al = Once.LinCore.VCode.Passes.Compiled.PushCovered (ArchSim.FS A) (emits inl al)

-- (the statements at one setting)
FlatSoundAt : Bool → Once.CCC.Codegen.AllocExpandClasses.Alloc → Set
FlatSoundAt inl al = FlatStepsAPI.Sound {ArchSim.FS A} (Once.LinCore.Compile.ImageAndFile.imageAtV (fs-numerics (ArchSim.FS A)) (Once.LinCore.Compile.ImageAndFile.opsAt (fs-numerics (ArchSim.FS A)) inl al (Backend.reg-ops B)) k (Once.LinCore.Bridge.Program.Build.Bridged.tl bf) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf)) (start-at (ArchSim.FS A) (ArchSim.entry-frame A) (ArchSim.entry-regs A))

-- ★ the machine never faults on the compiler's image, from the simulation's start…
FlatSound : Set
FlatSound = (inl : Bool) (al : Once.CCC.Codegen.AllocExpandClasses.Alloc) → PushCovered inl al → FlatSoundAt inl al

FlatIrAt : Bool → Once.CCC.Codegen.AllocExpandClasses.Alloc → Set
FlatIrAt inl al = FlatShows (ArchSim.FS A) (Once.LinCore.Compile.ImageAndFile.imageAtV (fs-numerics (ArchSim.FS A)) (Once.LinCore.Compile.ImageAndFile.opsAt (fs-numerics (ArchSim.FS A)) inl al (Backend.reg-ops B)) k (Once.LinCore.Bridge.Program.Build.Bridged.tl bf) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf)) (start-at (ArchSim.FS A) (ArchSim.entry-frame A) (ArchSim.entry-regs A)) (irProgram tbl ir)

-- ★ …and its flat events are master's meaning of the program
FlatIr : Set
FlatIr = (inl : Bool) (al : Once.CCC.Codegen.AllocExpandClasses.Alloc) → PushCovered inl al → FlatIrAt inl al
