-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson
------------------------------------------------------------------------
-- Once.LinCore.VCode.Top.FilePush — plan 0.159 arm 2 (tree-general) B: ★ THE FILE OF A PROGRAM IN THE PUSH MODE
-- (`VCode.Passes.Compiled.PushCovered`): the covered programs' route (`VCode.Top.Route`), given what `VCode.Top.PushOwed`
-- owes (the flat theorem); its image's facts are `Image.Facts.factsV`/`Image.ExternalMiss.ext-missV`, at the push mode. `VCode.Top.File` takes it on that branch. (Its own module:
-- both branches in `Top.File` exhausted the module's heap.)
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Name using (CanonicalName)
open import Data.Nat.Base using (ℕ)
open import Data.Bool.Base using (Bool; true)
open import Data.String.Base using (String)
open import Data.List.Base using (List)
open import Data.Maybe.Base using (just)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
open import Once.Spec.Trace using (_⊑ᵗ⟨_⟩_)
open import Once.Denotation.ProgramTrace using (⟦_⟧IRᵗ)
open import Once.Denotation.Program using (IRFun; irProgram)
open import Once.IR.Semantics.Trace using (module Interp)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; module FrameSemantics)
open import Once.CCC.Codegen.ImageExterns using (image-externs)
open import Once.Adequacy.ArchCorrectness.Interface using (ArchSim; module ArchSim)
open import Once.Target.Backend using (Backend; module Backend)
open import Once.LinCore.Apex.ExternalMiss using (BlockEnvSound)
import Once.IR
import Once.IRTy
import Once.CCC.Codegen.AllocExpandClasses
import Once.LinCore.Core.Syntax
import Once.LinCore.VCode.Emit.RegisterResidue
import Once.LinCore.Bridge.Program.Build
import Once.LinCore.Compile.ImageAndFile
import Once.LinCore.VCode.Apex.Image
import Once.LinCore.VCode.Top.FlatFacts
import Once.LinCore.VCode.Top.Route
import Once.LinCore.CoreOpt.Pipeline
import Once.LinCore.VCode.Passes.Compiled
import Once.LinCore.VCode.Passes.Owed
import Once.LinCore.VCode.Top.FileFacts
import Once.LinCore.VCode.Top.PushOwed
import Once.LinCore.VCode.Image.Facts
import Once.LinCore.VCode.Image.ExternalMiss
open import Relation.Nullary using (Dec; yes; no)

module Once.LinCore.VCode.Top.FilePush {o : CanonicalName} {B : Backend} (A : ArchSim o B) (tbl : List IRFun)
       (ir : Once.IR.IR Once.IRTy.Unit Once.IRTy.Unit)
       (bf : Once.LinCore.Bridge.Program.Build.Bridged (fs-numerics (ArchSim.FS A)) (Interp.sig (FrameSemantics.fs-interp (ArchSim.FS A))) tbl ir)
       (k : ℕ) where

module _ (I : Once.LinCore.VCode.Emit.RegisterResidue.Inst (fs-numerics (ArchSim.FS A)) {ArchSim.FS A} (Backend.reg-ops B)) where

  push-tr : BlockEnvSound A → ∀ al inl → Once.LinCore.VCode.Top.FlatFacts.PushCovered A tbl ir bf k inl al
          → Once.LinCore.VCode.Top.FileFacts.FileTr A tbl ir bf k al inl
  push-tr bes al inl okP ex =
      Once.LinCore.VCode.Top.Route.file-tr A tbl ir bf k inl al _ _ (Once.LinCore.VCode.Top.PushOwed.flat-sound A tbl ir bf k inl al okP) (Once.LinCore.VCode.Top.PushOwed.flat-ir A tbl ir bf k inl al okP) (Once.LinCore.VCode.Image.Facts.factsV A tbl ir bf k inl al (Once.LinCore.VCode.Top.FlatFacts.emits A tbl ir bf k inl al) okP (Once.LinCore.VCode.Passes.Owed.G.ops-kept (ArchSim.FS A) (Once.LinCore.CoreOpt.Pipeline.coreDefs (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf)))) (Once.LinCore.CoreOpt.Pipeline.coreTm (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.mainCore (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.rs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf))) k (Once.LinCore.Compile.ImageAndFile.opsAt (fs-numerics (ArchSim.FS A)) inl al (Backend.reg-ops B))) (Once.LinCore.VCode.Emit.RegisterResidue.Inst.memop I) (Once.LinCore.VCode.Emit.RegisterResidue.Inst.immop I)) al ex
        (Once.LinCore.VCode.Image.ExternalMiss.ext-missV A tbl ir bf k inl al (Once.LinCore.VCode.Top.FlatFacts.emits A tbl ir bf k inl al) okP (Once.LinCore.VCode.Passes.Owed.G.ops-kept (ArchSim.FS A) (Once.LinCore.CoreOpt.Pipeline.coreDefs (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf)))) (Once.LinCore.CoreOpt.Pipeline.coreTm (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.mainCore (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.rs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf))) k (Once.LinCore.Compile.ImageAndFile.opsAt (fs-numerics (ArchSim.FS A)) inl al (Backend.reg-ops B))) bes)

  push-wf : ∀ al inl → Once.LinCore.VCode.Top.FlatFacts.PushCovered A tbl ir bf k inl al
          → Once.LinCore.VCode.Top.FileFacts.FileWf A tbl ir bf k al inl
  push-wf al inl okP =
      Once.LinCore.VCode.Top.Route.file-wf A tbl ir bf k inl al _ _ (Once.LinCore.VCode.Top.PushOwed.flat-sound A tbl ir bf k inl al okP) (Once.LinCore.VCode.Top.PushOwed.flat-ir A tbl ir bf k inl al okP) (Once.LinCore.VCode.Image.Facts.factsV A tbl ir bf k inl al (Once.LinCore.VCode.Top.FlatFacts.emits A tbl ir bf k inl al) okP (Once.LinCore.VCode.Passes.Owed.G.ops-kept (ArchSim.FS A) (Once.LinCore.CoreOpt.Pipeline.coreDefs (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf)))) (Once.LinCore.CoreOpt.Pipeline.coreTm (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.mainCore (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.rs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf))) k (Once.LinCore.Compile.ImageAndFile.opsAt (fs-numerics (ArchSim.FS A)) inl al (Backend.reg-ops B))) (Once.LinCore.VCode.Emit.RegisterResidue.Inst.memop I) (Once.LinCore.VCode.Emit.RegisterResidue.Inst.immop I)) al
