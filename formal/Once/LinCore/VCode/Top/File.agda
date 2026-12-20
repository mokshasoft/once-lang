-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Top.File — plan 0.159 (D743 item 7, D750, D752; P1): ★★ THE COMPILER'S `--vcode` FILE AT ANY
-- `ArchSim`. The program it is emitted from is covered by the proofs or not (`VCode.Passes.Compiled.covered?`):
--   * covered: the flat theorem at the image (`VCode.Top.FlatFacts`, a parameter, given at the arch's root by
--     `VCode.Top.Flat`), the image's facts (`VCode.Image.Facts`, its ops the core's by `VCode.Passes.Owed.ops-kept`), the
--     apex record and the file (`VCode.Top.Route`), its external ops (`VCode.Image.ExternalMiss`), composed;
--   * in the push mode (plan 0.159 arm 2, `VCode.Passes.Compiled.pushCovered?`): the same route, its flat theorem and
--     image facts owed (`VCode.Top.PushOwed`);
--   * neither: owed (`VCode.Top.Uncovered`).
-- Open: the arch's register facts (`Target/<arch>/VTopLink`) and that its table reads only its keys
-- (`Apex.ExternalMiss.BlockEnvSound`, `Target/<arch>/ExtMissArch`). The budget and tail are the facts' own, found by
-- unification (never restated, D700).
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
import Once.LinCore.VCode.Image.Facts
import Once.LinCore.VCode.Top.FlatFacts
import Once.LinCore.VCode.Top.Route
import Once.LinCore.VCode.Image.ExternalMiss
import Once.LinCore.CoreOpt.Pipeline
import Once.LinCore.VCode.Passes.Compiled
import Once.LinCore.VCode.Passes.Owed
import Once.LinCore.VCode.Top.FileFacts
import Once.LinCore.VCode.Top.Uncovered
import Once.LinCore.VCode.Top.FilePush
open import Relation.Nullary using (Dec; yes; no)

module Once.LinCore.VCode.Top.File {o : CanonicalName} {B : Backend} (A : ArchSim o B) (tbl : List IRFun)
       (ir : Once.IR.IR Once.IRTy.Unit Once.IRTy.Unit)
       (bf : Once.LinCore.Bridge.Program.Build.Bridged (fs-numerics (ArchSim.FS A)) (Interp.sig (FrameSemantics.fs-interp (ArchSim.FS A))) tbl ir)
       (k : ℕ) where

-- ★★ in every mode
FileTr : Set
FileTr = ∀ a inl → Once.LinCore.VCode.Top.FileFacts.FileTr A tbl ir bf k a inl

FileWf : Set
FileWf = ∀ a inl → Once.LinCore.VCode.Top.FileFacts.FileWf A tbl ir bf k a inl

-- the arch's register facts at the simulation (`Target/<arch>/VTopLink`)
module _ (I : Once.LinCore.VCode.Emit.RegisterResidue.Inst (fs-numerics (ArchSim.FS A)) {ArchSim.FS A} (Backend.reg-ops B))
         -- the flat theorem at the compiler's image (`VCode.Top.Flat`)
         (fs : Once.LinCore.VCode.Top.FlatFacts.FlatSound A tbl ir bf k) (fi : Once.LinCore.VCode.Top.FlatFacts.FlatIr A tbl ir bf k) where

  private
    Cov : Once.CCC.Codegen.AllocExpandClasses.Alloc → Bool → Set
    Cov al inl = Once.LinCore.VCode.Top.FlatFacts.Covered A tbl ir bf k inl al

    CovP : Once.CCC.Codegen.AllocExpandClasses.Alloc → Bool → Set
    CovP al inl = Once.LinCore.VCode.Top.FlatFacts.PushCovered A tbl ir bf k inl al

    tr-of : BlockEnvSound A → ∀ al inl → Dec (Cov al inl) → Dec (CovP al inl) → Once.LinCore.VCode.Top.FileFacts.FileTr A tbl ir bf k al inl
    tr-of bes al inl (no _) (no no′) = Once.LinCore.VCode.Top.Uncovered.file-tr A tbl ir bf k I al inl no′ bes
    tr-of bes al inl (yes ok) _ ex =
      Once.LinCore.VCode.Top.Route.file-tr A tbl ir bf k inl al _ _ (fs inl al ok) (fi inl al ok) (Once.LinCore.VCode.Image.Facts.factsV A tbl ir bf k inl al (Once.LinCore.VCode.Top.FlatFacts.emits A tbl ir bf k inl al) (Once.LinCore.VCode.Passes.Compiled.widen (ArchSim.FS A) (Once.LinCore.VCode.Top.FlatFacts.emits A tbl ir bf k inl al) ok) (Once.LinCore.VCode.Passes.Owed.G.ops-kept (ArchSim.FS A) (Once.LinCore.CoreOpt.Pipeline.coreDefs (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf)))) (Once.LinCore.CoreOpt.Pipeline.coreTm (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.mainCore (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.rs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf))) k (Once.LinCore.Compile.ImageAndFile.opsAt (fs-numerics (ArchSim.FS A)) inl al (Backend.reg-ops B))) (Once.LinCore.VCode.Emit.RegisterResidue.Inst.memop I) (Once.LinCore.VCode.Emit.RegisterResidue.Inst.immop I)) al ex
        (Once.LinCore.VCode.Image.ExternalMiss.ext-missV A tbl ir bf k inl al (Once.LinCore.VCode.Top.FlatFacts.emits A tbl ir bf k inl al) (Once.LinCore.VCode.Passes.Compiled.widen (ArchSim.FS A) (Once.LinCore.VCode.Top.FlatFacts.emits A tbl ir bf k inl al) ok) (Once.LinCore.VCode.Passes.Owed.G.ops-kept (ArchSim.FS A) (Once.LinCore.CoreOpt.Pipeline.coreDefs (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf)))) (Once.LinCore.CoreOpt.Pipeline.coreTm (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.mainCore (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.rs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf))) k (Once.LinCore.Compile.ImageAndFile.opsAt (fs-numerics (ArchSim.FS A)) inl al (Backend.reg-ops B))) bes)
    tr-of bes al inl (no _) (yes okP) = Once.LinCore.VCode.Top.FilePush.push-tr A tbl ir bf k I bes al inl okP

    wf-of : ∀ al inl → Dec (Cov al inl) → Dec (CovP al inl) → Once.LinCore.VCode.Top.FileFacts.FileWf A tbl ir bf k al inl
    wf-of al inl (no _) (no no′) = Once.LinCore.VCode.Top.Uncovered.file-wf A tbl ir bf k I al inl no′
    wf-of al inl (yes ok) _ =
      Once.LinCore.VCode.Top.Route.file-wf A tbl ir bf k inl al _ _ (fs inl al ok) (fi inl al ok) (Once.LinCore.VCode.Image.Facts.factsV A tbl ir bf k inl al (Once.LinCore.VCode.Top.FlatFacts.emits A tbl ir bf k inl al) (Once.LinCore.VCode.Passes.Compiled.widen (ArchSim.FS A) (Once.LinCore.VCode.Top.FlatFacts.emits A tbl ir bf k inl al) ok) (Once.LinCore.VCode.Passes.Owed.G.ops-kept (ArchSim.FS A) (Once.LinCore.CoreOpt.Pipeline.coreDefs (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf)))) (Once.LinCore.CoreOpt.Pipeline.coreTm (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.mainCore (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.ETProg.rs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.Bridge.Program.Build.Bridged.tl bf))) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf))) k (Once.LinCore.Compile.ImageAndFile.opsAt (fs-numerics (ArchSim.FS A)) inl al (Backend.reg-ops B))) (Once.LinCore.VCode.Emit.RegisterResidue.Inst.memop I) (Once.LinCore.VCode.Emit.RegisterResidue.Inst.immop I)) al
    wf-of al inl (no _) (yes okP) = Once.LinCore.VCode.Top.FilePush.push-wf A tbl ir bf k I al inl okP

  -- ★★ the statements hold, given that the arch's table reads only its keys (`Target/<arch>/ExtMissArch`)
  file-tr : BlockEnvSound A → FileTr
  file-tr bes al inl = tr-of bes al inl (Once.LinCore.VCode.Passes.Compiled.covered? (ArchSim.FS A) (Once.LinCore.VCode.Top.FlatFacts.emits A tbl ir bf k inl al)) (Once.LinCore.VCode.Passes.Compiled.pushCovered? (ArchSim.FS A) (Once.LinCore.VCode.Top.FlatFacts.emits A tbl ir bf k inl al))

  file-wf : FileWf
  file-wf al inl = wf-of al inl (Once.LinCore.VCode.Passes.Compiled.covered? (ArchSim.FS A) (Once.LinCore.VCode.Top.FlatFacts.emits A tbl ir bf k inl al)) (Once.LinCore.VCode.Passes.Compiled.pushCovered? (ArchSim.FS A) (Once.LinCore.VCode.Top.FlatFacts.emits A tbl ir bf k inl al))
