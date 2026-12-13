-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Top.File (was `VTop`, T4b) — plan 0.159 (D743 item 7, D750, D752): ★★ THE FIRST
-- CATA'S `--vcode` FILE AT ANY `ArchSim`: `VCode.Top.Flat` (the flat theorem at
-- the compiler's image and the simulation's start), `VCode.Top.ImageFacts` (the image's
-- facts, O1–O3 discharged) at `VCode.Image.SymbolsCompiled.symT` (the symbol invariants, D535)
-- and `VCode.Top.Route` (the apex record and the file), composed; the owed
-- externals (`VCode.Top.Route.ExtMissV`) by `VCode.Image.ExternalMiss.ext-missV`. Open: the arch's
-- register facts (`Target/<arch>/VTopLink`) and that its table reads only its
-- keys (`Apex.ExternalMiss.BlockEnvSound`, `Target/<arch>/ExtMissArch`); the external
-- ops are named by the program's references (`Bridge.Program.ExternalNames.word-nb`, D753
-- amended: no premise on the world's names). The budget and tail are the
-- facts' own, found by unification (never restated, D700).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Name using (CanonicalName)
open import Data.Nat.Base using (ℕ; _≤_)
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
import Once.LinCore.CoreOpt.Recognise.Table
import Once.LinCore.VCode.Emit.RegisterResidue
import Once.LinCore.Bridge.Program.Build
import Once.LinCore.Compile.ImageAndFile
import Once.LinCore.VCode.Apex.Image
import Once.LinCore.VCode.Top.Flat
import Once.LinCore.VCode.Top.ImageFacts
import Once.LinCore.VCode.Top.Route
import Once.LinCore.VCode.Image.SymbolsCompiled
import Once.LinCore.VCode.Image.ExternalMiss

module Once.LinCore.VCode.Top.File {o : CanonicalName} {B : Backend} (A : ArchSim o B) (tbl : List IRFun)
       (ir : Once.IR.IR Once.IRTy.Unit Once.IRTy.Unit)
       (bf : Once.LinCore.Bridge.Program.Build.Bridged (fs-numerics (ArchSim.FS A)) (Interp.sig (FrameSemantics.fs-interp (ArchSim.FS A))) tbl ir)
       (k : ℕ) where

-- ★★ THE STATEMENTS. The file the compiler writes for `--vcode` (`Emit.fileOfᵛ`, at the image's externs
-- `ex`), either allocator mode, runs on the simulation's machine with master's meaning of the program…
FileTr : Set
FileTr = (a : Once.CCC.Codegen.AllocExpandClasses.Alloc) (inl : Bool) (ex : List String)
       → ArchSim.run-file A (Once.LinCore.Compile.ImageAndFile.fileAtᵛ (fs-numerics (ArchSim.FS A)) (FrameSemantics.fs-rooms (ArchSim.FS A)) B a inl (Once.LinCore.Bridge.Program.Build.Bridged.tl bf) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf)
                               (Once.LinCore.VCode.Apex.Image.imageV A tbl ir bf k) ex)
         ⊑ᵗ⟨ _≡_ ⟩ ⟦ just (irProgram tbl ir) ⟧IRᵗ (fs-numerics (ArchSim.FS A)) (FrameSemantics.fs-interp (ArchSim.FS A))

-- …and is what the assembler demands
FileWf : Set
FileWf = (a : Once.CCC.Codegen.AllocExpandClasses.Alloc) (inl : Bool)
       → Backend.AsmWF B (Once.LinCore.Compile.ImageAndFile.fileAtᵛ (fs-numerics (ArchSim.FS A)) (FrameSemantics.fs-rooms (ArchSim.FS A)) B a inl (Once.LinCore.Bridge.Program.Build.Bridged.tl bf) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf)
                            (Once.LinCore.VCode.Apex.Image.imageV A tbl ir bf k) (image-externs (Once.LinCore.VCode.Apex.Image.imageV A tbl ir bf k)))

-- the arch's register facts at the simulation (`Target/<arch>/VTopLink`)
module _ (rsig : ∀ e (s : Once.LinCore.Core.Syntax.Sig (fs-numerics (ArchSim.FS A))) → Once.LinCore.CoreOpt.Recognise.Table.isOp (fs-numerics (ArchSim.FS A)) e s ≡ true
               → FrameSemantics.fs-rsig (ArchSim.FS A) (Once.LinCore.Core.Syntax.Sig.info s) ≡ true)
         (I : Once.LinCore.VCode.Emit.RegisterResidue.Inst (fs-numerics (ArchSim.FS A)) {ArchSim.FS A} (Backend.reg-ops B))
         (kg : k ≤ FrameSemantics.fs-gp (ArchSim.FS A)) where

  -- ★★ the statements hold, given that the arch's table reads only its keys (`Target/<arch>/ExtMissArch`)
  file-tr : BlockEnvSound A → FileTr
  file-tr bes al inl ex = Once.LinCore.VCode.Top.Route.file-tr A tbl ir bf k _ _
                 (Once.LinCore.VCode.Top.Flat.flat-sound A tbl ir bf k rsig I kg) (Once.LinCore.VCode.Top.Flat.flat-ir A tbl ir bf k rsig I kg)
                 (Once.LinCore.VCode.Top.ImageFacts.factsT A tbl ir bf k (Once.LinCore.VCode.Image.SymbolsCompiled.symT A tbl ir bf k))
                 al inl ex (Once.LinCore.VCode.Image.ExternalMiss.ext-missV A tbl ir bf k bes)

  file-wf : FileWf
  file-wf = Once.LinCore.VCode.Top.Route.file-wf A tbl ir bf k _ _
                 (Once.LinCore.VCode.Top.Flat.flat-sound A tbl ir bf k rsig I kg) (Once.LinCore.VCode.Top.Flat.flat-ir A tbl ir bf k rsig I kg)
                 (Once.LinCore.VCode.Top.ImageFacts.factsT A tbl ir bf k (Once.LinCore.VCode.Image.SymbolsCompiled.symT A tbl ir bf k))
