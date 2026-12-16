-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Top.File (was `VTop`, T4b) — plan 0.159 (D743 item 7, D750, D752): ★★ THE FIRST
-- CATA'S `--vcode` FILE AT ANY `ArchSim`: `VCode.Top.FlatFacts` (the flat theorem at
-- the compiler's image and the simulation's start; a parameter, given at the arch's root by `VCode.Top.Flat`), `VCode.Top.ImageFacts` (the image's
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
                               (Once.LinCore.VCode.Apex.Image.imageV A tbl ir bf k inl a) ex)
         ⊑ᵗ⟨ _≡_ ⟩ ⟦ just (irProgram tbl ir) ⟧IRᵗ (fs-numerics (ArchSim.FS A)) (FrameSemantics.fs-interp (ArchSim.FS A))

-- …and is what the assembler demands
FileWf : Set
FileWf = (a : Once.CCC.Codegen.AllocExpandClasses.Alloc) (inl : Bool)
       → Backend.AsmWF B (Once.LinCore.Compile.ImageAndFile.fileAtᵛ (fs-numerics (ArchSim.FS A)) (FrameSemantics.fs-rooms (ArchSim.FS A)) B a inl (Once.LinCore.Bridge.Program.Build.Bridged.tl bf) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf)
                            (Once.LinCore.VCode.Apex.Image.imageV A tbl ir bf k inl a) (image-externs (Once.LinCore.VCode.Apex.Image.imageV A tbl ir bf k inl a)))

-- the arch's register facts at the simulation (`Target/<arch>/VTopLink`)
module _ (I : Once.LinCore.VCode.Emit.RegisterResidue.Inst (fs-numerics (ArchSim.FS A)) {ArchSim.FS A} (Backend.reg-ops B))
         -- the flat theorem at the compiler's image (`VCode.Top.Flat`)
         (fs : Once.LinCore.VCode.Top.FlatFacts.FlatSound A tbl ir bf k) (fi : Once.LinCore.VCode.Top.FlatFacts.FlatIr A tbl ir bf k)
         -- no loop of the image holds a free list itself (plan 0.159: the other programs' theorem is owed, `VCodeCorrect`)
         (nl : ∀ inl al → Once.LinCore.VCode.Image.Facts.IP.NoList A tbl ir bf k inl al) where

  -- ★★ the statements hold, given that the arch's table reads only its keys (`Target/<arch>/ExtMissArch`)
  file-tr : BlockEnvSound A → FileTr
  file-tr bes al inl ex = Once.LinCore.VCode.Top.Route.file-tr A tbl ir bf k inl al _ _
                 (fs inl al) (fi inl al)
                 (Once.LinCore.VCode.Top.ImageFacts.factsT A tbl ir bf k inl al (Once.LinCore.VCode.Emit.RegisterResidue.Inst.memop I) (Once.LinCore.VCode.Emit.RegisterResidue.Inst.immop I) (nl inl al) (Once.LinCore.VCode.Image.SymbolsCompiled.symT A tbl ir bf k inl al))
                 al ex (Once.LinCore.VCode.Image.ExternalMiss.ext-missV A tbl ir bf k inl al bes)

  file-wf : FileWf
  file-wf al inl = Once.LinCore.VCode.Top.Route.file-wf A tbl ir bf k inl al _ _
                 (fs inl al) (fi inl al)
                 (Once.LinCore.VCode.Top.ImageFacts.factsT A tbl ir bf k inl al (Once.LinCore.VCode.Emit.RegisterResidue.Inst.memop I) (Once.LinCore.VCode.Emit.RegisterResidue.Inst.immop I) (nl inl al) (Once.LinCore.VCode.Image.SymbolsCompiled.symT A tbl ir bf k inl al)) al
