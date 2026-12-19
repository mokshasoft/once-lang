-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Top.FileFacts — plan 0.159: ★★ WHAT IS CLAIMED OF THE COMPILER'S `--vcode` FILE, in one allocator
-- mode: it runs on the simulation's machine with the program's meaning (`FileTr`), and is what the assembler demands
-- (`FileWf`). Proved by `VCode.Top.File`.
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
import Once.IR
import Once.IRTy
import Once.CCC.Codegen.AllocExpandClasses
import Once.LinCore.Core.Syntax
import Once.LinCore.Bridge.Program.Build
import Once.LinCore.Compile.ImageAndFile
import Once.LinCore.VCode.Apex.Image

module Once.LinCore.VCode.Top.FileFacts {o : CanonicalName} {B : Backend} (A : ArchSim o B) (tbl : List IRFun)
       (ir : Once.IR.IR Once.IRTy.Unit Once.IRTy.Unit)
       (bf : Once.LinCore.Bridge.Program.Build.Bridged (fs-numerics (ArchSim.FS A)) (Interp.sig (FrameSemantics.fs-interp (ArchSim.FS A))) tbl ir)
       (k : ℕ) where

-- ★★ THE STATEMENTS. The file the compiler writes for `--vcode` (`Emit.fileOfᵛ`, at the image's externs
-- `ex`), either allocator mode, runs on the simulation's machine with master's meaning of the program…
FileTr : Once.CCC.Codegen.AllocExpandClasses.Alloc → Bool → Set
FileTr a inl = (ex : List String) → ArchSim.run-file A (Once.LinCore.Compile.ImageAndFile.fileAtᵛ (fs-numerics (ArchSim.FS A)) (FrameSemantics.fs-rooms (ArchSim.FS A)) B a inl (Once.LinCore.Bridge.Program.Build.Bridged.tl bf) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf)
                               (Once.LinCore.VCode.Apex.Image.imageV A tbl ir bf k inl a) ex)
         ⊑ᵗ⟨ _≡_ ⟩ ⟦ just (irProgram tbl ir) ⟧IRᵗ (fs-numerics (ArchSim.FS A)) (FrameSemantics.fs-interp (ArchSim.FS A))

-- …and is what the assembler demands
FileWf : Once.CCC.Codegen.AllocExpandClasses.Alloc → Bool → Set
FileWf a inl = Backend.AsmWF B (Once.LinCore.Compile.ImageAndFile.fileAtᵛ (fs-numerics (ArchSim.FS A)) (FrameSemantics.fs-rooms (ArchSim.FS A)) B a inl (Once.LinCore.Bridge.Program.Build.Bridged.tl bf) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf)
                            (Once.LinCore.VCode.Apex.Image.imageV A tbl ir bf k inl a) (image-externs (Once.LinCore.VCode.Apex.Image.imageV A tbl ir bf k inl a)))
