-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.Apex.Arch.File (was `ApexFile`, T4b) — (split from `Apex` for its build time) plan 0.146 B1.7c (D465): ★ THE NEW IMAGE ON ANY ARCH.
--
-- An arch is an `ArchSim` (`Adequacy.ArchCorrectness.Interface`). Over it,
-- the compiled program's new image (the bridge's facts `bf`, D460–D462) has
-- the program's trace: the flat theorem (`FlatTop.ExprApex`) at the arch's
-- start, the image's shape facts (`ImageAll`, `ImageGuard`, and what it
-- still owes, `Owed`: B1.7b), its arith table (D464: `ImageOwned`), into
-- the arch's theorem (`ArchSim.sim`). Nothing here names an arch.
-- (`LinCore.Apex`, 102 s, split along its parts, no proof changed; see
-- `Apex.Arch.Image`.)
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Name using (CanonicalName)
open import Once.Adequacy.ArchCorrectness.Interface using (ArchSim; module ArchSim)
open import Once.Target.Backend using (Backend; module Backend)

module Once.LinCore.Apex.Arch.File (o : CanonicalName) {B : Backend} (A : ArchSim o B) where

open import Data.List.Base using (List)
open import Data.String.Base using (String)
open import Data.Maybe.Base using (just)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; subst; trans)
open import Once.Spec.Trace using (_⊑ᵗ⟨_⟩_)
open import Once.Adequacy.MachineTrace using (module Machine)
open import Once.Denotation.ProgramTrace using (⟦_⟧IRᵗ)
open import Once.Denotation.Program using (IRFun; irProgram)
open import Once.IR.Semantics.Trace using (module Interp)
open import Once.CCC.FrameSemantics using (fs-numerics; module FrameSemantics)
open import Once.CCC.Machine.SMCore
  using (AbstractTrace; AbstractInstr; instr-ctrl; c-ret; c-start; start-stack-words; instr-call-closure; instr-sigop; instr-alloc-heap; instr-free-heap; SV-Ptr; SV-Code; module LocState; module AllocState)
open import Data.Bool.Base using (Bool; true; false)
open import Once.CCC.Machine.Flat using (module FlatMachine)
import Once.Adequacy.ArchCorrectness.FlatCore.RunContext
import Once.IR
import Once.IRTy
import Once.LinCore.Bridge.Program.Build
import Once.LinCore.Compile.ImageAndFile
import Once.CCC.Codegen.AllocExpandClasses
open import Once.CCC.Codegen.ImageExterns using (image-externs)
open import Once.LinCore.Apex.ImageInterface using (ImageCore; module ImageCore)

open ArchSim A
open FlatMachine {FS} using (fetch; find-thunk; module FlatState)
open FlatState using (fpc; floc; fclosure; fret; falloc)
open Once.Adequacy.ArchCorrectness.FlatCore.RunContext o FS slot-size word-eq using (Emitted)



-- (`file-wf` at a room-checked image: the pass keeps its start first)

open import Once.LinCore.Apex.Arch.Image o A
open import Once.LinCore.Apex.Arch.Expansion o A
open import Once.LinCore.Apex.Arch.CallMode o A

-- ★★ THE FILE OF ANY IMAGE THE ROUTE READS (`ImageCore`), at the allocator mode it is emitted for (`inl`:
-- `--inline-alloc`, the expansion; else the call mode): the backend's file of the record's image
-- (`Compile.ImageAndFile.fileOfImage`, the compiler's of it) runs with the program's trace, and is what
-- the assembler demands. Each image's equation to the compiler's moves it there (`VCode.Apex.FileRoute`).
module CoreF (tbl : List IRFun) (ir : Once.IR.IR Once.IRTy.Unit Once.IRTy.Unit)
  (bf : Once.LinCore.Bridge.Program.Build.Bridged (fs-numerics FS) (Interp.sig (FrameSemantics.fs-interp FS)) tbl ir) where

  file-img : ∀ {inl} (L : ImageCore A tbl ir bf inl) (a : Once.CCC.Codegen.AllocExpandClasses.Alloc) (ex : List String) → Core.Owed tbl ir bf L
           → run-file (Once.LinCore.Compile.ImageAndFile.fileOfImage (fs-numerics FS) (FrameSemantics.fs-rooms FS) B a inl (ImageCore.image L) (Core.bs tbl ir bf L) ex)
             ⊑ᵗ⟨ _≡_ ⟩ ⟦ just (irProgram tbl ir) ⟧IRᵗ (fs-numerics FS) (FrameSemantics.fs-interp FS)
  file-img {true}  L a = NewImageX.file-imgˣ tbl ir bf L a
  file-img {false} L a = NewImageC.file-imgᶜ tbl ir bf L a

  file-wf-img : ∀ {inl} (L : ImageCore A tbl ir bf inl) (a : Once.CCC.Codegen.AllocExpandClasses.Alloc)
              → Backend.AsmWF B (Once.LinCore.Compile.ImageAndFile.fileOfImage (fs-numerics FS) (FrameSemantics.fs-rooms FS) B a inl (ImageCore.image L) (Core.bs tbl ir bf L) (image-externs (ImageCore.image L)))
  file-wf-img {true}  L a = NewImageX.file-wf-imgˣ tbl ir bf L a
  file-wf-img {false} L a = NewImageC.file-wf-imgᶜ tbl ir bf L a
