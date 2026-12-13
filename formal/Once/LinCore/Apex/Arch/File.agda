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
open import Once.LinCore.Apex.ImageInterface using (ApexImage; ImageCore; apexCore; apexCore-image)

open ArchSim A
open FlatMachine {FS} using (fetch; find-thunk; module FlatState)
open FlatState using (fpc; floc; fclosure; fret; falloc)
open Once.Adequacy.ArchCorrectness.FlatCore.RunContext o FS slot-size word-eq using (Emitted)



-- (`file-wf` at a room-checked image: the pass keeps its start first)

open import Once.LinCore.Apex.Arch.Image o A
open import Once.LinCore.Apex.Arch.Expansion o A
open import Once.LinCore.Apex.Arch.CallMode o A

-- ★★ THE FILE OF ANY IMAGE THE ROUTE READS (`ImageCore`): the backend's file of the record's image
-- (`Compile.ImageAndFile.fileOfImage`, the compiler's of it in either mode, `--inline-alloc`: `true`) runs with
-- the program's trace, and is what the assembler demands. Each image's equation to the compiler's
-- moves it there: the slot path's (`NewImageF`), the register path's (`VCode.Apex.FileRoute`).
module CoreF (tbl : List IRFun) (ir : Once.IR.IR Once.IRTy.Unit Once.IRTy.Unit)
  (bf : Once.LinCore.Bridge.Program.Build.Bridged (fs-numerics FS) (Interp.sig (FrameSemantics.fs-interp FS)) tbl ir)
  (L : ImageCore A tbl ir bf) where
  open Core tbl ir bf L
  open NewImageX tbl ir bf L
  open NewImageC tbl ir bf L

  module _ (a : Once.CCC.Codegen.AllocExpandClasses.Alloc) where
    file-img : (inl : Bool) (ex : List String) → Owed
             → run-file (Once.LinCore.Compile.ImageAndFile.fileOfImage (fs-numerics FS) (FrameSemantics.fs-rooms FS) B a inl image bs ex) ⊑ᵗ⟨ _≡_ ⟩ ⟦ just (irProgram tbl ir) ⟧IRᵗ (fs-numerics FS) (FrameSemantics.fs-interp FS)
    file-img true  = file-imgˣ a
    file-img false = file-imgᶜ a

    file-wf-img : (inl : Bool) → Backend.AsmWF B (Once.LinCore.Compile.ImageAndFile.fileOfImage (fs-numerics FS) (FrameSemantics.fs-rooms FS) B a inl image bs (image-externs image))
    file-wf-img true  = file-wf-imgˣ a
    file-wf-img false = file-wf-imgᶜ a

-- ★ the slot path's: at the lowering's `Apex.ImageInterface`, along its image equation (to `imageAt`)
module NewImageF (tbl : List IRFun) (ir : Once.IR.IR Once.IRTy.Unit Once.IRTy.Unit)
  (bf : Once.LinCore.Bridge.Program.Build.Bridged (fs-numerics FS) (Interp.sig (FrameSemantics.fs-interp FS)) tbl ir)
  (L : ApexImage A tbl ir bf) where
  open NewImage tbl ir bf L
  open CoreF tbl ir bf (apexCore A tbl ir bf L)

  -- (the route's image is the record's, which is the compiler's)
  private
    img-eq : image ≡ Once.LinCore.Compile.ImageAndFile.imageAt (fs-numerics FS) (FrameSemantics.fs-gp FS) BF.tl BF.mpm
    img-eq = trans {i = image} {j = ApexImage.image L} {k = Once.LinCore.Compile.ImageAndFile.imageAt (fs-numerics FS) (FrameSemantics.fs-gp FS) BF.tl BF.mpm}
                   (apexCore-image A tbl ir bf L) (ApexImage.image-eq L)

  module _ (a : Once.CCC.Codegen.AllocExpandClasses.Alloc) where
    -- ★★ THE FILE THE COMPILER WRITES, in either mode (`--inline-alloc`: `true`)
    file-at : (inl : Bool) (ex : List String) → Owed
            → run-file (Once.LinCore.Compile.ImageAndFile.fileAt (fs-numerics FS) (FrameSemantics.fs-rooms FS) B a inl (FrameSemantics.fs-gp FS) BF.tl BF.mpm ex) ⊑ᵗ⟨ _≡_ ⟩ ⟦ just (irProgram tbl ir) ⟧IRᵗ (fs-numerics FS) (FrameSemantics.fs-interp FS)
    file-at inl ex O = subst (λ im → run-file (Once.LinCore.Compile.ImageAndFile.fileOfImage (fs-numerics FS) (FrameSemantics.fs-rooms FS) B a inl im bs ex)
                                     ⊑ᵗ⟨ _≡_ ⟩ ⟦ just (irProgram tbl ir) ⟧IRᵗ (fs-numerics FS) (FrameSemantics.fs-interp FS))
                             img-eq (file-img a inl ex O)

    file-wf-at : (inl : Bool) → Backend.AsmWF B (Once.LinCore.Compile.ImageAndFile.fileAt (fs-numerics FS) (FrameSemantics.fs-rooms FS) B a inl (FrameSemantics.fs-gp FS) BF.tl BF.mpm
                                     (image-externs (Once.LinCore.Compile.ImageAndFile.imageAt (fs-numerics FS) (FrameSemantics.fs-gp FS) BF.tl BF.mpm)))
    file-wf-at inl = subst (λ im → Backend.AsmWF B (Once.LinCore.Compile.ImageAndFile.fileOfImage (fs-numerics FS) (FrameSemantics.fs-rooms FS) B a inl im bs (image-externs im)))
                           img-eq (file-wf-img a inl)
