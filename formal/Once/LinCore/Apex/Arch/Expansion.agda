-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.Apex.Arch.Expansion (was `ApexX`, T4b) — (split from `Apex` for its build time) plan 0.146 B1.7c (D465): ★ THE NEW IMAGE ON ANY ARCH.
--
-- An arch is an `ArchSim` (`Adequacy.ArchCorrectness.Interface`). Over it,
-- the compiled program's new image (the bridge's facts `bf`, D460–D462) has
-- the program's trace: the flat theorem (`FlatTop.ExprApex`) at the arch's
-- start, the image's shape facts (`ImageAll`, `ImageGuard`, and what it
-- still owes, `Owed`: B1.7b), its arith table (D464: `ImageOwned`), into
-- the arch's theorem (`ArchSim.sim`). Nothing here names an arch.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Name using (CanonicalName)
open import Once.Adequacy.ArchCorrectness.Interface using (ArchSim; module ArchSim; ExtMiss)
open import Once.Target.Backend using (Backend; module Backend; file-table)

module Once.LinCore.Apex.Arch.Expansion (o : CanonicalName) {B : Backend} (A : ArchSim o B) where

open import Data.Unit.Base using (tt)
open import Data.List using (List)
open import Data.String.Base using (String)
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; subst; sym)
import Data.List.Relation.Unary.All
open import Data.List.Membership.Propositional using (_∈_)
open import Once.Spec.Trace using (_⊑ᵗ⟨_⟩_)
open import Once.Adequacy.MachineTrace using (module Machine)
open import Once.Denotation.ProgramTrace using (⟦_⟧IRᵗ)
open import Once.Denotation.Program using (IRFun; irProgram)
open import Once.IR.Semantics.Trace using (module Interp)
open import Once.CCC.FrameSemantics using (fs-numerics; module FrameSemantics)
open import Once.CCC.Codegen.RoomChecks using (module Rooms)
open import Once.CCC.Machine.SMCore
  using (AbstractTrace; AbstractInstr; instr-ctrl; c-ret; c-start; start-stack-words; instr-call-closure; instr-sigop; instr-alloc-heap; instr-free-heap; SV-Ptr; SV-Code; module LocState; module AllocState; CmpFit)
import Once.Adequacy.ArchCorrectness.FlatCore.CmpFitKeep
open import Data.Bool.Base using (Bool; true)
open import Once.CCC.Machine.Flat using (module FlatMachine)
import Once.Adequacy.BlockTable as BT
import Once.Adequacy.ArchCorrectness.FlatCore.RunContext
import Once.IR
import Once.IRTy
import Once.LinCore.Bridge.Program.Build
import Once.LinCore.Compile.ImageAndFile
import Once.Adequacy.ArchCorrectness.ExpandSim
import Once.CCC.Codegen.AllocExpandClasses
import Once.CCC.Codegen.AllocClassFacts
import Once.CCC.Codegen.AllocExpandEmitted
import Once.CCC.Codegen.AllocExpand
import Once.SigOp.Info
open import Once.CCC.Codegen.ImageExterns using (image-externs)
open import Once.LinCore.Apex.ImageInterface using (ImageCore)

open ArchSim A
open FlatMachine {FS} using (fetch; find-thunk; module FlatState)
open FlatState using (fpc; floc; fclosure; fret; falloc)
open Once.Adequacy.ArchCorrectness.FlatCore.RunContext o FS slot-size word-eq using (Emitted)



-- (`file-wf` at a room-checked image: the pass keeps its start first)

open import Once.LinCore.Apex.Arch.Image o A

module NewImageX (tbl : List IRFun) (ir : Once.IR.IR Once.IRTy.Unit Once.IRTy.Unit)
  (bf : Once.LinCore.Bridge.Program.Build.Bridged (fs-numerics FS) (Interp.sig (FrameSemantics.fs-interp FS)) tbl ir)
  {inl : Bool} (L : ImageCore A tbl ir bf inl) where
  open Core tbl ir bf L

  ------------------------------------------------------------------------
  -- ★★ THE ALLOCATOR'S EXPANSION OF THE IMAGE ON THE ARCH (D470, the slab:
  -- `AllocExpandClasses.slab`): cells reused through free lists, the same trace
  ------------------------------------------------------------------------

  -- (the compiler's choice of allocator, `--alloc`)
  module _ (a : Once.CCC.Codegen.AllocExpandClasses.Alloc) where
    private
      module XS = Once.Adequacy.ArchCorrectness.ExpandSim o A using (sim-exp)
      module PL = Once.CCC.Codegen.AllocClassFacts.Choice a image using (C; fits; in-range; small; uniform)
      module CL = Once.CCC.Codegen.AllocExpandClasses using (Sz)
      module CLF = Once.CCC.Codegen.AllocClassFacts.Fetch {FS} using (sz-alloc; sz-chain; sz-free)
      module CD = Once.CCC.Codegen.AllocExpandEmitted.Code {FS} PL.C PL.small PL.in-range PL.fits using (exp-all; exp-sig; list-gen)
      module EM = Once.CCC.Codegen.AllocExpandEmitted {FS} using (room-sig; ∈-room)

    imageˣ : AbstractTrace
    imageˣ = Once.CCC.Codegen.AllocExpand.expand PL.C image

    P″ : AbstractTrace
    P″ = Rooms.room-checks (FrameSemantics.fs-rooms FS) imageˣ

    private
      -- an op the room-checked expansion calls is one the room-checked image calls
      sig-back : ∀ {A B} (si : Once.SigOp.Info.SigOpInfo A B) → instr-sigop si ∈ P″ → instr-sigop si ∈ P′
      sig-back si m = EM.∈-room (FrameSemantics.fs-rooms FS) image (CD.exp-sig 0 image (Emitted.em-alloc emitted) si (EM.room-sig (FrameSemantics.fs-rooms FS) imageˣ si m)) (λ _ _ ())

    namedˣ : Data.List.Relation.Unary.All.All (BT.SigNamed bs) P″
    namedˣ = Data.List.Relation.Unary.All.tabulate λ {i} m {A} {B} si e →
      LI.named-op si (sig-back si (subst (λ j → j ∈ P″) e m))

    -- the image's owed fact, at the expansion (its ops are the image's)
    ext-missˣ : Owed → ExtMiss FS env P″
    ext-missˣ O si k ex f =
      let (k′ , f′) = ∈-fetch P′ (sig-back si (fetch-∈ P″ k f)) in Owed.o-ext-miss O si k′ ex f′

    conc-trˣ : Owed
             → Machine.trace (δ env (compile P″)) init ⊑ᵗ⟨ _≡_ ⟩ ⟦ just (irProgram tbl ir) ⟧IRᵗ (fs-numerics FS) (FrameSemantics.fs-interp FS)
    conc-trˣ O = XS.sim-exp PL.C PL.small PL.in-range PL.fits (irProgram tbl ir) LI.budget start-stack-words LI.tail env
                   (CL.Sz image) PL.uniform (CLF.sz-alloc image) (CLF.sz-free image) (CLF.sz-chain image)
                   SW.img-path SW.jmp-path SW.br-path SW.brr-path LI.no-lrec LI.no-srec LI.no-list emitted
                   LI.flat-sound
                   (table P″ bs namedˣ (ext-missˣ O)) LI.flat-ir

    -- ★★ THE FILE OF THE EXPANSION (`Compile.ImageAndFile.fileOfImage`) runs with the
    -- program's trace, and is what the assembler demands
    file-trˣ : (ex : List String) → Owed
             → run-file (Backend.file B P″ (file-table (Backend.payload B) bs) ex) ⊑ᵗ⟨ _≡_ ⟩ ⟦ just (irProgram tbl ir) ⟧IRᵗ (fs-numerics FS) (FrameSemantics.fs-interp FS)
    file-trˣ ex O = subst (λ T → T ⊑ᵗ⟨ _≡_ ⟩ ⟦ just (irProgram tbl ir) ⟧IRᵗ (fs-numerics FS) (FrameSemantics.fs-interp FS)) (sym (file-runs P″ bs ex)) (conc-trˣ O)

    -- (the same, as the file of the record's image: `Compile.ImageAndFile.fileOfImage`; the compiler's is it
    -- along the image's equation, `Apex.Arch.File`/`VCode.Apex.FileRoute`)
    file-imgˣ : (ex : List String) → Owed
              → run-file (Once.LinCore.Compile.ImageAndFile.fileOfImage (fs-numerics FS) (FrameSemantics.fs-rooms FS) B a true image bs ex) ⊑ᵗ⟨ _≡_ ⟩ ⟦ just (irProgram tbl ir) ⟧IRᵗ (fs-numerics FS) (FrameSemantics.fs-interp FS)
    file-imgˣ = file-trˣ

    -- (in the image's own names: the file's shape is the room-checked expansion's)
    file-wfˣ : Backend.AsmWF B (Backend.file B P″ (file-table (Backend.payload B) bs) (image-externs image))
    file-wfˣ = wf-room _ _ _ bs (image-externs image) (SW.Xp.image-wfˣ PL.C)
                 (Once.Adequacy.ArchCorrectness.FlatCore.CmpFitKeep.room-fit {FS} (FrameSemantics.fs-rooms FS) imageˣ
                    (CD.exp-all (Once.Adequacy.ArchCorrectness.FlatCore.CmpFitKeep.gen-fit {FS}) (λ o _ a → CD.list-gen tt o a) (λ i f _ → f) 0 image LI.core-fit (Emitted.em-alloc emitted)))
    file-wf-imgˣ : Backend.AsmWF B (Once.LinCore.Compile.ImageAndFile.fileOfImage (fs-numerics FS) (FrameSemantics.fs-rooms FS) B a true image bs (image-externs image))
    file-wf-imgˣ = file-wfˣ


