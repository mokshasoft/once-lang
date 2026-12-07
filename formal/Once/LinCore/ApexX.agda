-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.ApexX — (split from `Apex` for its build time) plan 0.146 B1.7c (D465): ★ THE NEW IMAGE ON ANY ARCH.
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
open import Data.Nat using (ℕ)
open import Once.LinCore.Flat using (Base; int; float)

module Once.LinCore.ApexX (o : CanonicalName) {B : Backend} (A : ArchSim o B) where

open import Data.List using (List; []; _∷_)
open import Once.LinCore.Loader using (bw)
open import Data.String using (String)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (Σ; _×_; _,_)
open import Data.Nat using (_<_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; subst₂; sym)
import Data.List.Relation.Unary.All
open import Data.List.Membership.Propositional using (_∈_)
open import Once.Spec.Trace using (_⊑ᵗ⟨_⟩_)
open import Once.Adequacy.MachineTrace using (module Machine)
open import Once.Denotation.ProgramTrace using (⟦_⟧IRᵗ)
open import Once.Denotation.Program using (IRFun; irProgram)
open import Once.IR.Semantics.Trace using (module Interp)
open import Once.CCC.FrameSemantics using (fs-numerics; fs-ffi; module FrameSemantics)
open import Once.CCC.Codegen.RoomChecks using (room-checks; room-rest; room-checks-∷; rsv-of)
open import Once.CCC.Machine.SMCore
  using (AbstractTrace; AbstractInstr; instr-ctrl; c-ret; c-start; start-stack-words; instr-call-closure; instr-sigop; instr-alloc-heap; instr-free-heap; SV-Ptr; SV-Code; module LocState; module AllocState)
open import Data.Sum using (_⊎_)
open import Data.Bool using (Bool; true; false)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Label using (LabelId)
open import Once.Memory.HeapAddress using (HeapLocation; sucHL)
open import Once.Arith.Machine.IR using (ArithBlock)
import Once.Adequacy.BlockTable as BT
import Once.Adequacy.ArchCorrectness.FlatCore.RunContext
import Once.IR
import Once.IRTy
import Once.LinCore.MachineLit
import Once.LinCore.FlatTop
import Once.LinCore.ExprBuild
import Once.LinCore.ImageAll
import Once.LinCore.ImageGuard
import Once.LinCore.ImageOwned
import Once.LinCore.ImageBlocks
import Once.LinCore.Keys
import Once.LinCore.ExprImage
import Once.LinCore.ImageSyms
import Once.Adequacy.ArchCorrectness.ExpandSim
import Once.Adequacy.ArchCorrectness.ExpandSimCall
import Once.Adequacy.ArchCorrectness.OutlineEmitted
import Once.CCC.Codegen.AllocOutline
import Once.CCC.Codegen.AllocOutlineSizes
import Once.CCC.Codegen.AllocExpandClasses
import Once.CCC.Codegen.AllocExpandEmitted
import Once.CCC.Codegen.AllocExpand
import Once.SigOp.Info
import Data.Nat
import Data.List.Relation.Unary.Any
open import Once.CCC.Codegen.ImageExterns using (image-externs; ImageWF)
open import Once.LinCore.ApexImage using (ApexImage)

open ArchSim A
open FlatMachine {FS} using (fetch; find-thunk; module FlatState)
open FlatState using (fpc; floc; fclosure; fret; falloc)
open Once.Adequacy.ArchCorrectness.FlatCore.RunContext o FS slot-size word-eq using (Emitted)



-- (`file-wf` at a room-checked image: the pass keeps its start first)

open import Once.LinCore.Apex o A

module NewImageX (tbl : List IRFun) (ir : Once.IR.IR Once.IRTy.Unit Once.IRTy.Unit)
  (bf : Once.LinCore.ExprBuild.Bridged (fs-numerics FS) (Interp.sig (FrameSemantics.fs-interp FS)) tbl ir)
  (L : ApexImage A tbl ir bf) where
  open NewImage tbl ir bf L

  ------------------------------------------------------------------------
  -- ★★ THE ALLOCATOR'S EXPANSION OF THE IMAGE ON THE ARCH (D470, the slab:
  -- `AllocExpandClasses.slab`): cells reused through free lists, the same trace
  ------------------------------------------------------------------------

  -- (the compiler's choice of allocator, `--alloc`)
  module _ (a : Once.CCC.Codegen.AllocExpandClasses.Alloc) where
    module XS = Once.Adequacy.ArchCorrectness.ExpandSim o A
    module PL = Once.CCC.Codegen.AllocExpandClasses.Choice a image
    module CL = Once.CCC.Codegen.AllocExpandClasses
    module CLF = Once.CCC.Codegen.AllocExpandClasses.Fetch {FS}
    module CD = Once.CCC.Codegen.AllocExpandEmitted.Code {FS} PL.C PL.small PL.in-range PL.fits
    module EM = Once.CCC.Codegen.AllocExpandEmitted {FS}

    imageˣ : AbstractTrace
    imageˣ = Once.CCC.Codegen.AllocExpand.expand PL.C image

    P″ : AbstractTrace
    P″ = room-checks imageˣ

    private
      -- an op the room-checked expansion calls is one the room-checked image calls
      sig-back : ∀ {A B} (si : Once.SigOp.Info.SigOpInfo A B) → instr-sigop si ∈ P″ → instr-sigop si ∈ P′
      sig-back si m = EM.∈-room image (CD.exp-sig 0 image (Emitted.em-alloc emitted) si (EM.room-sig imageˣ si m)) (λ _ _ ())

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
                   SW.img-path SW.jmp-path SW.br-path SW.brr-path LI.no-lrec LI.no-srec emitted
                   LI.flat-sound
                   (table P″ bs namedˣ (ext-missˣ O)) LI.flat-ir

    -- ★★ THE FILE OF THE EXPANSION (what the compiler writes: `ExprImage.fileAt`) runs with the
    -- program's trace, and is what the assembler demands
    file-trˣ : (ex : List String) → Owed
             → run-file (Backend.file B P″ (file-table (Backend.payload B) bs) ex) ⊑ᵗ⟨ _≡_ ⟩ ⟦ just (irProgram tbl ir) ⟧IRᵗ (fs-numerics FS) (FrameSemantics.fs-interp FS)
    file-trˣ ex O = subst (λ T → T ⊑ᵗ⟨ _≡_ ⟩ ⟦ just (irProgram tbl ir) ⟧IRᵗ (fs-numerics FS) (FrameSemantics.fs-interp FS)) (sym (file-runs P″ bs ex)) (conc-trˣ O)

    file-atˣ : (ex : List String) → Owed
             → run-file (Once.LinCore.ExprImage.fileAt (fs-numerics FS) B a true (FrameSemantics.fs-gp FS) BF.tl BF.mpm ex) ⊑ᵗ⟨ _≡_ ⟩ ⟦ just (irProgram tbl ir) ⟧IRᵗ (fs-numerics FS) (FrameSemantics.fs-interp FS)
    file-atˣ ex O = subst (λ im → run-file (Once.LinCore.ExprImage.fileOfImage (fs-numerics FS) B a true im bs ex)
                                   ⊑ᵗ⟨ _≡_ ⟩ ⟦ just (irProgram tbl ir) ⟧IRᵗ (fs-numerics FS) (FrameSemantics.fs-interp FS))
                          image-eq (file-trˣ ex O)

    -- (in the image's own names: the file's shape is the room-checked expansion's)
    file-wfˣ : Backend.AsmWF B (Backend.file B P″ (file-table (Backend.payload B) bs) (image-externs image))
    file-wfˣ = wf-room _ _ _ bs (image-externs image) (SW.Xp.image-wfˣ PL.C)
    file-wf-atˣ : Backend.AsmWF B (Once.LinCore.ExprImage.fileAt (fs-numerics FS) B a true (FrameSemantics.fs-gp FS) BF.tl BF.mpm
                                     (image-externs (Once.LinCore.ExprImage.imageAt (fs-numerics FS) (FrameSemantics.fs-gp FS) BF.tl BF.mpm)))
    file-wf-atˣ = subst (λ im → Backend.AsmWF B (Once.LinCore.ExprImage.fileOfImage (fs-numerics FS) B a true im bs (image-externs im)))
                        image-eq file-wfˣ


