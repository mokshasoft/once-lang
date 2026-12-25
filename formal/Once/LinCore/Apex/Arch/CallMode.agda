-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.Apex.Arch.CallMode (was `ApexC`, T4b) — (split from `Apex` for its build time) plan 0.146 B1.7c (D465): ★ THE NEW IMAGE ON ANY ARCH.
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
open import Once.Adequacy.ArchCorrectness.Interface using (ArchSim; module ArchSim)
open import Once.Target.Backend using (Backend; module Backend; file-table)
import Data.Nat

module Once.LinCore.Apex.Arch.CallMode (o : CanonicalName) {B : Backend} (A : ArchSim o B) where

open import Data.Unit.Base using (tt)
open import Data.List.Base using (List)
open import Data.String.Base using (String)
open import Data.Maybe.Base using (just)
import Data.Nat
open import Relation.Binary.PropositionalEquality.Core using (_≡_; subst; sym)
open import Once.Spec.Trace using (_⊑ᵗ⟨_⟩_)
open import Once.Adequacy.MachineTrace using (module Machine)
open import Once.Denotation.ProgramTrace using (⟦_⟧IRᵗ)
open import Once.Denotation.Program using (IRFun; irProgram)
open import Once.IR.Semantics.Trace using (module Interp)
open import Once.CCC.FrameSemantics using (fs-numerics; module FrameSemantics)
open import Once.CCC.Machine.SMCore
  using (AbstractTrace; AbstractInstr; instr-ctrl; c-ret; c-start; start-stack-words; instr-call-closure; instr-sigop; instr-alloc-heap; instr-free-heap; SV-Ptr; SV-Code; module LocState; module AllocState; CmpFit)
import Once.Adequacy.ArchCorrectness.FlatCore.CmpFitKeep
open import Data.Bool.Base using (false)
open import Once.CCC.Machine.Flat using (module FlatMachine)
import Once.Adequacy.ArchCorrectness.FlatCore.RunContext
import Once.IR
import Once.IRTy
import Once.LinCore.Bridge.Program.Build
import Once.LinCore.Compile.ImageAndFile
import Once.CCC.Codegen.AllocExpandClasses
import Data.Nat
open import Once.CCC.Codegen.ImageExterns using (image-externs)
open import Once.LinCore.Apex.ImageInterface using (ImageCore)

open ArchSim A
open FlatMachine {FS} using (fetch; find-thunk; module FlatState)
open FlatState using (fpc; floc; fclosure; fret; falloc)
open Once.Adequacy.ArchCorrectness.FlatCore.RunContext o FS slot-size word-eq using (Emitted)



-- (`file-wf` at a room-checked image: the pass keeps its start first)

open import Once.LinCore.Apex.Arch.Image o A

open import Once.LinCore.Apex.Arch.CallModeHelpers o A

module NewImageC (tbl : List IRFun) (ir : Once.IR.IR Once.IRTy.Unit Once.IRTy.Unit)
  (bf : Once.LinCore.Bridge.Program.Build.Bridged (fs-numerics FS) (Interp.sig (FrameSemantics.fs-interp FS)) tbl ir)
  (L : ImageCore A tbl ir bf false) where
  open Core tbl ir bf L
  open NewImageCH tbl ir bf L

  module _ (a : Once.CCC.Codegen.AllocExpandClasses.Alloc) where
    open ByAlloc a

    conc-trᶜ : Owed
             → Machine.trace (δ env (compile P‴)) init ⊑ᵗ⟨ _≡_ ⟩ ⟦ just (irProgram tbl ir) ⟧IRᵗ (fs-numerics FS) (FrameSemantics.fs-interp FS)
    conc-trᶜ O = XC.sim-call PLC.C PLC.small PLC.in-range PLC.fits (irProgram tbl ir) LI.budget start-stack-words LI.tail env
                   ksᶜ (CL.Sz imageᵒ) PLC.uniform
                   emitted LI.flat-sound
                   ks-pos (λ k m → OS.outline-sz ksᶜ LI.budget start-stack-words LI.tail k m) ks-in
                   (λ q k f → OS.in-dsizes-chain image (Data.Nat.suc q) k f) (λ q r k f → OS.in-dsizes-bumpt image (Data.Nat.suc q) r k f) SW.skip-apart SW.calls-apart out-at SW.skip-labels
                   SW.img-path SW.jmp-path SW.br-path SW.brr-path LI.no-lrec LI.no-srec LI.no-list
                   (table P‴ bs namedᶜ (ext-missᶜ O)) LI.flat-ir

    -- ★★ THE CALL MODE'S FILE (what the compiler writes by default) runs with the program's trace,
    -- and is what the assembler demands
    -- (as the file of the record's image: `Compile.ImageAndFile.fileOfImage`; the compiler's is it along the
    -- image's equation, `Apex.Arch.File`/`VCode.Apex.FileRoute`)
    file-imgᶜ : (ex : List String) → Owed
              → run-file (Once.LinCore.Compile.ImageAndFile.fileOfImage (fs-numerics FS) (FrameSemantics.fs-rooms FS) B a false image bs ex) ⊑ᵗ⟨ _≡_ ⟩ ⟦ just (irProgram tbl ir) ⟧IRᵗ (fs-numerics FS) (FrameSemantics.fs-interp FS)
    file-imgᶜ ex O =
      subst (λ T → T ⊑ᵗ⟨ _≡_ ⟩ ⟦ just (irProgram tbl ir) ⟧IRᵗ (fs-numerics FS) (FrameSemantics.fs-interp FS)) (sym (file-runs P‴ bs ex)) (conc-trᶜ O)

    file-wfᶜ : Backend.AsmWF B (Backend.file B P‴ (file-table (Backend.payload B) bs) (image-externs image))
    file-wfᶜ = wf-room _ _ _ bs (image-externs image) (SW.Xc.image-wfᶜ PLC.C)
                 (Once.Adequacy.ArchCorrectness.FlatCore.CmpFitKeep.room-fit {FS} (FrameSemantics.fs-rooms FS) imageᶜ
                    (CDC.exp-all (Once.Adequacy.ArchCorrectness.FlatCore.CmpFitKeep.gen-fit {FS}) (λ o _ a → CDC.list-gen tt o a) (λ i f _ → f) 0 imageᵒ
                       (Once.Adequacy.ArchCorrectness.FlatCore.CmpFitKeep.outline-fit {FS} ksᶜ image LI.core-fit) (Emitted.em-alloc emᵒ)))
    file-wf-imgᶜ : Backend.AsmWF B (Once.LinCore.Compile.ImageAndFile.fileOfImage (fs-numerics FS) (FrameSemantics.fs-rooms FS) B a false image bs (image-externs image))
    file-wf-imgᶜ = file-wfᶜ

