-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Apex.FileRoute (was `ApexFileV`, T4b) — plan 0.159 (D743 item 7, D750's left-over):
-- ★★ THE APEX'S ROUTE AT THE `--vcode` IMAGE.
--
-- The route to the arch's theorem (`Apex.Arch.Image.Core`, `Apex.Arch.Expansion`, `Apex.Arch.CallModeHelpers`, `Apex.Arch.CallMode`,
-- `Apex.Arch.File.CoreF`) is over what it reads of an image (`Apex.ImageInterface.ImageCore`),
-- at the record's own image `shaped budget tail`. The register lowering's
-- record (`VCode.Apex.Image`) is one (`coreV`); its file, the backend's of that
-- image (`Compile.ImageAndFile.fileOfImage`, either allocator mode), is the compiler's
-- `--vcode` file (`Compile.ImageAndFile.fileAtᵛ … (imageV k)`, its externs the image's)
-- along the image equation (`VCode.Apex.Image.file-route`, `file-route-ex`).
--
-- What it reads beyond the record: the image's `Owed` (`Apex.Arch.Image.Core.Owed`: its
-- externals miss its table, as the slot path's `Top.file★` takes it).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Name using (CanonicalName)
open import Once.Adequacy.ArchCorrectness.Interface using (ArchSim; module ArchSim)
open import Once.Target.Backend using (Backend; module Backend)
open import Data.Nat.Base using (ℕ)
open import Data.Bool.Base using (Bool)
open import Data.List.Base using (List)
open import Data.String.Base using (String)
open import Data.Maybe.Base using (just)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; subst; cong; trans)
open import Once.Spec.Trace using (_⊑ᵗ⟨_⟩_)
open import Once.Denotation.ProgramTrace using (⟦_⟧IRᵗ)
open import Once.Denotation.Program using (IRFun; irProgram)
open import Once.IR.Semantics.Trace using (module Interp)
open import Once.CCC.FrameSemantics using (fs-numerics; module FrameSemantics)
open import Once.CCC.Codegen.ImageExterns using (image-externs)
open import Once.LinCore.Apex.ImageInterface using (ImageCore)
open import Once.LinCore.VCode.Apex.Image using (ApexImageV; module ApexImageV; module ImgFactsV; imageV; file-route; file-route-ex)
import Once.CCC.Codegen.AllocExpandClasses
import Once.LinCore.Bridge.Program.Build
import Once.LinCore.Compile.ImageAndFile
import Once.LinCore.Apex.Arch.Image
import Once.LinCore.Apex.Arch.File
import Once.LinCore.Apex.Arch.ZfJoin
import Once.LinCore.Apex.Arch.LitFuse
import Once.LinCore.VCode.Compile.ZfJoin
import Once.IR
import Once.IRTy

module Once.LinCore.VCode.Apex.FileRoute (o : CanonicalName) {B : Backend} (A : ArchSim o B) where

private
  FS = ArchSim.FS A

-- ★ the register lowering's record is one the route reads (the flat theorem and the image's facts,
-- at its image; not its equation), at its image's rewrite, the file's passes (`Compile.ImageAndFile.joinV`:
-- `Apex.Arch.LitFuse.fuseCore`, plan 0.159 P1, then `Apex.Arch.ZfJoin.joinCore`, decision B). Opaque, as `Apex.ImageInterface.apexCore`
-- (D700: two spellings of one record compare by unfolding to it, never field by field into the
-- lowering's proofs); its image the rewrite of the record's (`coreV-image`)
opaque
  rawV : ∀ (tbl : List IRFun) (ir : Once.IR.IR Once.IRTy.Unit Once.IRTy.Unit)
           (bf : Once.LinCore.Bridge.Program.Build.Bridged (fs-numerics FS) (Interp.sig (FrameSemantics.fs-interp FS)) tbl ir) {inl cim}
       → ApexImageV A tbl ir bf inl cim → ImageCore A tbl ir bf inl
  rawV tbl ir bf L = record
    { budget = LV.budget ; tail = LV.tail ; flat-sound = LV.flat-sound ; flat-ir = LV.flat-ir ; emitted = LF.emitted
    ; named-op = LF.named-op ; no-lrec = LF.no-lrec ; no-srec = LF.no-srec ; no-list = LF.no-list ; sym-inv = LF.sym-inv
    ; core-fit = LF.core-fit ; alloc-to = LF.alloc-to }
    where module LV = ApexImageV L
          module LF = ImgFactsV (ApexImageV.facts L) using (alloc-to; core-fit; emitted; named-op; no-list; no-lrec; no-srec; sym-inv)

opaque
  unfolding rawV
  rawV-image : ∀ (tbl : List IRFun) (ir : Once.IR.IR Once.IRTy.Unit Once.IRTy.Unit)
                 (bf : Once.LinCore.Bridge.Program.Build.Bridged (fs-numerics FS) (Interp.sig (FrameSemantics.fs-interp FS)) tbl ir) {inl cim}
                 (L : ApexImageV A tbl ir bf inl cim)
             → ImageCore.image (rawV tbl ir bf L) ≡ ApexImageV.image L
  rawV-image tbl ir bf L = refl

coreV : ∀ (tbl : List IRFun) (ir : Once.IR.IR Once.IRTy.Unit Once.IRTy.Unit)
          (bf : Once.LinCore.Bridge.Program.Build.Bridged (fs-numerics FS) (Interp.sig (FrameSemantics.fs-interp FS)) tbl ir) {inl cim}
      → ApexImageV A tbl ir bf inl cim → ImageCore A tbl ir bf inl
coreV tbl ir bf L = Once.LinCore.Apex.Arch.ZfJoin.joinCore A tbl ir bf (Once.LinCore.Apex.Arch.LitFuse.fuseCore A tbl ir bf (rawV tbl ir bf L))

coreV-image : ∀ (tbl : List IRFun) (ir : Once.IR.IR Once.IRTy.Unit Once.IRTy.Unit)
                (bf : Once.LinCore.Bridge.Program.Build.Bridged (fs-numerics FS) (Interp.sig (FrameSemantics.fs-interp FS)) tbl ir) {inl cim}
                (L : ApexImageV A tbl ir bf inl cim)
            → ImageCore.image (coreV tbl ir bf L) ≡ Once.LinCore.VCode.Compile.ZfJoin.zfJoin (FrameSemantics.fs-memop FS) (Once.LinCore.Apex.Arch.LitFuse.fuse A (ApexImageV.image L))
coreV-image tbl ir bf L =
  cong (Once.LinCore.VCode.Compile.ZfJoin.zfJoin (FrameSemantics.fs-memop FS))
       (trans (Once.LinCore.Apex.Arch.LitFuse.fuseCore-image A tbl ir bf (rawV tbl ir bf L))
              (cong (Once.LinCore.Apex.Arch.LitFuse.fuse A) (rawV-image tbl ir bf L)))

-- ★★ THE `--vcode` FILE, at the compiler's image at `k` registers (`Target.Arch.arch-gp`)
module NewImageV (tbl : List IRFun) (ir : Once.IR.IR Once.IRTy.Unit Once.IRTy.Unit)
  (bf : Once.LinCore.Bridge.Program.Build.Bridged (fs-numerics FS) (Interp.sig (FrameSemantics.fs-interp FS)) tbl ir)
  (k : ℕ) (inl : Bool) (al : Once.CCC.Codegen.AllocExpandClasses.Alloc) (L : ApexImageV A tbl ir bf inl (imageV A tbl ir bf k inl al)) where
  -- the route at the record (its image's run, its file, what it owes: `N.Owed`)
  module N  = Once.LinCore.Apex.Arch.Image.Core o A tbl ir bf (coreV tbl ir bf L)
  private
    module NF = Once.LinCore.Apex.Arch.File.CoreF o A tbl ir bf using (file-img; file-wf-img)

  module _ (a : Once.CCC.Codegen.AllocExpandClasses.Alloc) where
    -- ★★ THE FILE THE COMPILER WRITES FOR `--vcode` (`Emit.fileOfᵛ`: `Compile.ImageAndFile.fileAtᵛ` of its image),
    -- in the mode it is emitted for (`--inline-alloc`: `true`), runs with the program's trace
    file-atᵛ : (ex : List String) → N.Owed
             → ArchSim.run-file A (Once.LinCore.Compile.ImageAndFile.fileAtᵛ (fs-numerics FS) (FrameSemantics.fs-rooms FS) B a inl N.BF.tl N.BF.mpm (imageV A tbl ir bf k inl al) ex)
               ⊑ᵗ⟨ _≡_ ⟩ ⟦ just (irProgram tbl ir) ⟧IRᵗ (fs-numerics FS) (FrameSemantics.fs-interp FS)
    file-atᵛ ex O =
      file-route A tbl ir bf k inl al L a ex (λ F → ArchSim.run-file A F ⊑ᵗ⟨ _≡_ ⟩ ⟦ just (irProgram tbl ir) ⟧IRᵗ (fs-numerics FS) (FrameSemantics.fs-interp FS))
        (subst (λ im → ArchSim.run-file A (Once.LinCore.Compile.ImageAndFile.fileOfImage (fs-numerics FS) (FrameSemantics.fs-rooms FS) B a inl im N.bs ex) ⊑ᵗ⟨ _≡_ ⟩ ⟦ just (irProgram tbl ir) ⟧IRᵗ (fs-numerics FS) (FrameSemantics.fs-interp FS))
               (coreV-image tbl ir bf L) (NF.file-img (coreV tbl ir bf L) a ex O))

    -- ★★ …and is what the assembler demands (its externs the image's)
    file-wf-atᵛ : Backend.AsmWF B (Once.LinCore.Compile.ImageAndFile.fileAtᵛ (fs-numerics FS) (FrameSemantics.fs-rooms FS) B a inl N.BF.tl N.BF.mpm (imageV A tbl ir bf k inl al)
                                     (image-externs (imageV A tbl ir bf k inl al)))
    file-wf-atᵛ =
      file-route-ex A tbl ir bf k inl al L a image-externs (Backend.AsmWF B)
        (subst (λ ex → Backend.AsmWF B (Once.LinCore.Compile.ImageAndFile.fileOfImage (fs-numerics FS) (FrameSemantics.fs-rooms FS) B a inl
                                          (Once.LinCore.VCode.Compile.ZfJoin.zfJoin (FrameSemantics.fs-memop FS) (Once.LinCore.Apex.Arch.LitFuse.fuse A (ApexImageV.image L))) N.bs ex))
               (trans (Once.LinCore.Apex.Arch.ZfJoin.externs-join A (Once.LinCore.Apex.Arch.LitFuse.fuse A (ApexImageV.image L)))
                      (Once.LinCore.Apex.Arch.LitFuse.externs-fuse A (ApexImageV.image L)))
          (subst (λ im → Backend.AsmWF B (Once.LinCore.Compile.ImageAndFile.fileOfImage (fs-numerics FS) (FrameSemantics.fs-rooms FS) B a inl im N.bs (image-externs im)))
                 (coreV-image tbl ir bf L) (NF.file-wf-img (coreV tbl ir bf L) a)))
