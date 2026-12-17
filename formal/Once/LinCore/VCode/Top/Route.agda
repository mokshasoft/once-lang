-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Top.Route (was `VTopRoute`, T4b) — plan 0.159 (D743 item 7, D750's left-over): ★
-- THE `--vcode` APEX RECORD FROM THE FLAT THEOREM AND THE IMAGE'S FACTS,
-- AND THE COMPILER'S FILE FROM IT, AT ANY `ArchSim`.
--
-- `apexV`: `VCode.Apex.Image` at the compiler's image (`imageV A tbl ir bf k inl al`),
-- its flat fields the flat theorem at the compiler's image and the
-- simulation's start (`VCode.Top.Flat`'s spelling: `imageAtV (fs-numerics FS)
-- (Once.LinCore.Compile.ImageAndFile.opsAt (fs-numerics (ArchSim.FS A)) inl al (Backend.reg-ops B)) k tl mpm`, `start-at FS entry-frame entry-regs`)
-- moved to the record's image along the facts' own image equation
-- (`ImgFactsV.image-eq`; `VCode.Image.Facts.factsV` gives them). Not through
-- `ApexOfV` (whose `Lowered` field would bring `FlatTop`'s cone).
--
-- `file-tr`/`file-wf`: `VCode.Apex.FileRoute.NewImageV`'s at `apexV`, the owed
-- externals stated of the compiler's image itself (`ExtMissV`: an external
-- op of `room-checks (imageV k)` misses the file's arith table), moved to
-- the route's opaque record along `coreV-image` and `image-eq`.
-- Everything over variables (`A`, `bf`, the theorem, the facts): D700.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Name using (CanonicalName)
open import Data.Nat.Base using (ℕ)
open import Data.Bool.Base using (Bool)
open import Data.String.Base using (String)
open import Data.List.Base using (List)
open import Data.Maybe.Base using (just)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst; subst₂)
open import Once.Spec.Trace using (_⊑ᵗ⟨_⟩_)
open import Once.Denotation.ProgramTrace using (⟦_⟧IRᵗ)
open import Once.Denotation.Program using (IRFun; irProgram)
open import Once.IR.Semantics.Trace using (module Interp)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; module FrameSemantics)
open import Once.CCC.Machine.SMCore using (AbstractTrace)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open import Once.CCC.Codegen.RoomChecks using (module Rooms)
open import Once.CCC.Codegen.ImageExterns using (image-externs)
open import Once.Adequacy.ArchCorrectness.Interface using (ArchSim; module ArchSim; FlatShows; start-at; ExtMiss)
open import Once.Target.Backend using (Backend; module Backend; file-table)
open import Once.LinCore.Apex.ImageInterface using (shaped; ImageCore; module ImageCore)
open import Once.LinCore.VCode.Apex.Image using (ApexImageV; module ApexImageV; ImgFactsV; module ImgFactsV; imageV; bsV)
import Once.IR
import Once.IRTy
import Once.CCC.Codegen.AllocExpandClasses
import Once.LinCore.Bridge.Program.Build
import Once.LinCore.Compile.ImageAndFile
import Once.LinCore.VCode.Apex.FileRoute
import Once.LinCore.Apex.Arch.ZfJoin
import Once.LinCore.Apex.Arch.LitFuse
import Once.LinCore.VCode.Compile.ZfJoin

module Once.LinCore.VCode.Top.Route {o : CanonicalName} {B : Backend} (A : ArchSim o B) (tbl : List IRFun)
       (ir : Once.IR.IR Once.IRTy.Unit Once.IRTy.Unit)
       (bf : Once.LinCore.Bridge.Program.Build.Bridged (fs-numerics (ArchSim.FS A)) (Interp.sig (FrameSemantics.fs-interp (ArchSim.FS A))) tbl ir)
       (k : ℕ) (inl : Bool) (al : Once.CCC.Codegen.AllocExpandClasses.Alloc) where

-- ★ WHAT THE COMPILER'S IMAGE OWES THE ARCH LAYER: its external ops miss its file's arith table (the
-- slot path's `CoreOwed.ext-miss`, here of the `--vcode` image)
ExtMissV : Set
ExtMissV = ExtMiss (ArchSim.FS A) (ArchSim.block-env A (file-table (Backend.payload B) (bsV A tbl ir bf))) (Rooms.room-checks (FrameSemantics.fs-rooms (ArchSim.FS A)) (imageV A tbl ir bf k inl al))

module _ (budget : ℕ) (tail : AbstractTrace)
         -- the flat theorem at the compiler's image, from the simulation's start (`VCode.Top.Flat`)
         (fs : FlatStepsAPI.Sound {ArchSim.FS A} (Once.LinCore.Compile.ImageAndFile.imageAtV (fs-numerics (ArchSim.FS A)) (Once.LinCore.Compile.ImageAndFile.opsAt (fs-numerics (ArchSim.FS A)) inl al (Backend.reg-ops B)) k (Once.LinCore.Bridge.Program.Build.Bridged.tl bf) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf)) (start-at (ArchSim.FS A) (ArchSim.entry-frame A) (ArchSim.entry-regs A)))
         (fi : FlatShows (ArchSim.FS A) (Once.LinCore.Compile.ImageAndFile.imageAtV (fs-numerics (ArchSim.FS A)) (Once.LinCore.Compile.ImageAndFile.opsAt (fs-numerics (ArchSim.FS A)) inl al (Backend.reg-ops B)) k (Once.LinCore.Bridge.Program.Build.Bridged.tl bf) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf)) (start-at (ArchSim.FS A) (ArchSim.entry-frame A) (ArchSim.entry-regs A)) (irProgram tbl ir))
         -- the image's facts at `shaped budget tail` (`VCode.Image.Facts`)
         (F : ImgFactsV A tbl ir bf inl (imageV A tbl ir bf k inl al) budget tail) where

  private
    -- the compiler's image is the record's (the facts' equation, the other way)
    img : Once.LinCore.Compile.ImageAndFile.imageAtV (fs-numerics (ArchSim.FS A)) (Once.LinCore.Compile.ImageAndFile.opsAt (fs-numerics (ArchSim.FS A)) inl al (Backend.reg-ops B)) k (Once.LinCore.Bridge.Program.Build.Bridged.tl bf) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf) ≡ shaped budget tail
    img = sym {x = shaped budget tail} {y = Once.LinCore.Compile.ImageAndFile.imageAtV (fs-numerics (ArchSim.FS A)) (Once.LinCore.Compile.ImageAndFile.opsAt (fs-numerics (ArchSim.FS A)) inl al (Backend.reg-ops B)) k (Once.LinCore.Bridge.Program.Build.Bridged.tl bf) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf)} (ImgFactsV.image-eq F)

  -- ★★ the apex's `--vcode` record
  apexV : ApexImageV A tbl ir bf inl (imageV A tbl ir bf k inl al)
  apexV = record
    { budget = budget ; tail = tail ; facts = F
    ; flat-sound = subst₂ (FlatStepsAPI.Sound {ArchSim.FS A})
                     {Once.LinCore.Compile.ImageAndFile.imageAtV (fs-numerics (ArchSim.FS A)) (Once.LinCore.Compile.ImageAndFile.opsAt (fs-numerics (ArchSim.FS A)) inl al (Backend.reg-ops B)) k (Once.LinCore.Bridge.Program.Build.Bridged.tl bf) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf)} {shaped budget tail}
                     {start-at (ArchSim.FS A) (ArchSim.entry-frame A) (ArchSim.entry-regs A)} {ArchSim.start A} img refl fs
    ; flat-ir    = subst₂ (λ im s → FlatShows (ArchSim.FS A) im s (irProgram tbl ir))
                     {Once.LinCore.Compile.ImageAndFile.imageAtV (fs-numerics (ArchSim.FS A)) (Once.LinCore.Compile.ImageAndFile.opsAt (fs-numerics (ArchSim.FS A)) inl al (Backend.reg-ops B)) k (Once.LinCore.Bridge.Program.Build.Bridged.tl bf) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf)} {shaped budget tail}
                     {start-at (ArchSim.FS A) (ArchSim.entry-frame A) (ArchSim.entry-regs A)} {ArchSim.start A} img refl fi }

  private
    -- the route's record's image is the rewrite of the compiler's (`Compile.ImageAndFile.joinV`: plan 0.159 P1's
    -- `LitFuse`, then decision B's `ZfJoin`)
    core≡ : ImageCore.image (Once.LinCore.VCode.Apex.FileRoute.coreV o A tbl ir bf apexV)
          ≡ Once.LinCore.VCode.Compile.ZfJoin.zfJoin (FrameSemantics.fs-memop (ArchSim.FS A)) (Once.LinCore.Apex.Arch.LitFuse.fuse A (imageV A tbl ir bf k inl al))
    core≡ = trans {i = ImageCore.image (Once.LinCore.VCode.Apex.FileRoute.coreV o A tbl ir bf apexV)}
                  {j = Once.LinCore.VCode.Compile.ZfJoin.zfJoin (FrameSemantics.fs-memop (ArchSim.FS A)) (Once.LinCore.Apex.Arch.LitFuse.fuse A (shaped budget tail))}
                  {k = Once.LinCore.VCode.Compile.ZfJoin.zfJoin (FrameSemantics.fs-memop (ArchSim.FS A)) (Once.LinCore.Apex.Arch.LitFuse.fuse A (imageV A tbl ir bf k inl al))}
              (Once.LinCore.VCode.Apex.FileRoute.coreV-image o A tbl ir bf apexV)
              (cong (λ im → Once.LinCore.VCode.Compile.ZfJoin.zfJoin (FrameSemantics.fs-memop (ArchSim.FS A)) (Once.LinCore.Apex.Arch.LitFuse.fuse A im)) {x = shaped budget tail} {y = imageV A tbl ir bf k inl al} (ImgFactsV.image-eq F))

  -- ★ the route's owed record, from the compiler's image's
  owed : ExtMissV → Once.LinCore.VCode.Apex.FileRoute.NewImageV.N.Owed o A tbl ir bf k inl al apexV
  owed h = record { o-ext-miss = subst (λ im → ExtMiss (ArchSim.FS A) (ArchSim.block-env A (file-table (Backend.payload B) (bsV A tbl ir bf))) (Rooms.room-checks (FrameSemantics.fs-rooms (ArchSim.FS A)) im))
                                    {x = Once.LinCore.VCode.Compile.ZfJoin.zfJoin (FrameSemantics.fs-memop (ArchSim.FS A)) (Once.LinCore.Apex.Arch.LitFuse.fuse A (imageV A tbl ir bf k inl al))} (sym core≡)
                                    (Once.LinCore.Apex.Arch.ZfJoin.extMiss-pw A (ArchSim.block-env A (file-table (Backend.payload B) (bsV A tbl ir bf))) (Once.LinCore.Apex.Arch.LitFuse.fuse A (imageV A tbl ir bf k inl al))
                                      (Once.LinCore.Apex.Arch.LitFuse.extMiss-fuse A (ArchSim.block-env A (file-table (Backend.payload B) (bsV A tbl ir bf))) (imageV A tbl ir bf k inl al) h)) }

  module _ (a : Once.CCC.Codegen.AllocExpandClasses.Alloc) where
    -- ★★ THE FILE THE COMPILER WRITES FOR `--vcode` (`Emit.fileOfᵛ` is `fileAtᵛ … (imageV k) (image-externs (imageV k))`),
    -- at the allocator mode `inl`, runs on the simulation's machine with master's meaning of the program…
    file-tr : (ex : List String) → ExtMissV
            → ArchSim.run-file A (Once.LinCore.Compile.ImageAndFile.fileAtᵛ (fs-numerics (ArchSim.FS A)) (FrameSemantics.fs-rooms (ArchSim.FS A)) B a inl (Once.LinCore.Bridge.Program.Build.Bridged.tl bf) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf) (imageV A tbl ir bf k inl al) ex)
              ⊑ᵗ⟨ _≡_ ⟩ ⟦ just (irProgram tbl ir) ⟧IRᵗ (fs-numerics (ArchSim.FS A)) (FrameSemantics.fs-interp (ArchSim.FS A))
    file-tr ex h = Once.LinCore.VCode.Apex.FileRoute.NewImageV.file-atᵛ o A tbl ir bf k inl al apexV a ex (owed h)

    -- ★★ …and is what the assembler demands
    file-wf : Backend.AsmWF B (Once.LinCore.Compile.ImageAndFile.fileAtᵛ (fs-numerics (ArchSim.FS A)) (FrameSemantics.fs-rooms (ArchSim.FS A)) B a inl (Once.LinCore.Bridge.Program.Build.Bridged.tl bf) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf) (imageV A tbl ir bf k inl al)
                                 (image-externs (imageV A tbl ir bf k inl al)))
    file-wf = Once.LinCore.VCode.Apex.FileRoute.NewImageV.file-wf-atᵛ o A tbl ir bf k inl al apexV a
