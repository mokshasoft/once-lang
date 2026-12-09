-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VTop — plan 0.159 (D743 item 7, D750, D752): ★★ THE FIRST
-- CATA'S `--vcode` FILE AT ANY `ArchSim`: `VTopFlat` (the flat theorem at
-- the compiler's image and the simulation's start), `VTopFacts` (the image's
-- facts, O1–O3 discharged) at `VImgSymT.symT` (the symbol invariants, D535)
-- and `VTopRoute` (the apex record and the file), composed; the owed
-- externals (`VTopRoute.ExtMissV`) by `VExtMiss.ext-missV`. Open: the arch's
-- register facts (`Target/<arch>/VTopLink`), that its table reads only its
-- keys (`ExtMissG.BlockEnvSound`, `Target/<arch>/ExtMissArch`), and the
-- world's name premise (`ExtNames`, D752). The budget and tail are the
-- facts' own, found by unification (never restated, D700).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Name using (CanonicalName)
open import Data.Nat using (ℕ; _≤_)
open import Data.Bool using (Bool; true)
open import Data.String using (String)
open import Data.List using (List)
open import Data.Maybe using (just)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Once.Spec.Trace using (_⊑ᵗ⟨_⟩_)
open import Once.Denotation.ProgramTrace using (⟦_⟧IRᵗ)
open import Once.Denotation.Program using (IRFun; irProgram)
open import Once.IR.Semantics.Trace using (module Interp)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; module FrameSemantics)
open import Once.CCC.Codegen.ImageExterns using (image-externs)
open import Once.Adequacy.ArchCorrectness.Interface using (ArchSim; module ArchSim)
open import Once.Target.Backend using (Backend; module Backend)
open import Once.LinCore.ExtNames using (ExtNames)
open import Once.LinCore.ExtMissG using (BlockEnvSound)
import Once.IR
import Once.IRTy
import Once.CCC.Codegen.AllocExpandClasses
import Once.LinCore.Core
import Once.LinCore.CoreOpt
import Once.LinCore.EmitRegEx
import Once.LinCore.ExprBuild
import Once.LinCore.ExprImage
import Once.LinCore.ApexImageV
import Once.LinCore.VTopFlat
import Once.LinCore.VTopFacts
import Once.LinCore.VTopRoute
import Once.LinCore.VImgSymT
import Once.LinCore.VExtMiss

module Once.LinCore.VTop {o : CanonicalName} {B : Backend} (A : ArchSim o B) (tbl : List IRFun)
       (ir : Once.IR.IR Once.IRTy.Unit Once.IRTy.Unit)
       (bf : Once.LinCore.ExprBuild.Bridged (fs-numerics (ArchSim.FS A)) (Interp.sig (FrameSemantics.fs-interp (ArchSim.FS A))) tbl ir)
       (k : ℕ) where

-- ★★ THE STATEMENTS. The file the compiler writes for `--vcode` (`Emit.fileOfᵛ`, at the image's externs
-- `ex`), either allocator mode, runs on the simulation's machine with master's meaning of the program,
-- in a world whose signatures declare lexer names (`ExtNames`, D752)…
FileTr : Set
FileTr = (a : Once.CCC.Codegen.AllocExpandClasses.Alloc) (inl : Bool) (ex : List String)
       → ExtNames (Interp.sig (FrameSemantics.fs-interp (ArchSim.FS A)))
       → ArchSim.run-file A (Once.LinCore.ExprImage.fileAtᵛ (fs-numerics (ArchSim.FS A)) B a inl (Once.LinCore.ExprBuild.Bridged.tl bf) (Once.LinCore.ExprBuild.Bridged.mpm bf)
                               (Once.LinCore.ApexImageV.imageV A tbl ir bf k) ex)
         ⊑ᵗ⟨ _≡_ ⟩ ⟦ just (irProgram tbl ir) ⟧IRᵗ (fs-numerics (ArchSim.FS A)) (FrameSemantics.fs-interp (ArchSim.FS A))

-- …and is what the assembler demands
FileWf : Set
FileWf = (a : Once.CCC.Codegen.AllocExpandClasses.Alloc) (inl : Bool)
       → Backend.AsmWF B (Once.LinCore.ExprImage.fileAtᵛ (fs-numerics (ArchSim.FS A)) B a inl (Once.LinCore.ExprBuild.Bridged.tl bf) (Once.LinCore.ExprBuild.Bridged.mpm bf)
                            (Once.LinCore.ApexImageV.imageV A tbl ir bf k) (image-externs (Once.LinCore.ApexImageV.imageV A tbl ir bf k)))

-- the arch's register facts at the simulation (`Target/<arch>/VTopLink`)
module _ (rsig : ∀ (s : Once.LinCore.Core.Sig (fs-numerics (ArchSim.FS A))) → Once.LinCore.CoreOpt.isAdd (fs-numerics (ArchSim.FS A)) s ≡ true
               → FrameSemantics.fs-rsig (ArchSim.FS A) (Once.LinCore.Core.Sig.info s) ≡ true)
         (I : Once.LinCore.EmitRegEx.Inst (fs-numerics (ArchSim.FS A)) {ArchSim.FS A} (Backend.reg-ops B))
         (kg : k ≤ FrameSemantics.fs-gp (ArchSim.FS A)) where

  -- ★★ the statements hold, given that the arch's table reads only its keys (`Target/<arch>/ExtMissArch`)
  file-tr : BlockEnvSound A → FileTr
  file-tr bes al inl ex en = Once.LinCore.VTopRoute.file-tr A tbl ir bf k _ _
                 (Once.LinCore.VTopFlat.flat-sound A tbl ir bf k rsig I kg) (Once.LinCore.VTopFlat.flat-ir A tbl ir bf k rsig I kg)
                 (Once.LinCore.VTopFacts.factsT A tbl ir bf k (Once.LinCore.VImgSymT.symT A tbl ir bf k))
                 al inl ex (Once.LinCore.VExtMiss.ext-missV A tbl ir bf k bes en)

  file-wf : FileWf
  file-wf = Once.LinCore.VTopRoute.file-wf A tbl ir bf k _ _
                 (Once.LinCore.VTopFlat.flat-sound A tbl ir bf k rsig I kg) (Once.LinCore.VTopFlat.flat-ir A tbl ir bf k rsig I kg)
                 (Once.LinCore.VTopFacts.factsT A tbl ir bf k (Once.LinCore.VImgSymT.symT A tbl ir bf k))
