-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.VCodeCorrect.Glue — plan 0.159 (D753): WHAT AN ARCH GIVES
-- THE `--vcode` FILE'S PROOF (`Adequacy.VCodeCorrect`).
--
-- Its first cata's theorem at any bridge, at its simulation
-- (`VCodeCorrect.<arch>.File.At.file-tr`/`file-wf`: `ArchTr`/`ArchWf`); the
-- simulation's numerics, world, run and assembler check being the arch's are
-- the proof's other parameters. (Not a record: a record field over the
-- simulation field, `ArchTr arch (A t)`, exhausted the heap when checked; the
-- same type as a function's argument checks in 11 s.) The theorem's types are
-- `LinCore.VCode.Top.File.FileTr`/`FileWf` written out word for word, so that neither
-- this module nor the front-end proof over it loads `LinCore.VCode.Top.File`'s cone
-- (its image, `VCode.Apex.Image.imageV`, is light); an arch's `VCodeCorrect.<arch>.File.At` meets them
-- by unfolding alone. Back end only: no
-- source module, parser or driver here.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

module Once.Adequacy.VCodeCorrect.Glue where

open import Data.Bool.Base using (Bool)
open import Data.List.Base using (List)
open import Data.Maybe.Base using (just)
open import Data.Nat.Base using (ℕ)
open import Data.String.Base using (String)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
open import Once.Spec.Trace using (_⊑ᵗ⟨_⟩_)
open import Once.Denotation.ProgramTrace using (⟦_⟧IRᵗ)
open import Once.Denotation.Program using (IRFun; irProgram)
open import Once.IR.Semantics.Trace using (Interp; module Interp)
open import Once.Target.Arch using (Arch; arch-gp)
open import Once.Target.Backend using (Backend; module Backend)
open import Once.Compile.Emit using (entry-owner)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; module FrameSemantics)
open import Once.CCC.Codegen.AllocExpandClasses using (Alloc)
open import Once.CCC.Codegen.ImageExterns using (image-externs)
open import Once.Adequacy.ArchCorrectness.Interface using (ArchSim; module ArchSim)
import Once.IR
import Once.IRTy
import Once.LinCore.Bridge.Program.Build
import Once.LinCore.Compile.ImageAndFile
import Once.LinCore.VCode.Apex.Image

-- (Every statement here is `LinCore.VCode.Top.File`'s word for word, with no local abbreviation, so that an
-- arch's `VCodeCorrect.<arch>.File.At` meets it by unfolding alone and never compares two spellings of an image: D700.
-- At a variable simulation the two spellings meet in 36 s (`LinCore.VCode.Top.File`'s cone); an arch's own
-- cone leaves no room: X86-64's alone peaks at 2.83 GB.)
module _ {o} {B : Backend} (A : ArchSim o B) where

  -- the bridge's facts at the simulation's numerics and world
  BridgedAt : List IRFun → Once.IR.IR Once.IRTy.Unit Once.IRTy.Unit → Set
  BridgedAt tbl ir = Once.LinCore.Bridge.Program.Build.Bridged (fs-numerics (ArchSim.FS A)) (Interp.sig (FrameSemantics.fs-interp (ArchSim.FS A))) tbl ir

  -- ★ `LinCore.VCode.Top.File.FileTr`, word for word: the `--vcode` file, either
  -- allocator mode, runs with the program's meaning, in a world whose signatures declare lexer names (D752)
  FileTrᵛ : ∀ tbl ir → BridgedAt tbl ir → ℕ → Set
  FileTrᵛ tbl ir bf k =
    (a : Alloc) (inl : Bool) (ex : List String)
    → ArchSim.run-file A (Once.LinCore.Compile.ImageAndFile.fileAtᵛ (fs-numerics (ArchSim.FS A)) (FrameSemantics.fs-rooms (ArchSim.FS A)) B a inl (Once.LinCore.Bridge.Program.Build.Bridged.tl bf) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf)
                           (Once.LinCore.VCode.Apex.Image.imageV A tbl ir bf k inl a) ex)
      ⊑ᵗ⟨ _≡_ ⟩ ⟦ just (irProgram tbl ir) ⟧IRᵗ (fs-numerics (ArchSim.FS A)) (FrameSemantics.fs-interp (ArchSim.FS A))

  -- ★ `LinCore.VCode.Top.File.FileWf`: …and is what the assembler demands
  FileWfᵛ : ∀ tbl ir → BridgedAt tbl ir → ℕ → Set
  FileWfᵛ tbl ir bf k =
    (a : Alloc) (inl : Bool)
    → Backend.AsmWF B (Once.LinCore.Compile.ImageAndFile.fileAtᵛ (fs-numerics (ArchSim.FS A)) (FrameSemantics.fs-rooms (ArchSim.FS A)) B a inl (Once.LinCore.Bridge.Program.Build.Bridged.tl bf) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf)
                        (Once.LinCore.VCode.Apex.Image.imageV A tbl ir bf k inl a)
                        (image-externs (Once.LinCore.VCode.Apex.Image.imageV A tbl ir bf k inl a)))

-- ★ what an arch gives (`VCodeCorrect.<arch>.File.At`): its first cata's theorem at every bridge, at `k`
-- registers, at its simulation as the arch spells its backend (`VCodeCorrect.<arch>.File.At`'s spelling, met by unfolding)…
ArchTrK : ∀ {B : Backend} → ArchSim entry-owner B → ℕ → Set
ArchTrK A k = ∀ (tbl : List IRFun) (ir : Once.IR.IR Once.IRTy.Unit Once.IRTy.Unit) (bf : BridgedAt A tbl ir) → FileTrᵛ A tbl ir bf k

ArchWfK : ∀ {B : Backend} → ArchSim entry-owner B → ℕ → Set
ArchWfK A k = ∀ (tbl : List IRFun) (ir : Once.IR.IR Once.IRTy.Unit Once.IRTy.Unit) (bf : BridgedAt A tbl ir) → FileWfᵛ A tbl ir bf k

-- …at the compiler's register count (`arch-gp`). (Through the `k` form: the same type written with
-- `arch-gp arch` in place of `k` directly exhausted the heap when checked.)
ArchTr : Arch → ∀ {B : Backend} → ArchSim entry-owner B → Set
ArchTr arch A = ArchTrK A (arch-gp arch)

ArchWf : Arch → ∀ {B : Backend} → ArchSim entry-owner B → Set
ArchWf arch A = ArchWfK A (arch-gp arch)
