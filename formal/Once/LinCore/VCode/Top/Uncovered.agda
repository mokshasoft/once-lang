-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Top.Uncovered — plan 0.159 (P1–P11): ★ THE PROGRAMS THE PROOFS DO NOT COVER YET, owed whole and in
-- one place: those `VCode.Check.Program.P.progOK?` refuses even in the push mode (plan 0.159 arm 2,
-- `VCode.Passes.Compiled.PushCovered`, owed apart: `VCode.Top.PushOwed`). They are the ones whose loops push words
-- outside the push mode or hold a free list; and, were there any, a program a pass left ill-formed. Each loop's proof
-- makes the check accept it; the module goes when it refuses nothing the compiler emits.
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
open import Once.LinCore.Apex.ExternalMiss using (BlockEnvSound)
import Once.IR
import Once.IRTy
import Once.CCC.Codegen.AllocExpandClasses
import Once.LinCore.Core.Syntax
import Once.LinCore.VCode.Emit.RegisterResidue
import Once.LinCore.Bridge.Program.Build
import Once.LinCore.Compile.ImageAndFile
import Once.LinCore.VCode.Apex.Image
import Once.LinCore.VCode.Top.FlatFacts
import Once.LinCore.VCode.Top.FileFacts
open import Relation.Nullary.Negation.Core using (¬_)

module Once.LinCore.VCode.Top.Uncovered {o : CanonicalName} {B : Backend} (A : ArchSim o B) (tbl : List IRFun)
       (ir : Once.IR.IR Once.IRTy.Unit Once.IRTy.Unit)
       (bf : Once.LinCore.Bridge.Program.Build.Bridged (fs-numerics (ArchSim.FS A)) (Interp.sig (FrameSemantics.fs-interp (ArchSim.FS A))) tbl ir)
       (k : ℕ) where

module _ (I : Once.LinCore.VCode.Emit.RegisterResidue.Inst (fs-numerics (ArchSim.FS A)) {ArchSim.FS A} (Backend.reg-ops B))
         (a : Once.CCC.Codegen.AllocExpandClasses.Alloc) (inl : Bool) (no : ¬ Once.LinCore.VCode.Top.FlatFacts.PushCovered A tbl ir bf k inl a) where
  postulate
    file-tr : BlockEnvSound A → Once.LinCore.VCode.Top.FileFacts.FileTr A tbl ir bf k a inl
    file-wf : Once.LinCore.VCode.Top.FileFacts.FileWf A tbl ir bf k a inl
