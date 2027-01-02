-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Image.ProgramVia — plan 0.159 step 4a (3g): ★ THE TWO IMAGES OF A PROGRAM: the plain one (`progC`), through
-- the frame's register the one emitted (`progR`), its functions with a frame register checked (`FramedProgram.Checked`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Data.Nat.Base using (ℕ)

module Once.LinCore.VCode.Image.ProgramVia (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) {FS : FrameSemantics} where

open import Data.Bool.Base using (Bool; true)
open import Data.List.Base using (List; _∷_; _++_)
open import Data.List.Relation.Unary.All using (All)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; subst₂)
open import Once.CCC.Label using (EntryId)
open import Once.CCC.Machine.SMCore
open import Once.LinCore.Core.FlatTypes using (Lit)
open import Once.LinCore.VCode.Compile.Emit fmt using (module EmitAt)
open import Once.LinCore.VCode.Syntax fmt using (VFun)
open import Once.LinCore.VCode.Check.Soundness fmt using (targetsF)
open import Once.LinCore.VCode.Emit.ImageFacts fmt {FS} using (NamesU)
open import Once.LinCore.VCode.Image.EveryInstruction fmt {FS} using (LdC)
open import Once.Spec.Name using (CanonicalName)
import Once.LinCore.VCode.Image.FramedProgram
import Once.LinCore.VCode.Image.FramedVia
import Once.LinCore.VCode.Image.SymbolsAny
import Once.LinCore.VCode.Image.ThroughRegister

module Image (ldConst : ∀ {b} → Lit b → AbstractInstr) (ld : LdC ldConst) (k : ℕ) (ro : RegOps) (H : CanonicalName → ℕ) (free : EntryId → Bool) where
  open EmitAt ldConst k ro H using (rF)
  open EmitAt.Prog ldConst k ro H free using (progC; progR; funsR; frOf)
  open Once.LinCore.VCode.Image.FramedProgram.FramedProgram fmt ans bw {FS} ldConst ld k ro H free using (Checked; pieces; code≡; emit≡; oks)
  open Once.LinCore.VCode.Image.SymbolsAny.F fmt ans bw {FS} ldConst ld k ro H free using (bodyF)
  open Once.LinCore.VCode.Image.ThroughRegister {FS} rF using (Via)

  -- ★ the image past its start
  tailR : VFun ℕ → List (VFun ℕ) → AbstractTrace
  tailR mainF VP = bodyF mainF ++ funsR VP

  progR-tail : ∀ mainF VP → progR mainF VP ≡ instr-ctrl (c-start (frOf mainF) start-stack-words) ∷ tailR mainF VP
  progR-tail mainF VP = refl

  -- ★★ the two images
  via : ∀ mainF VP → NamesU (mainF ∷ VP) → targetsF mainF ≡ true → All (λ f → targetsF f ≡ true) VP → All Checked VP
      → Via (progC mainF VP) (progR mainF VP)
  via mainF VP nu tm ts cs = subst₂ Via (code≡ mainF VP) (emit≡ mainF VP)
    (Once.LinCore.VCode.Image.FramedVia.via fmt {FS} ldConst k ro H (pieces mainF VP) (oks mainF VP nu tm ts cs))
