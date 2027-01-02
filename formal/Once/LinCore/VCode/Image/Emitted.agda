-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Image.Emitted (was `VImgEmitted`, T4b) — plan 0.159 (D743 item 7, the VCode image's
-- shape facts): ★ `RunContext.Emitted (progC mainF VP)` for ANY main and
-- program (no program evaluated, D700), from the VCode's facts:
--   * each function's targets and calls checked (`targetsF`, `callsF`: the
--     lowering's `Shape`, the root's evidence gives them);
--   * each cell's size one word at least (`AllF SzI`) and each code word's
--     label a trampoline of the program (`AllF (CodeP VP)`): the VCode's
--     own, decided (`VCode.Check.Program`).
-- The fields: `VCode.Image.EmittedFields.E` (start, image, alloc, calls, code), `VCode.Image.Guarded.G`
-- (guard).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Name using (CanonicalName)
open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics)
open import Data.Nat.Base using (ℕ)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; subst)

module Once.LinCore.VCode.Image.Emitted (o : CanonicalName) (FS : FrameSemantics) (slot-size : ℕ)
                                (word-eq : FrameSemantics.frame-word FS ≡ slot-size) where

open import Data.Bool.Base using (Bool; true; false)
open import Once.CCC.Label using (EntryId)
open import Once.CCC.Machine.FrameFree using (CoveredI)
open import Data.List using (List)
open import Data.List.Relation.Unary.All using (All)
open import Once.CCC.Machine.SMCore using (AbstractInstr; RegOps)
open import Once.LinCore.Core.FlatTypes using (Lit)
open import Once.CCC.FrameSemantics using (fs-numerics)
open import Once.LinCore.VCode.Syntax (fs-numerics FS) using (VFun; module VFun)
open import Once.LinCore.VCode.Check.Soundness (fs-numerics FS) using (targetsF; callsF)
open import Once.LinCore.VCode.Image.EveryInstruction (fs-numerics FS) {FS} using (AllF; LdC)
open import Once.LinCore.VCode.Image.EmittedFields (fs-numerics FS) {FS} using (Made; Known; knownF; module E)
open import Once.LinCore.VCode.Image.Guarded (fs-numerics FS) {FS} using (module G)
open import Once.CCC.Machine.LeafPoints {FS} using (Leaves)
import Once.LinCore.VCode.Compile.Emit
import Once.Adequacy.ArchCorrectness.FlatCore.RunContext

module Em (ldConst : ∀ {b} → Lit b → AbstractInstr) (ld : LdC ldConst) (k : ℕ) (ro : RegOps) (H : Once.Spec.Name.CanonicalName → ℕ) (free : EntryId → Bool) where
  open Once.LinCore.VCode.Compile.Emit.EmitAt.Prog (fs-numerics FS) ldConst k ro H free using (progC; frOf)
  private
    module EE = E ldConst ld k ro H free using (em-image; em-start; em-zero; em-zf; module Facts)
  private
    module GG = G ldConst ld k ro H free using (em-guard)

  -- ★ the VCode's facts `Emitted` reads, per function
  record VFacts (VP : List (VFun ℕ)) (f : VFun ℕ) : Set where
    field
      targets : targetsF f ≡ true
      calls   : callsF VP f ≡ true
      mades   : AllF (Made VP) f      -- its cells of a word at least, its tags injections', its code words trampolines

  private
    tg : ∀ {VP} → All (VFacts VP) VP → All (λ f → targetsF f ≡ true) VP
    tg = Data.List.Relation.Unary.All.map VFacts.targets
    kn : ∀ {VP f} → VFacts VP f → AllF (Known VP) f
    kn {VP} {f} v = knownF VP f (VFacts.mades v) (VFacts.calls v)

  -- ★★ the emitted program's `Emitted`
  emitted : ∀ mainF VP → Leaves (FrameSemantics.frame-align FS) (progC mainF VP) → All CoveredI (progC mainF VP)
          → VFacts VP mainF → All (VFacts VP) VP
          → Once.Adequacy.ArchCorrectness.FlatCore.RunContext.Emitted o FS slot-size word-eq (progC mainF VP)
  emitted mainF VP lv cv fm fs = record
    { em-budget = frOf mainF
    ; em-zero   = EE.em-zero mainF VP
    ; em-start  = EE.em-start mainF VP
    ; em-image  = EE.em-image mainF VP
    ; em-covered = cv
    ; em-alloc  = F.em-alloc
    ; em-tags   = F.em-tags
    ; em-calls  = F.em-calls
    ; em-code   = F.em-code
    ; em-guard  = GG.em-guard mainF VP (VFacts.targets fm) (tg fs)
    ; em-leaves = lv
    ; em-zf     = EE.em-zf mainF VP }
    where module F = EE.Facts mainF VP (kn fm) (Data.List.Relation.Unary.All.map kn fs)
