-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Image.Emitted (was `VImgEmitted`, T4b) — plan 0.159 (D743 item 7, the VCode image's
-- shape facts): ★ `RunContext.Emitted (progC mainF VP)` for ANY main and
-- program (no program evaluated, D700), from the VCode's facts:
--   * each function's targets and calls checked (`targetsF`, `callsF`: the
--     lowering's `Shape`, `VCode.Check.FromShape.P.Shape`, so `VCode.Shape.Program.G` gives them);
--   * each cell's size one word at least (`AllF SzI`) and each code word's
--     label a trampoline of the program (`AllF (CodeP VP)`): the VCode's
--     own, owed by the lowering (`VCode.Image.Owed`).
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
open import Data.List using (List)
open import Data.List.Relation.Unary.All using (All)
open import Once.CCC.Machine.SMCore using (AbstractInstr; RegOps)
open import Once.LinCore.Core.FlatTypes using (Lit)
open import Once.CCC.FrameSemantics using (fs-numerics)
open import Once.LinCore.VCode.Syntax (fs-numerics FS) using (VFun; module VFun)
open import Once.LinCore.VCode.Check.Soundness (fs-numerics FS) using (targetsF; callsF)
open import Once.LinCore.VCode.Image.EveryInstruction (fs-numerics FS) {FS} using (AllF)
open import Once.LinCore.VCode.Image.EmittedFields (fs-numerics FS) {FS} using (LdC; SzI; TgI; CodeP; module E)
open import Once.LinCore.VCode.Image.Guarded (fs-numerics FS) {FS} using (module G)
open import Once.CCC.Machine.LeafPoints {FS} using (Rounded; rounded-leaves)
import Once.LinCore.VCode.Image.FramesRounded
import Once.LinCore.VCode.Compile.Emit
import Once.Adequacy.ArchCorrectness.FlatCore.RunContext

module Em (ldConst : ∀ {b} → Lit b → AbstractInstr) (ld : LdC ldConst) (k : ℕ) (ro : RegOps) (free : EntryId → Bool) where
  open Once.LinCore.VCode.Compile.Emit.Emit.Prog (fs-numerics FS) ldConst k ro free using (progC; frOf)
  module EE = E ldConst ld k ro free
  module GG = G ldConst ld k ro free
  module RR = Once.LinCore.VCode.Image.FramesRounded.R (fs-numerics FS) {FS} ldConst ld k ro free

  -- ★ the VCode's facts `Emitted` reads, per function
  record VFacts (VP : List (VFun ℕ)) (f : VFun ℕ) : Set where
    field
      targets : targetsF f ≡ true
      calls   : callsF VP f ≡ true
      sizes   : AllF SzI f
      tags    : AllF TgI f      -- D765 continued: every tag a coproduct injection's
      codes   : AllF (CodeP VP) f

  private
    tg : ∀ {VP} → All (VFacts VP) VP → All (λ f → targetsF f ≡ true) VP
    tg = Data.List.Relation.Unary.All.map VFacts.targets
    cl : ∀ {VP} → All (VFacts VP) VP → All (λ f → callsF VP f ≡ true) VP
    cl = Data.List.Relation.Unary.All.map VFacts.calls
    sz : ∀ {VP} → All (VFacts VP) VP → All (AllF SzI) VP
    sz = Data.List.Relation.Unary.All.map VFacts.sizes
    tgs : ∀ {VP} → All (VFacts VP) VP → All (AllF TgI) VP
    tgs = Data.List.Relation.Unary.All.map VFacts.tags
    cd : ∀ {VP} → All (VFacts VP) VP → All (AllF (CodeP VP)) VP
    cd = Data.List.Relation.Unary.All.map VFacts.codes

  -- ★ its frames rounded (D772): the emission's alignment is the machine's
  rounded : (∀ e → free e ≡ false) → RegOps.align-1 ro ≡ FrameSemantics.frame-align FS → ∀ mainF VP → VFun.retw mainF ≡ 0 → All (λ f → VFun.retw f ≡ 1) VP
          → Rounded (FrameSemantics.frame-align FS) (progC mainF VP)
  rounded nf al mainF VP rm rs = subst (λ a → Rounded a (progC mainF VP)) al (RR.rounded nf mainF VP rm rs)

  -- ★★ the emitted program's `Emitted`
  emitted : (∀ e → free e ≡ false) → RegOps.align-1 ro ≡ FrameSemantics.frame-align FS → ∀ mainF VP → VFun.retw mainF ≡ 0 → All (λ f → VFun.retw f ≡ 1) VP
          → VFacts VP mainF → All (VFacts VP) VP
          → Once.Adequacy.ArchCorrectness.FlatCore.RunContext.Emitted o FS slot-size word-eq (progC mainF VP)
  emitted nf al mainF VP rm rs fm fs = record
    { em-budget = frOf mainF
    ; em-zero   = EE.em-zero mainF VP
    ; em-start  = EE.em-start mainF VP
    ; em-image  = EE.em-image mainF VP
    ; em-alloc  = EE.em-alloc mainF VP (VFacts.sizes fm) (sz fs)
    ; em-tags   = EE.em-tags mainF VP (VFacts.tags fm) (tgs fs)
    ; em-calls  = EE.em-calls mainF VP (VFacts.calls fm) (cl fs)
    ; em-code   = EE.em-code mainF VP (VFacts.codes fm) (cd fs)
    ; em-guard  = GG.em-guard mainF VP (VFacts.targets fm) (tg fs)
    ; em-leaves = rounded-leaves (rounded nf al mainF VP rm rs) }
