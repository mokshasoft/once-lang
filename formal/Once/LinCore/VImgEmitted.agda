-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VImgEmitted — plan 0.159 (D743 item 7, the VCode image's
-- shape facts): ★ `RunContext.Emitted (progC mainF VP)` for ANY main and
-- program (no program evaluated, D700), from the VCode's facts:
--   * each function's targets and calls checked (`targetsF`, `callsF`: the
--     lowering's `Shape`, `VPvAll.P.Shape`, so `VShProgE.G` gives them);
--   * each cell's size one word at least (`AllF SzI`) and each code word's
--     label a trampoline of the program (`AllF (CodeP VP)`): the VCode's
--     own, owed by the lowering (`VImgOwed`).
-- The fields: `VImgEm.E` (start, image, alloc, calls, code), `VImgGuard.G`
-- (guard).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Name using (CanonicalName)
open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics)
open import Data.Nat.Base using (ℕ)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)

module Once.LinCore.VImgEmitted (o : CanonicalName) (FS : FrameSemantics) (slot-size : ℕ)
                                (word-eq : FrameSemantics.frame-word FS ≡ slot-size) where

open import Data.Bool.Base using (true)
open import Data.List using (List)
open import Data.List.Relation.Unary.All using (All)
open import Once.CCC.Machine.SMCore using (AbstractInstr; RegOps)
open import Once.LinCore.Flat using (Lit)
open import Once.CCC.FrameSemantics using (fs-numerics)
open import Once.LinCore.VCode (fs-numerics FS) using (VFun)
open import Once.LinCore.VCheckSound (fs-numerics FS) using (targetsF; callsF)
open import Once.LinCore.VImgQ (fs-numerics FS) {FS} using (AllF)
open import Once.LinCore.VImgEm (fs-numerics FS) {FS} using (LdC; SzI; CodeP; module E)
open import Once.LinCore.VImgGuard (fs-numerics FS) {FS} using (module G)
import Once.LinCore.VEmit
import Once.Adequacy.ArchCorrectness.FlatCore.RunContext

module Em (ldConst : ∀ {b} → Lit b → AbstractInstr) (ld : LdC ldConst) (k : ℕ) (ro : RegOps) where
  open Once.LinCore.VEmit.Emit (fs-numerics FS) ldConst k ro using (progC; frOf)
  module EE = E ldConst ld k ro
  module GG = G ldConst ld k ro

  -- ★ the VCode's facts `Emitted` reads, per function
  record VFacts (VP : List (VFun ℕ)) (f : VFun ℕ) : Set where
    field
      targets : targetsF f ≡ true
      calls   : callsF VP f ≡ true
      sizes   : AllF SzI f
      codes   : AllF (CodeP VP) f

  private
    tg : ∀ {VP} → All (VFacts VP) VP → All (λ f → targetsF f ≡ true) VP
    tg = Data.List.Relation.Unary.All.map VFacts.targets
    cl : ∀ {VP} → All (VFacts VP) VP → All (λ f → callsF VP f ≡ true) VP
    cl = Data.List.Relation.Unary.All.map VFacts.calls
    sz : ∀ {VP} → All (VFacts VP) VP → All (AllF SzI) VP
    sz = Data.List.Relation.Unary.All.map VFacts.sizes
    cd : ∀ {VP} → All (VFacts VP) VP → All (AllF (CodeP VP)) VP
    cd = Data.List.Relation.Unary.All.map VFacts.codes

  -- ★★ the emitted program's `Emitted`
  emitted : ∀ mainF VP → VFacts VP mainF → All (VFacts VP) VP
          → Once.Adequacy.ArchCorrectness.FlatCore.RunContext.Emitted o FS slot-size word-eq (progC mainF VP)
  emitted mainF VP fm fs = record
    { em-budget = frOf mainF
    ; em-zero   = EE.em-zero mainF VP
    ; em-start  = EE.em-start mainF VP
    ; em-image  = EE.em-image mainF VP
    ; em-alloc  = EE.em-alloc mainF VP (VFacts.sizes fm) (sz fs)
    ; em-calls  = EE.em-calls mainF VP (VFacts.calls fm) (cl fs)
    ; em-code   = EE.em-code mainF VP (VFacts.codes fm) (cd fs)
    ; em-guard  = GG.em-guard mainF VP (VFacts.targets fm) (tg fs) }
