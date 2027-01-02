-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Machine.WordAnswer — a word SigOp (`Step.pureW`, D817) answers in a register, never in memory. So what a run
-- owes for it is of its argument words alone.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.LinCore.Core.FlatTypes using (Lit)

module Once.LinCore.VCode.Machine.WordAnswer (fmt : TargetNum) {FS : FrameSemantics} (ldConst : ∀ {b} → Lit b → AbstractInstr) where

import Data.Nat
open import Data.Nat.Base using (ℕ)
open import Data.Bool.Base using (true; false; _∧_)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; sym; trans; cong)
open import Once.SigOp.Info using (module SigOpInfo; effect)
open import Once.LinCore.Core.Syntax fmt using (module Sig)
open import Once.LinCore.VCode.Syntax fmt using (module Step)
open import Once.LinCore.VCode.Machine.AnswerKind fmt {FS} ldConst using (mem-kind)
open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (pureW; pureS; wordsA; regA)

word-mem : ∀ s → pureW s ≡ true → in-memory? (Sig.sB s) ≡ true → ⊥
word-mem s pw im = f≢t (trans (sym (cong regA (mem-kind (SigOpInfo.conB (Sig.info s)) im))) (right (wordsA (SigOpInfo.baseA (Sig.info s))) (right (pureS (effect (Sig.info s))) pw)))
  where
    f≢t : false ≡ true → ⊥
    f≢t ()
    right : ∀ a {b} → a ∧ b ≡ true → b ≡ true
    right true  e = e
    right false ()
