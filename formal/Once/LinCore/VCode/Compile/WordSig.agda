-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Compile.WordSig — plan 0.159 ana B4: ★ A WORD SIGOP, at the target's numerics alone (D816):
-- pure, its argument words (scalars and pairs of them), its answer one register word. The machine runs one by its
-- value, the memory as it was (`VCode.Syntax.Step.wordRun`), so it moves past any straight instruction that neither
-- reads its answer nor writes its operands (`Compile.Sink`). `VCode.Syntax.Step.pureW` and `Compile.Emit.Emit.wordS`
-- are the same test inside modules over a frame semantics and a backend; they are to be defined by this one.
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.VCode.Compile.WordSig (fmt : TargetNum) where

open import Data.Bool using (Bool; true; false; _∧_)
open import Once.SigOp.Info using (module SigOpInfo; EffectShape; Pure; effect)
import Once.Spec.Type
open import Once.LinCore.Core.Syntax fmt using (Sig; module Sig)

pureB : ∀ {B} → EffectShape B → Bool
pureB Pure = true
{-# CATCHALL #-}
pureB _    = false

-- a base of words: scalars and pairs of them
wordsB : ∀ {A} → Once.Spec.Type.Base Once.Spec.Type.∅ₖ A → Bool
wordsB Once.Spec.Type.b-Unit    = true
wordsB Once.Spec.Type.b-Int     = true
wordsB Once.Spec.Type.b-Float   = true
wordsB (Once.Spec.Type.b-* l r) = wordsB l ∧ wordsB r
{-# CATCHALL #-}
wordsB _                        = false

-- a base one register holds
regB : ∀ {A} → Once.Spec.Type.Base Once.Spec.Type.∅ₖ A → Bool
regB Once.Spec.Type.b-Int   = true
regB Once.Spec.Type.b-Float = true
{-# CATCHALL #-}
regB _                      = false

wordSig : Sig → Bool
wordSig s = pureB (effect (Sig.info s)) ∧ wordsB (SigOpInfo.baseA (Sig.info s)) ∧ regB (SigOpInfo.conB (Sig.info s))
