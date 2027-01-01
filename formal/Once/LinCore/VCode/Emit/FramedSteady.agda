-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.FramedSteady — plan 0.159 step 4a (3e): A STEP THAT MOVES NO FRAME, WITH THE PUSHED FRAMES ON. The step
-- theorem's answer for the plain program (`Step.Out`: a chain of its flat steps to a related state) is, where the chain does not
-- end halted, one for the emitted program from the same states with the pushed frames on: the flat chain by
-- `FramedChain.carry`, the VCode step by `FramedMem.stepS-onto`, the relation the plain states' own.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; _≤_)
open import Data.Nat.Properties using (_≟_)
open import Data.Bool.Base using (false)
open import Data.List.Base using (List)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; sym; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.Spec.Name using (CanonicalName)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.LinCore.Core.FlatTypes using (Lit)
import Once.LinCore.VCode.Syntax
import Once.LinCore.VCode.Emit.FramedStep

module Once.LinCore.VCode.Emit.FramedSteady (fmt : TargetNum) {FS : FrameSemantics} (ldConst : ∀ {b} → Lit b → AbstractInstr)
                                            (k : ℕ) (ro : RegOps) (H : CanonicalName → ℕ) (FR : ℕ)
                                            (fr : Once.LinCore.VCode.Syntax.VFun fmt ℕ → ℕ) (VP : List (Once.LinCore.VCode.Syntax.VFun fmt ℕ))
                                            (A : Once.LinCore.VCode.Emit.FramedStep.Frames fmt {FS}) (P R : AbstractTrace) (In : ℕ → Set) where

open Once.LinCore.VCode.Syntax fmt using (module Machine)
open Machine {FS} {ℕ} _≟_ ldConst fr using (VState; module VState; stepS)
open import Once.LinCore.VCode.Emit.FramedStep fmt {FS} using (onto)
open import Once.LinCore.VCode.Emit.FramedPush fmt {FS} using (own)
open import Once.LinCore.VCode.Emit.FramedChain fmt {FS} ldConst k ro H FR A P R In using (Twin; At; carry)
open import Once.LinCore.VCode.Emit.FramedMem fmt {FS} ldConst using (NSE; ontoV; FramedC; stepS-onto)
open import Once.LinCore.VCode.Emit.Steady {FS} using (shifts)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open import Once.Adequacy.FlatEvents using (module FlatEventTrace)
open FlatStepsAPI {FS} using (FlatSteps)
open FlatEventTrace {FS} using (chain-ctrls)
open FlatMachine {FS} using (FlatState; module FlatState)
open FlatState using (floc; falloc)

-- ★ the emitted program's answer: the same states' step, the frames on
record Steady (Rel : VState → FlatState → Set) (σ : VState) (fs : FlatState) (c : ℕ) : Set where
  field
    M    : ℕ
    fs′  : FlatState
    ch   : FlatSteps R M (onto A fs) (onto A fs′)
    vm   : stepS VP (ontoV fr VP A σ) ≡ ontoV fr VP A (stepS VP σ)
    rel  : Rel (stepS VP σ) fs′
    ctl  : c ≤ chain-ctrls ch
    at   : At fs′
    kept : own (falloc fs′) ≡ own (falloc fs)

steady : Twin → ∀ {Rel : VState → FlatState → Set} {σ fs c} → FramedC fr VP (VState.code σ) → NSE (VState.env σ) → At fs
       → (o : Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps P M fs fs′) λ ch → Rel (stepS VP σ) fs′ × c ≤ chain-ctrls ch × shifts ch ≡ 0)
       → LocState.halted (floc (proj₁ (proj₂ o))) ≡ false → Steady Rel σ fs c
steady tw {Rel} {σ} {fs} {c} F n S (M , fs′ , ch , r , le , z) h = of (carry tw ch z h S)
  where
    of : Σ (FlatSteps R M (onto A fs) (onto A fs′)) (λ ch′ → chain-ctrls ch′ ≡ chain-ctrls ch × At fs′ × own (falloc fs′) ≡ own (falloc fs)) → Steady Rel σ fs c
    of (ch′ , e , S′ , o) = record
      { M = M ; fs′ = fs′ ; ch = ch′ ; vm = stepS-onto fr VP A F n ; rel = r ; ctl = subst (c ≤_) (sym e) le ; at = S′ ; kept = o }
