-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.EmitStep — plan 0.159 R4 (D540): ★ THE EMISSION'S
-- SIMULATION, STEP BY STEP.
--
-- `LayerSim.EmitSim` is about whole runs. Its proof is a step simulation:
-- a relation `R` between the VCode machine's states and the flat machine's,
-- holding after the image's start step, giving equal observables, and kept
-- by each VCode step through a flat run (possibly empty: a halted machine,
-- a coalesced move) with no fewer control steps. `emitSim` proves
-- `EmitSim` from it, by induction on the VCode run. What is left of R4 is
-- the relation (names ↔ their locations, the VCode stack ↔ the flat
-- frames, the code ↔ the pc) and the step, per instruction.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; z≤n)
open import Data.Nat.Properties using (≤-trans; +-mono-≤)
open import Data.List using ([])
open import Data.Bool using (false)
open import Data.Product using (Σ; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; subst; sym)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Flat using (Base; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (AbstractTrace; AbstractInstr; LocState; ending)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open import Once.Adequacy.FlatEvents using (module FlatEventTrace)
import Data.Nat

module Once.LinCore.EmitStep (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.VCode fmt using (VFun; module Machine)
open import Once.LinCore.LayerSim fmt ans bw using (locOf; Obs; vctrl; vctrls; EmitSim)

module _ {FS : FrameSemantics} (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) where
  open FlatMachine {FS} using (FlatState; module FlatState)
  open FlatState using (floc)
  open FlatStepsAPI {FS} using (FlatSteps; FlatSteps-++; [])
  open FlatEventTrace {FS} using (chain-ctrls; chain-ctrls-++; ctrls-≤ʳ)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VProg; VState; stepS; stepsS)

  -- ★ a step simulation of program `P` from `v₀` by `image` from `fs₀`
  record StepSim (P : VProg) (v₀ : VState) (image : AbstractTrace) (fs₀ : FlatState) : Set₁ where
    field
      R : VState → FlatState → Set
      -- the flat machine starts running, with an empty log; its first step is the image's start
      start-ending : ending (floc fs₀) ≡ (false , false)
      start-log    : LocState.ev-log (floc fs₀) ≡ []
      fs₁   : FlatState
      first : FlatSteps image 1 fs₀ fs₁
      init  : R v₀ fs₁
      -- related states show the same
      obs  : ∀ {σ fs} → R σ fs → Obs ldConst fr (floc fs) ≡ Obs ldConst fr (locOf ldConst fr σ)
      -- ★ a VCode step: a flat run keeping the relation, with no fewer control steps
      step : ∀ {σ fs} → R σ fs → Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps image M fs fs′) λ ch
             → R (stepS P σ) fs′ × vctrl ldConst fr σ ≤ chain-ctrls ch

  module _ {P : VProg} {v₀ : VState} {image : AbstractTrace} {fs₀ : FlatState} (S : StepSim P v₀ image fs₀) where
    open StepSim S using (R; fs₁; first; init; obs; step)

    -- `N` VCode steps from related states: a flat run to related states, with no fewer control steps
    run : ∀ N {σ fs} → R σ fs → Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps image M fs fs′) λ ch
          → R (stepsS P N σ) fs′ × vctrls ldConst fr P N σ ≤ chain-ctrls ch
    run zero    r = 0 , _ , [] , r , z≤n
    run (suc N) r =
      let (M₁ , fs₂ , ch₁ , r₁ , c₁) = step r
          (M₂ , fs₃ , ch₂ , r₂ , c₂) = run N r₁
      in M₁ + M₂ , fs₃ , FlatSteps-++ ch₁ ch₂ , r₂
         , subst (_ ≤_) (sym (chain-ctrls-++ ch₁ ch₂)) (+-mono-≤ c₁ c₂)

    -- ★★ the emission's simulation, of its step simulation
    emitSim : EmitSim ldConst fr P v₀ image fs₀
    emitSim = record
      { start-ending = StepSim.start-ending S ; start-log = StepSim.start-log S
      ; match = λ N →
          let (M , fs′ , ch , r , c) = run N init
          in M , fs′ , FlatSteps-++ first ch , obs r , ≤-trans c (ctrls-≤ʳ first ch) }
