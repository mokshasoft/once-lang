-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Passes.SinkSim — plan 0.159, ana Part B, B4: ★ THE SINKING IS SIMULATED (`Passes.Follow.PassSim`):
-- a program, each function sized as its sunk form, and the program sunk, from the emission's start of each. By
-- `Passes.SunkState.SU.sim`, nothing pending at the start.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

import Once.Spec.Name
open import Data.Nat using (ℕ; _+_; _≤_)
import Data.Nat
open import Data.Nat.Properties using (≤-reflexive; +-identityʳ)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.List.Relation.Unary.All using ([])
open import Data.List.Relation.Binary.Pointwise.Base using (Pointwise; []; _∷_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (AbstractInstr; AbstractTrace; StoredValue; Registers; RegOps)

module Once.LinCore.VCode.Passes.SinkSim (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; module Step; module Machine)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (sinkFn)
open import Once.LinCore.VCode.Passes.Sunk fmt using (refl-sk)
open import Once.LinCore.VCode.Passes.SunkState fmt ans bw using (FnR; module SU)
open import Once.LinCore.VCode.Passes.SinkFn fmt bw using (sink-blks)
open import Once.LinCore.VCode.Passes.Follow fmt ans bw using (PassSim; matched)
open import Once.LinCore.VCode.Machine.RegsOff fmt using (module RO)
import Once.LinCore.VCode.Emit.Start

module _ {FS : FrameSemantics} (ldConst : ∀ {b} → Lit b → AbstractInstr) (litW : ∀ {b} → Lit b → StoredValue FS)
         (litE : ∀ {b} (v : Lit b) m → Step.run {FS} {ℕ} Data.Nat._≟_ ldConst (ldConst v) m ≡ Step.withO {FS} {ℕ} Data.Nat._≟_ ldConst (litW v) m)
         (fr : VFun ℕ → ℕ) where
  private
    -- a function's size, its sunk form's
    fr₀ : VFun ℕ → ℕ
    fr₀ f = fr (sinkFn f)

    fn-sink : ∀ f → FnR fr₀ fr f (sinkFn f)
    fn-sink f = record { f-name = refl ; f-pars = refl ; f-entry = refl-sk (VFun.entry f) ; f-blks = sink-blks f ; f-frame = refl }

    fns-sink : ∀ fs → Pointwise (FnR fr₀ fr) fs (map sinkFn fs)
    fns-sink []       = []
    fns-sink (f ∷ fs) = fn-sink f ∷ fns-sink fs

  sink-sim : ∀ (P VP VP′ : List (VFun ℕ)) (k : ℕ) (ro : RegOps) (H H′ : Once.Spec.Name.CanonicalName → ℕ) (image image′ : AbstractTrace)
               (mF : VFun ℕ) (ef : FrameSemantics.Frame FS) (er : Registers FS)
           → PassSim {FS} ldConst fr₀ fr P (map sinkFn P) (Once.LinCore.VCode.Emit.Start.Start.v₀ fmt ans bw {FS} ldConst fr₀ VP k ro H image mF ef er)
                                                        (Once.LinCore.VCode.Emit.Start.Start.v₀ fmt ans bw {FS} ldConst fr VP′ k ro H′ image′ (sinkFn mF) ef er)
  sink-sim P VP VP′ k ro H H′ image image′ mF ef er = record
    { K     = 0
    ; match = λ N t → let o = sim N (rel (sink-blks mF) (refl-sk (VFun.entry mF)) [] (λ _ _ → refl) tt same []) t
                      in matched (Out.M-n o) (Out.o-obs o) (≤-reflexive (trans (Out.o-ctl o) (sym (+-identityʳ _)))) (Out.o-tr o) }
    where
      open RO {FS} ldConst using (same)
      open SU {FS} ldConst litW litE fr₀ fr P (map sinkFn P) (fns-sink P) using (sim; rel; Out; module Out)

  -- ★ the same, at a sizing, a program, a start and a main known up to equations: they are variables here, so a user
  -- compares no two spellings of its program (`Passes.Owed`)
  sink-at : ∀ {fr₁ : VFun ℕ → ℕ} {P₁ P VP VP₀ : List (VFun ℕ)} {k : ℕ} {ro : RegOps} {H : Once.Spec.Name.CanonicalName → ℕ} {image : AbstractTrace}
              {mF mF′ : VFun ℕ} {ef : FrameSemantics.Frame FS} {er : Registers FS} {v₁ : Machine.VState {FS} {ℕ} Data.Nat._≟_ ldConst fr₁}
              (e : fr₁ ≡ λ g → fr (sinkFn g))
          → P₁ ≡ P → VP ≡ map sinkFn P
          → subst (Machine.VState {FS} {ℕ} Data.Nat._≟_ ldConst) e v₁
            ≡ Once.LinCore.VCode.Emit.Start.Start.v₀ fmt ans bw {FS} ldConst (λ g → fr (sinkFn g)) VP₀ k ro H image mF ef er
          → mF′ ≡ sinkFn mF
          → PassSim {FS} ldConst fr₁ fr P₁ VP v₁ (Once.LinCore.VCode.Emit.Start.Start.v₀ fmt ans bw {FS} ldConst fr VP₀ k ro H image mF′ ef er)
  sink-at {P = P} {VP₀ = VP₀} {k} {ro} {H} {image} {mF} {_} {ef} {er} refl refl refl refl refl =
    sink-sim P VP₀ VP₀ k ro H H image image mF ef er
