-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VBaseE — plan 0.159 R2b (D713): ★ THE BASE RELATION AT
-- MAIN'S END (`BaseSim.end-out₀`). At `end` with the empty return stack
-- the continuation is main's (`kr-main`: `VRel.mainK`), whose code is
-- `leave`: one step, the machine halted and left, its log and fault flag
-- as they were.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ)
import Data.Nat
open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.List using (List)
open import Data.Product using (Σ; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Flat using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore

module Once.LinCore.VBaseE
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core fmt using (One; Defs; LTm)
open import Once.LinCore.Image fmt bw using (end)
open import Once.LinCore.ImageRun fmt ans bw using ([]ʳ)
open import Once.LinCore.Keys fmt bw using (module ProgramW; univ)
open import Once.LinCore.VCode fmt using (VFun; leave; module Machine; module Step)
open import Once.LinCore.VLowAt fmt bw using (module At)
open import Once.LinCore.LayerSim fmt ans bw using (locOf)
import Once.LinCore.VRel
import Once.LinCore.VBaseR
import Once.LinCore.VLoad

module EB {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (Pv : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Once.LinCore.VRel.R fmt ans bw {FS} ds f ldConst fr wordOf using (VRelated; T₀; vp-low; kr-main)
  open At U ncty using (vlow)
  open Once.LinCore.VBaseR.BR fmt ans bw {FS} ds f ldConst fr wordOf using (BaseR; base)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; mem; module Mem)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; stepsS)
  open Once.LinCore.VLoad.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (step-run)

  private
    lo : VState → LocState FS
    lo = locOf {FS} ldConst fr

    -- `leave`: halted and left, nothing else
    leave-step : ∀ (σ : VState) → VState.code σ ≡ leave → LocState.halted (lo σ) ≡ false
               → stepS Pv σ ≡ record σ { vmem = mem (record (Mem.loc (VState.vmem σ)) { halted = true ; left = true })
                                                    (Mem.alloc (VState.vmem σ)) }
    leave-step (vstate frm bl _ e m sk) refl h = step-run refl h

  -- ★ main's end
  end-out : ∀ {m n σ k} → BaseR (end {sh = T₀}) []ʳ m n σ k
          → Σ ℕ λ N → LocState.halted (lo (stepsS Pv N σ)) ≡ true
              × ending (lo (stepsS Pv N σ)) ≡ (true , LocState.faulted (lo σ))
              × LocState.ev-log (lo (stepsS Pv N σ)) ≡ LocState.ev-log (lo σ)
              × LocState.halted (lo σ) ≡ false
  end-out {σ = σ} (base record { v-pt = vp-low ρ (vlow nm ev k kg σL fi) ; v-here = (hc , _) ; v-kr = kr-main ; v-run = ru } _ _ _) =
    let E = leave-step σ hc ru
    in 1 , cong (λ τ → LocState.halted (lo τ)) E , cong (λ τ → ending (lo τ)) E , cong (λ τ → LocState.ev-log (lo τ)) E , ru
