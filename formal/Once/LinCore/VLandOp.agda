-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VLandOp — plan 0.159 R2b (D737): ★ AN OP'S STEP LANDS.
--
-- The image's `lop s` step, by its run (`VOpInv.op-inv`: the counter kept,
-- nothing allocated) and the world's contract at the machine's history
-- (`PrimOk`, D735), in a frame covering its code (`FitS`, D736): the
-- machine's `VStepOp.step-op` lands it, the base kept (`moved`), the log
-- grown by the op's events, no credit spent.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ)
import Data.Nat.Properties
open import Data.List.Base using (List; _∷_)
open import Data.Product.Base using (_×_; _,_)
open import Function.Base using (case_of_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Flat using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState)
open import Once.CCC.Machine.Flat using (module FlatMachine)

module Once.LinCore.VLandOp
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core fmt using (One; Defs; LTm; Sig; sdom; scod; ⌜_⌝; lop)
open import Once.LinCore.Image fmt bw using (Codeᴵ; _⨾_; prim)
open import Once.LinCore.ImageRun fmt ans bw using (Ret; StepI)
open import Once.LinCore.ImageSim fmt ans bw using (done)
open import Once.LinCore.HeldI fmt ans bw using (InvI; module InvI)
open import Once.LinCore.Code fmt bw using (_∣_; _∥_; Slots; Stk; _∷ˢ_)
open import Once.LinCore.Keys fmt bw using (module ProgramW; univ)
open import Once.LinCore.Values fmt bw using (MV; mone)
open import Once.LinCore.Events fmt ans bw using (Run; gives)
open import Once.LinCore.VCode fmt using (VFun; module Machine; module Step)
open import Once.LinCore.VBaseR fmt ans bw using (inj-keep; NoAlloc)
open import Once.LinCore.StepOp fmt ans bw using (evsOf; module Agree)
import Data.Nat
import Once.LinCore.VRel
import Once.LinCore.VBaseR
import Once.LinCore.VFit
import Once.LinCore.VOpInv
import Once.LinCore.VStepOp
import Once.LinCore.VOff

module LO {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (P : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U)
  open Once.LinCore.VRel.R fmt ans bw {FS} ds f ldConst fr wordOf using (T₀; VRelated; module VRelated; FrameOK; frame-keep; moved)
  open Once.LinCore.VBaseR.BR fmt ans bw {FS} ds f ldConst fr wordOf using (BaseR; base; module L)
  open L P using (Land; land)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; module Mem)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; module VState)
  open FlatMachine {FS} using (module FlatState)
  open FlatState using (floc)
  open Agree {FS} U wordOf using (OpVal)
  open Once.LinCore.VFit.F fmt bw {FS} ldConst fr using (FitS)
  open Once.LinCore.VStepOp.SO fmt ans bw {FS} ds f ldConst fr wordOf P using (step-op; logOf)

  private
    land-op′ : ∀ {Δ} {ds′ : Defs Δ} {s : Sig} {Es S U′} {k : Codeᴵ (Es ∣ ⌜ scod s ⌝ ∷ S) U′} {r : Ret U′ T₀}
                 {es : Slots Es} {x : MV ⌜ sdom s ⌝} {w : MV ⌜ scod s ⌝} {os : Stk S} {n n′ t σ h k₀}
             → (R : Run ds′ (lop s) mone x n (gives w n′) t) → (n′ ≡ n) × NoAlloc t
             → (∀ fs → LocState.ev-log (floc fs) ≡ logOf σ → OpVal s x w (evsOf t) fs) → FitS σ
             → InvI (es ∥ x ∷ˢ os) r n h → BaseR (prim ds′ (lop s) ⨾ k) r (es ∥ x ∷ˢ os) n σ k₀
             → Land (StepI.i-prim {k = k} {r = r} {es = es} {os = os} R) σ k₀
    land-op′ {k = k} {r} {es} {os = os} {σ = σ} {k₀ = k₀} R (refl , na) C fit inv (base V (_ , hfk) inj hfr fok) =
      case step-op V fit fok C of λ where
        (N , σ′ , Eq , (W , θW) , LOG , K , T) → case moved Eq W of λ where
          (W′ , θW′) →
            land N k₀ done refl
              (base W′ hfk
                 (λ {h′} inv′ → subst (λ θ → Once.LinCore.VOff.Inj fmt ans bw θ h′) (sym (trans θW′ θW))
                    (inj-keep (StepI.i-prim {k = k} {r = r} {es = es} {os = os} R) (InvI.i-h inv) na (inj (InvI.i-h inv)) inv′))
                 hfr (subst FrameOK (sym Eq) (frame-keep K fok)))
              refl
              (trans (cong logOf Eq) LOG)
              (Data.Nat.Properties.m≤n+m k₀ _)
              T

  -- ★ an op lands: by its run, the contract at the machine's history, the frame covering its code
  land-op : ∀ {Δ} {ds′ : Defs Δ} {s : Sig} {Es S U′} {k : Codeᴵ (Es ∣ ⌜ scod s ⌝ ∷ S) U′} {r : Ret U′ T₀}
              {es : Slots Es} {x : MV ⌜ sdom s ⌝} {w : MV ⌜ scod s ⌝} {os : Stk S} {n n′ t σ h k₀}
          → (R : Run ds′ (lop s) mone x n (gives w n′) t)
          → (∀ fs → LocState.ev-log (floc fs) ≡ logOf σ → OpVal s x w (evsOf t) fs) → FitS σ
          → InvI (es ∥ x ∷ˢ os) r n h → BaseR (prim ds′ (lop s) ⨾ k) r (es ∥ x ∷ˢ os) n σ k₀
          → Land (StepI.i-prim {k = k} {r = r} {es = es} {os = os} R) σ k₀
  land-op R = land-op′ R (Once.LinCore.VOpInv.op-inv fmt ans bw R)
