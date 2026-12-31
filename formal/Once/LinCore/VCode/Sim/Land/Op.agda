-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Land.Op (was `VLandOp`, T4b) — plan 0.159 R2b (D737): ★ AN OP'S STEP LANDS.
--
-- The image's `lop s` step, by its run (`VCode.Sim.OpInvert.op-inv`: the counter kept,
-- nothing allocated) and the world's contract at the machine's history
-- (`PrimOk`, D735), in a frame covering its code (`FitS`, D736): the
-- machine's `VCode.Sim.Step.Op.step-op` lands it, the base kept (`moved`), the log
-- grown by the op's events, no credit spent.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ)
import Data.Nat.Properties
open import Data.List.Base using (List; _∷_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Function.Base using (case_of_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState)
open import Once.CCC.Machine.Flat using (module FlatMachine)

module Once.LinCore.VCode.Sim.Land.Op
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; Sig; sdom; scod; ⌜_⌝; lop)
open import Once.LinCore.Image.Machine fmt bw using (Codeᴵ; _⨾_; prim)
open import Once.LinCore.Image.Run fmt ans bw using (Ret; StepI)
open import Once.LinCore.Image.Simulation fmt ans bw using (done)
open import Once.LinCore.Image.HoldsImage fmt ans bw using (InvI; module InvI)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; _∥_; Slots; Stk; _∷ˢ_)
open import Once.LinCore.Image.Universe fmt bw using (module ProgramW; univ)
open import Once.LinCore.Core.Values fmt bw using (MV; mone)
open import Once.LinCore.Events.Semantics fmt ans bw using (Run; gives)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module Machine; module Step)
open import Once.LinCore.VCode.Sim.Base.Relation fmt ans bw using (inj-keep; NoAlloc)
open import Once.LinCore.Machine.OpStep fmt ans bw using (evsOf; module Agree)
import Data.Nat
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Base.Relation
import Once.LinCore.VCode.Machine.FrameCoversCode
import Once.LinCore.VCode.Sim.OpInvert
import Once.LinCore.VCode.Sim.Step.Op
import Once.LinCore.VCode.Sim.Step.SumTag
import Once.LinCore.VCode.Sim.TopOperandOwned

module LO {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (P : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf using (T₀; VRelated; module VRelated; FrameOK; frame-keep; moved; InT)
  open Once.LinCore.VCode.Sim.Base.Relation.BR fmt ans bw {FS} ds f ldConst fr wordOf using (BaseR; base; module BaseR; module L)
  open L P using (Land; module Land; land)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; module Mem)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; module VState)
  open FlatMachine {FS} using (module FlatState)
  open FlatState using (floc)
  open Agree {FS} U wordOf using (OpVal)
  open Once.LinCore.VCode.Machine.FrameCoversCode.F fmt bw {FS} ldConst fr using (FitS)
  open Once.LinCore.VCode.Sim.Step.Op.SO fmt ans bw {FS} ds f ldConst fr wordOf P using (step-op; logOf)
  open Once.LinCore.VCode.Sim.Step.SumTag.ST fmt ans bw {FS} ds f ldConst fr wordOf P using (moved-InT)

  private
    land-op′ : ∀ {Δ} {ds′ : Defs Δ} {s : Sig} {Es S U′} {k : Codeᴵ (Es ∣ ⌜ scod s ⌝ ∷ S) U′} {r : Ret U′ T₀}
                 {es : Slots Es} {x : MV ⌜ sdom s ⌝} {w : MV ⌜ scod s ⌝} {os : Stk S} {n n′ t σ h k₀}
             → (R : Run ds′ (lop s) mone x n (gives w n′) t) → (n′ ≡ n) × NoAlloc t
             → (∀ fs → LocState.ev-log (floc fs) ≡ logOf σ → OpVal s x w (evsOf t) fs) → FitS σ
             → InvI (es ∥ x ∷ˢ os) r n h → BaseR (prim ds′ (lop s) ⨾ k) r (es ∥ x ∷ˢ os) n σ k₀
             → Land (StepI.i-prim {k = k} {r = r} {es = es} {os = os} R) σ k₀
    land-op′ {k = k} {r} {es} {os = os} {σ = σ} {k₀ = k₀} R (refl , na) C fit inv (base V (_ , hfk) inj hfr fok) =
      case step-op V fit fok C of λ where
        (N , σ′ , Eq , (W , θW , _) , LOG , K , T) → case moved Eq W of λ where
          (W′ , θW′) →
            land N k₀ done refl
              (base W′ hfk
                 (λ {h′} inv′ → subst (λ θ → Once.LinCore.VCode.Sim.TopOperandOwned.Inj fmt ans bw θ h′) (sym (trans θW′ θW))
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
  land-op R = land-op′ R (Once.LinCore.VCode.Sim.OpInvert.op-inv fmt ans bw R)

  -- ★ (plan 0.159, ana Part B, B3) an op in a while's test lands in the test (`Step.Op.OpStep`'s keep)
  private
    op-test′ : ∀ {Δ} {ds′ : Defs Δ} {s : Sig} {Es S U′} {k : Codeᴵ (Es ∣ ⌜ scod s ⌝ ∷ S) U′} {r : Ret U′ T₀}
                 {es : Slots Es} {x : MV ⌜ sdom s ⌝} {w : MV ⌜ scod s ⌝} {os : Stk S} {n n′ t σ h k₀}
             → (R : Run ds′ (lop s) mone x n (gives w n′) t) → (e : (n′ ≡ n) × NoAlloc t)
             → (C : ∀ fs → LocState.ev-log (floc fs) ≡ logOf σ → OpVal s x w (evsOf t) fs) → (fit : FitS σ)
             → (inv : InvI (es ∥ x ∷ˢ os) r n h) → (b : BaseR (prim ds′ (lop s) ⨾ k) r (es ∥ x ∷ˢ os) n σ k₀)
             → InT (VRelated.v-pt (BaseR.rel b)) → InT (VRelated.v-pt (BaseR.rel (Land.base′ (land-op′ R e C fit inv b))))
    op-test′ R (refl , na) C fit inv (base V _ _ _ fok) t =
      moved-InT (proj₁ (proj₂ (proj₂ (step-op V fit fok C)))) (proj₁ (proj₁ (proj₂ (proj₂ (proj₂ (step-op V fit fok C))))))
                (proj₂ (proj₂ (proj₁ (proj₂ (proj₂ (proj₂ (step-op V fit fok C)))))) t)

  op-land-test : ∀ {Δ} {ds′ : Defs Δ} {s : Sig} {Es S U′} {k : Codeᴵ (Es ∣ ⌜ scod s ⌝ ∷ S) U′} {r : Ret U′ T₀}
                   {es : Slots Es} {x : MV ⌜ sdom s ⌝} {w : MV ⌜ scod s ⌝} {os : Stk S} {n n′ t σ h k₀}
               → (R : Run ds′ (lop s) mone x n (gives w n′) t)
               → (C : ∀ fs → LocState.ev-log (floc fs) ≡ logOf σ → OpVal s x w (evsOf t) fs) → (fit : FitS σ)
               → (inv : InvI (es ∥ x ∷ˢ os) r n h) → (b : BaseR (prim ds′ (lop s) ⨾ k) r (es ∥ x ∷ˢ os) n σ k₀)
               → InT (VRelated.v-pt (BaseR.rel b)) → InT (VRelated.v-pt (BaseR.rel (Land.base′ (land-op R C fit inv b))))
  op-land-test R = op-test′ R (Once.LinCore.VCode.Sim.OpInvert.op-inv fmt ans bw R)
