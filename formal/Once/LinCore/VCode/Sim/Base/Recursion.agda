-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Base.Recursion — plan 0.159 arm 2 B (R1): ★★ THE BASE RELATION'S STEP AT THE TREE RECURSION'S
-- CALL. `Sim.Base.FoldCall.land-sum`'s form: at an owned fold's call that the recursion takes (`Lower.recOn`), the
-- machine runs the call whole (`Arm.Recursion.Step.rec-step`, from the core's run of the fold, R3, and the machine's
-- run at any run's value, R4), the image is left on the path's rest, the base holds at its end, the log is the step's
-- (none), the credit the rest's loop entries (none).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _+_; _≤_; z≤n)
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.List.Properties using (++-identityʳ)
open import Data.Bool.Base using (true)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Function.Base using (case_of_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState)

module Once.LinCore.VCode.Sim.Base.Recursion
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; Tm; LF∙; μt; lcata; owns; borrows; Hold; algE; algF)
open import Once.LinCore.Image.Machine fmt bw using (Codeᴵ; _⨾_; call; kfold; Key; BSig; compᴵ)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Image.Run fmt ans bw using (Ret; StepI)
open import Once.LinCore.Image.Simulation fmt ans bw using (loops)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; _∥_; Slots; Stk; _∷ˢ_; see)
open import Once.LinCore.Image.Universe fmt bw using (allK; univ; module In; module ProgramW)
open import Once.LinCore.Core.Values fmt bw using (MV)
open import Once.LinCore.Events.Semantics fmt ans bw using (Run; gives; cnt; ios)
open import Once.LinCore.Image.PlainRuns fmt ans bw using (Plain)
open import Once.LinCore.Image.HoldsImage fmt ans bw using (InvI; module InvI; InvH)
open import Once.LinCore.VCode.Sim.TopOperandOwned fmt ans bw using (Inj)
open import Once.LinCore.Machine.OpStep fmt ans bw using (ioEvent)
open import Once.LinCore.VCode.Layers fmt ans bw using (locOf)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module Machine; module Step)
open import Once.LinCore.VCode.Sim.Base.Relation fmt ans bw using (hf-nh)
open import Once.LinCore.VCode.Arm.Recursion.Step fmt ans bw using (RecOut; module RecOut; RecOutW; module RecOutW; module RS)
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Base.Relation
import Once.LinCore.VCode.Trace.Residue

module SR {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
          (Pv : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U)
  open In U using (CIn)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf using (VRelated; module VRelated; T₀; frame-keep; FrameKeep)
  open Once.LinCore.VCode.Sim.Base.Relation.BR fmt ans bw {FS} ds f ldConst fr wordOf using (BaseR; base; module L)
  open L Pv using (Land; land)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; module Mem)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; module VState; stepsS)
  open RS {FS} ds f ldConst fr wordOf Pv using (RecStep; module RecStep; rec-step; rec-stepL)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr Pv using (Tr)

  -- ★★ THE RECURSION'S CALL LANDS (an owned fold): from the core's run (R3) and the machine's run at any run's
  -- value (R4); its answer holds no cell
  land-rec : ∀ {Γ′} {ds′ : Defs Γ′} {F E E′ I Es S U′ A} {pa : SrcPath} {w : Hold F E E′ I} {alg : Tm Γ′ (algE w) (LF∙ (algF w) A) A}
               {k : Codeᴵ (E′ ∷ Es ∣ A ∷ S) U′} {r : Ret U′ T₀}
               {es : Slots (E′ ∷ Es)} {v : MV I} {os : Stk S} {n σ h k₀}
               {sh′ U″} {c′ : Codeᴵ sh′ U″} {r′ : Ret U″ T₀} {m′ n′ t}
           → (st : StepI (compᴵ ds′ (lcata F {at = pa} w alg) k) r (es ∥ v ∷ˢ os) n t c′ r′ m′ n′)
           → InvI (es ∥ v ∷ˢ os) r n h → CIn (compᴵ ds′ (lcata F {at = pa} w alg) k)
           → BaseR (compᴵ ds′ (lcata F {at = pa} w alg) k) r (es ∥ v ∷ˢ os) n σ k₀
           → (∀ (x : MV A) i → cnt x i ≡ 0)
           → (ro : RecOutW ds′ pa w alg (see es) v n)
           → (∀ (V : VRelated (compᴵ ds′ (lcata F {at = pa} w alg) k) r (es ∥ v ∷ˢ os) n σ)
                → InvH (es ∥ (v ∷ˢ os)) r n h → Inj (VRelated.v-θ V) h
                → ∀ n″ → Σ ℕ λ N → Σ VState λ σ′ → stepsS Pv N σ ≡ σ′
                   × Σ (VRelated k r (es ∥ RecOutW.w ro ∷ˢ os) n″ σ′) (λ W → VRelated.v-θ W ≡ VRelated.v-θ V)
                   × LocState.ev-log (Mem.loc (VState.vmem σ′)) ≡ LocState.ev-log (Mem.loc (VState.vmem σ))
                   × FrameKeep σ σ′
                   × Tr N σ)
           → Land st σ k₀
  land-rec {w = owns} {σ = σ} {k₀ = k₀} {t = t} st inv C (base V (_ , hfk) inj hfr fok) c0 ro lc =
    case rec-step V (InvI.i-h inv) (inj (InvI.i-h inv)) C (hf-nh hfk) st c0 ro (lc V (InvI.i-h inv) (inj (InvI.i-h inv))) of λ where
      S → land (RecStep.N S) (loops (RecStep.rest S) + 0) (RecStep.rest S) (RecStep.nio S)
               (base (RecStep.base S) hfk (RecStep.inj′ S) hfr (frame-keep {σ = σ} {τ = stepsS Pv (RecStep.N S) σ} (RecStep.keep S) fok)) refl
               (trans (RecStep.log S) (sym (trans (cong (λ z → LocState.ev-log (locOf {FS} ldConst fr σ) ++ map ioEvent z) (RecStep.iot S)) (++-identityʳ _))))
               (subst (λ z → z + 0 ≤ _) (sym (RecStep.zl S)) z≤n)
               (RecStep.tr S)
  land-rec {w = borrows p} {σ = σ} {k₀ = k₀} {t = t} st inv C (base V (_ , hfk) inj hfr fok) c0 ro lc =
    case rec-step V (InvI.i-h inv) (inj (InvI.i-h inv)) C (hf-nh hfk) st c0 ro (lc V (InvI.i-h inv) (inj (InvI.i-h inv))) of λ where
      S → land (RecStep.N S) (loops (RecStep.rest S) + 0) (RecStep.rest S) (RecStep.nio S)
               (base (RecStep.base S) hfk (RecStep.inj′ S) hfr (frame-keep {σ = σ} {τ = stepsS Pv (RecStep.N S) σ} (RecStep.keep S) fok)) refl
               (trans (RecStep.log S) (sym (trans (cong (λ z → LocState.ev-log (locOf {FS} ldConst fr σ) ++ map ioEvent z) (RecStep.iot S)) (++-identityʳ _))))
               (subst (λ z → z + 0 ≤ _) (sym (RecStep.zl S)) z≤n)
               (RecStep.tr S)

  -- ★★ (plan 0.159 arm 5 B2) …at an answer that may hold cells (an in-place list write's): the machine's run at a
  -- placement of its own, injective at the end's holds (`rec-stepL`)
  land-recL : ∀ {Γ′} {ds′ : Defs Γ′} {F E E′ I Es S U′ A} {pa : SrcPath} {w : Hold F E E′ I} {alg : Tm Γ′ (algE w) (LF∙ (algF w) A) A}
                {k : Codeᴵ (E′ ∷ Es ∣ A ∷ S) U′} {r : Ret U′ T₀}
                {es : Slots (E′ ∷ Es)} {v : MV I} {os : Stk S} {n σ h k₀}
                {sh′ U″} {c′ : Codeᴵ sh′ U″} {r′ : Ret U″ T₀} {m′ n′ t}
            → (st : StepI (compᴵ ds′ (lcata F {at = pa} w alg) k) r (es ∥ v ∷ˢ os) n t c′ r′ m′ n′)
            → InvI (es ∥ v ∷ˢ os) r n h → CIn (compᴵ ds′ (lcata F {at = pa} w alg) k)
            → BaseR (compᴵ ds′ (lcata F {at = pa} w alg) k) r (es ∥ v ∷ˢ os) n σ k₀
            → (ro : RecOutW ds′ pa w alg (see es) v n)
            → (∀ (V : VRelated (compᴵ ds′ (lcata F {at = pa} w alg) k) r (es ∥ v ∷ˢ os) n σ)
                 → InvH (es ∥ (v ∷ˢ os)) r n h → Inj (VRelated.v-θ V) h
                 → ∀ n″ → Σ ℕ λ N → Σ VState λ σ′ → stepsS Pv N σ ≡ σ′
                    × Σ (VRelated k r (es ∥ RecOutW.w ro ∷ˢ os) n″ σ′) (λ W → ∀ {h″} → InvH (es ∥ (RecOutW.w ro ∷ˢ os)) r n″ h″ → Inj (VRelated.v-θ W) h″)
                    × LocState.ev-log (Mem.loc (VState.vmem σ′)) ≡ LocState.ev-log (Mem.loc (VState.vmem σ))
                    × FrameKeep σ σ′
                    × Tr N σ)
            → Land st σ k₀
  land-recL {w = owns} {σ = σ} {k₀ = k₀} {t = t} st inv C (base V (_ , hfk) inj hfr fok) ro lc =
    case rec-stepL C (hf-nh hfk) st ro (lc V (InvI.i-h inv) (inj (InvI.i-h inv))) of λ where
      S → land (RecStep.N S) (loops (RecStep.rest S) + 0) (RecStep.rest S) (RecStep.nio S)
               (base (RecStep.base S) hfk (RecStep.inj′ S) hfr (frame-keep {σ = σ} {τ = stepsS Pv (RecStep.N S) σ} (RecStep.keep S) fok)) refl
               (trans (RecStep.log S) (sym (trans (cong (λ z → LocState.ev-log (locOf {FS} ldConst fr σ) ++ map ioEvent z) (RecStep.iot S)) (++-identityʳ _))))
               (subst (λ z → z + 0 ≤ _) (sym (RecStep.zl S)) z≤n)
               (RecStep.tr S)
  land-recL {w = borrows p} {σ = σ} {k₀ = k₀} {t = t} st inv C (base V (_ , hfk) inj hfr fok) ro lc =
    case rec-stepL C (hf-nh hfk) st ro (lc V (InvI.i-h inv) (inj (InvI.i-h inv))) of λ where
      S → land (RecStep.N S) (loops (RecStep.rest S) + 0) (RecStep.rest S) (RecStep.nio S)
               (base (RecStep.base S) hfk (RecStep.inj′ S) hfr (frame-keep {σ = σ} {τ = stepsS Pv (RecStep.N S) σ} (RecStep.keep S) fok)) refl
               (trans (RecStep.log S) (sym (trans (cong (λ z → LocState.ev-log (locOf {FS} ldConst fr σ) ++ map ioEvent z) (RecStep.iot S)) (++-identityʳ _))))
               (subst (λ z → z + 0 ≤ _) (sym (RecStep.zl S)) z≤n)
               (RecStep.tr S)

