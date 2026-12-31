-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Step.InjCase — plan 0.159, ana Part B, B1 (G1): ★ AN INJECTION THEN A CASE, A STUTTER.
-- The lowering lowers `inl ⨾ case c₁ c₂` as `c₁` at the injection's own names (`Lower.lowSI`'s `iv-l`: no tag
-- written, no branch). The machine takes no step; the image takes the injection (a move: its trace mute) and, on the
-- path, the case's first step; the base at `c₁` is the point's own (the same names, the same code, the same blocks:
-- `lowC nm (inl ⨾ case c₁ c₂)` is `lowC nm c₁` by the view), its placement, frames and credit as they were.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ)
open import Data.Nat.Properties using (≤-refl)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.List.Properties using (++-identityʳ)
open import Data.List.Relation.Unary.All using (All)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState)

module Once.LinCore.VCode.Sim.Step.InjCase
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; _⊕t_; linl; linr)
open import Once.LinCore.Image.Machine fmt bw using (Codeᴵ; case; prim; _⨾_)
open import Once.LinCore.Image.Run fmt ans bw using (Ret; StepI)
open import Once.LinCore.Machine.OpStep fmt ans bw using (ioEvent)
open import Once.LinCore.Image.Simulation fmt ans bw using (done; _⟫_)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; _∥_; Slots; Stk; _∷ˢ_)
open import Once.LinCore.Core.Values fmt bw using (MV; mone; minl; minr)
open import Once.LinCore.Image.HoldsImage fmt ans bw using (InvI)
open import Once.LinCore.Events.Semantics fmt ans bw using (Run; gives; ios)
open import Once.LinCore.VCode.Sim.Base.Relation fmt ans bw using (Mute; mute-nio)
open import Once.LinCore.VCode.Syntax fmt using (VFun)
open import Once.LinCore.VCode.Lowering.PointLowering fmt bw using (module At; module Md)
open import Once.LinCore.Image.Universe fmt bw using (module ProgramW; univ)
open import Once.LinCore.VCode.Sim.PrimRunView fmt ans bw using (prun; inl-inv; inr-inv)
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Base.Relation
import Once.LinCore.VCode.Trace.Residue
import Once.IR.Semantics.Event

module IC {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (Pv : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf using (VRelated; module VRelated; T₀; vp-low; InK)
  open Once.LinCore.VCode.Sim.Base.Relation.BR fmt ans bw {FS} ds f ldConst fr wordOf using (BaseR; base; module BaseR; module L)
  open L Pv using (Land; land)
  open At U ncty using (vlow)
  open Md U ncty using (mK; mT₁; mT₂; mArm; isK)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr Pv using (tr-0)

  private
    -- a mute trace adds nothing to the log
    log-mute : ∀ (lg : List Once.IR.Semantics.Event.SigOpEvent) {t} → All Mute t → lg ≡ lg Data.List.Base.++ map ioEvent (ios t)
    log-mute lg mt = sym (trans (cong (λ z → lg Data.List.Base.++ map ioEvent z) (mute-nio mt)) (++-identityʳ lg))

  private
    injL-core : ∀ {Δ} {ds′ : Defs Δ} {Es A B S U′} {c₁ : Codeᴵ (Es ∣ A ∷ S) U′} {c₂ : Codeᴵ (Es ∣ B ∷ S) U′} {r : Ret U′ T₀}
                  {es : Slots Es} {os : Stk S} {a : MV A} {w : MV (A ⊕t B)} {n n′ t σ k₀}
              → (R : Run ds′ (linl {A = A} {B = B}) mone a n (gives w n′) t) → (w ≡ minl a) × (n′ ≡ n) × All Mute t
              → (b : BaseR (prim ds′ (linl {A = A} {B = B}) ⨾ case c₁ c₂) r (es ∥ a ∷ˢ os) n σ k₀) → InK (VRelated.v-pt (BaseR.rel b))
              → Land (StepI.i-prim {k = case c₁ c₂} {r = r} {es = es} {os = os} R) σ k₀
    injL-core {σ = σ} {k₀ = k₀} R (refl , refl , mt)
      (base record { v-θ = θ ; v-pt = vp-low ρ (vlow nm (ei , (e₁ , e₂)) kk@(mK _ _) ok σL fi) ; v-here = H ; v-kr = kr ; v-run = ru }
            (_ , (h₁ , _)) inj hfr fok) isK =
      land 0 k₀ (StepI.i-case₁ ⟫ done) refl
           (base (record { v-θ = θ ; v-pt = vp-low ρ (vlow nm e₁ kk ok σL fi) ; v-here = H ; v-kr = kr ; v-run = ru })
                 h₁ inj hfr fok)
           refl (log-mute _ mt) ≤-refl (tr-0 {σ})
    injL-core R _ (base record { v-pt = vp-low ρ (vlow _ _ (mT₁ _ _ _ _ _) _ _ _) } _ _ _ _) ()
    injL-core R _ (base record { v-pt = vp-low ρ (vlow _ _ (mT₂ _ _ _) _ _ _) } _ _ _ _) ()
    injL-core R _ (base record { v-pt = vp-low ρ (vlow _ _ (mArm _ _ _ _ _ _ _) _ _ _) } _ _ _ _) ()

    injR-core : ∀ {Δ} {ds′ : Defs Δ} {Es A B S U′} {c₁ : Codeᴵ (Es ∣ A ∷ S) U′} {c₂ : Codeᴵ (Es ∣ B ∷ S) U′} {r : Ret U′ T₀}
                  {es : Slots Es} {os : Stk S} {b′ : MV B} {w : MV (A ⊕t B)} {n n′ t σ k₀}
              → (R : Run ds′ (linr {A = A} {B = B}) mone b′ n (gives w n′) t) → (w ≡ minr b′) × (n′ ≡ n) × All Mute t
              → (b : BaseR (prim ds′ (linr {A = A} {B = B}) ⨾ case c₁ c₂) r (es ∥ b′ ∷ˢ os) n σ k₀) → InK (VRelated.v-pt (BaseR.rel b))
              → Land (StepI.i-prim {k = case c₁ c₂} {r = r} {es = es} {os = os} R) σ k₀
    injR-core {σ = σ} {k₀ = k₀} R (refl , refl , mt)
      (base record { v-θ = θ ; v-pt = vp-low ρ (vlow nm (ei , (e₁ , e₂)) kk@(mK _ _) ok σL fi) ; v-here = H ; v-kr = kr ; v-run = ru }
            (_ , (_ , h₂)) inj hfr fok) isK =
      land 0 k₀ (StepI.i-case₂ ⟫ done) refl
           (base (record { v-θ = θ ; v-pt = vp-low ρ (vlow nm e₂ kk ok σL fi) ; v-here = H ; v-kr = kr ; v-run = ru })
                 h₂ inj hfr fok)
           refl (log-mute _ mt) ≤-refl (tr-0 {σ})
    injR-core R _ (base record { v-pt = vp-low ρ (vlow _ _ (mT₁ _ _ _ _ _) _ _ _) } _ _ _ _) ()
    injR-core R _ (base record { v-pt = vp-low ρ (vlow _ _ (mT₂ _ _ _) _ _ _) } _ _ _ _) ()
    injR-core R _ (base record { v-pt = vp-low ρ (vlow _ _ (mArm _ _ _ _ _ _ _) _ _ _) } _ _ _ _) ()

  -- ★ `inl` then a case: the machine still, the image's case on the path to the first arm
  land-injL : ∀ {Δ} {ds′ : Defs Δ} {Es A B S U′} {c₁ : Codeᴵ (Es ∣ A ∷ S) U′} {c₂ : Codeᴵ (Es ∣ B ∷ S) U′} {r : Ret U′ T₀}
                {es : Slots Es} {os : Stk S} {a : MV A} {w : MV (A ⊕t B)} {n n′ t σ h k₀}
            → (R : Run ds′ (linl {A = A} {B = B}) mone a n (gives w n′) t)
            → InvI (es ∥ a ∷ˢ os) r n h → (b : BaseR (prim ds′ (linl {A = A} {B = B}) ⨾ case c₁ c₂) r (es ∥ a ∷ˢ os) n σ k₀)
            → InK (VRelated.v-pt (BaseR.rel b))
            → Land (StepI.i-prim {k = case c₁ c₂} {r = r} {es = es} {os = os} R) σ k₀
  land-injL R inv b k = injL-core R (inl-inv (prun R)) b k

  -- ★ `inr` then a case: the second arm
  land-injR : ∀ {Δ} {ds′ : Defs Δ} {Es A B S U′} {c₁ : Codeᴵ (Es ∣ A ∷ S) U′} {c₂ : Codeᴵ (Es ∣ B ∷ S) U′} {r : Ret U′ T₀}
                {es : Slots Es} {os : Stk S} {b′ : MV B} {w : MV (A ⊕t B)} {n n′ t σ h k₀}
            → (R : Run ds′ (linr {A = A} {B = B}) mone b′ n (gives w n′) t)
            → InvI (es ∥ b′ ∷ˢ os) r n h → (b : BaseR (prim ds′ (linr {A = A} {B = B}) ⨾ case c₁ c₂) r (es ∥ b′ ∷ˢ os) n σ k₀)
            → InK (VRelated.v-pt (BaseR.rel b))
            → Land (StepI.i-prim {k = case c₁ c₂} {r = r} {es = es} {os = os} R) σ k₀
  land-injR R inv b k = injR-core R (inr-inv (prun R)) b k
