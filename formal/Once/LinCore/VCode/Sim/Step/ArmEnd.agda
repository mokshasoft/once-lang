-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Step.ArmEnd — plan 0.159, ana Part B, B3: ★ A WHILE'S ARM ENDS, by its code: the last `inl` then
-- only pops (`Step.ArmExit`), the last `inr` (`Step.ArmNext`), or an injection rolled (`Step.InjFuse`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc)
import Data.Nat
open import Data.Bool using (Bool; true; false)
open import Data.List using (List; _∷_)
open import Data.List.Relation.Unary.All using (All; _∷_)
import Data.List.Relation.Unary.All
open import Data.Product using (_,_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr)

module Once.LinCore.VCode.Sim.Step.ArmEnd
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (_⊕t_; One; Defs; LTm; linl; linr)
open import Once.LinCore.Image.Machine fmt bw using (Codeᴵ; _⨾_; prim)
open import Once.LinCore.Image.Run fmt ans bw using (Ret; StepI)
open import Once.LinCore.Image.Configurations fmt bw using (Slots; Stk; _∥_; _∣_; _∷ˢ_)
open import Once.LinCore.Image.HoldsImage fmt ans bw using (InvI; module InvI)
open import Once.LinCore.Core.Values fmt bw using (MV; mone)
open import Once.LinCore.Events.Semantics fmt ans bw using (Run; gives)
open import Once.LinCore.VCode.Lowering.PointLowering fmt bw using (module Md)
open import Once.LinCore.VCode.Compile.While fmt bw using (PopsV; pv; pvn; popsV; popsOK; FinS; fin-l; fin-r; fin-o; finS)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.Image.Universe fmt bw using (module ProgramW; univ)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module Step; module Machine)
import Once.LinCore.VCode.Compile.While
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Base.Relation
import Once.LinCore.VCode.Sim.Step.InjFuse
open import Once.LinCore.VCode.Sim.Step.ArmPops fmt ans bw using (bsplitT)
import Once.LinCore.VCode.Sim.Step.ArmExit
import Once.LinCore.VCode.Sim.Step.ArmNext

module AE {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (P : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Lowering U ncty using (isPops; injV)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf
    using (VRelated; module VRelated; T₀; InT)
  open Once.LinCore.VCode.Sim.Base.Relation.BR fmt ans bw {FS} ds f ldConst fr wordOf using (BaseR; module BaseR; module L)
  open L P using (Land; module Land)
  open Md U ncty using (armPlain)
  open Once.LinCore.VCode.Sim.Step.InjFuse.IF fmt ans bw {FS} ds f ldConst fr wordOf P using (InA; land-armRoll)
  open Once.LinCore.VCode.Sim.Step.ArmExit.AE fmt ans bw {FS} ds f ldConst fr wordOf P using (arm-exit)
  open Once.LinCore.VCode.Sim.Step.ArmNext.AE fmt ans bw {FS} ds f ldConst fr wordOf P using (arm-next)

  ------------------------------------------------------------------------
  -- 5. ★ AN ARM'S END, BY ITS CODE (`Md.armPlain` false): the last `inl` then only pops (§3), the last `inr`
  -- (§4, `toT`), or an injection rolled into a null-nil node (`Step.InjFuse.land-armRoll`)
  ------------------------------------------------------------------------

  private
    endP : ∀ {Δ} {ds′ : Defs Δ} {Es A B S U′} {k : Codeᴵ (Es ∣ (B ⊕t A) ∷ S) U′} {r : Ret U′ T₀} {es : Slots Es} {a : MV B}
             {w : MV (B ⊕t A)} {os : Stk S} {n n′ t σ h k₀} {ℓ} {X : Set ℓ}
         → (v : PopsV k) → popsOK v ≡ true
         → (R : Run ds′ (linl {A = B} {B = A}) mone a n (gives w n′) t) → InvI (es ∥ a ∷ˢ os) r n h
         → (b : BaseR (prim ds′ (linl {A = B} {B = A}) ⨾ k) r (es ∥ a ∷ˢ os) n σ k₀) → InA (VRelated.v-pt (BaseR.rel b))
         → (Land (StepI.i-prim {k = k} {r = r} {es = es} {os = os} R) σ k₀ → X) → X
    endP (pv q) e R inv b ia toL = arm-exit q R inv b ia toL
    endP pvn    () R inv b ia toL

    endN : ∀ {Δ} {ds′ : Defs Δ} {Es A B S U′} {k : Codeᴵ (Es ∣ (B ⊕t A) ∷ S) U′} {r : Ret U′ T₀} {es : Slots Es} {a : MV A}
             {w : MV (B ⊕t A)} {os : Stk S} {n n′ t σ h k₀} {ℓ} {X : Set ℓ}
         → (v : PopsV k) → popsOK v ≡ true
         → (R : Run ds′ (linr {A = B} {B = A}) mone a n (gives w n′) t) → InvI (es ∥ a ∷ˢ os) r n h
         → (b : BaseR (prim ds′ (linr {A = B} {B = A}) ⨾ k) r (es ∥ a ∷ˢ os) n σ k₀) → InA (VRelated.v-pt (BaseR.rel b))
         → ((La : Land (StepI.i-prim {k = k} {r = r} {es = es} {os = os} R) σ (suc k₀)) → InT (VRelated.v-pt (BaseR.rel (Land.base′ La))) → X) → X
    endN (pv q) e R inv b ia toT = arm-next q R inv b ia toT
    endN pvn    () R inv b ia toT

    -- not only pops after it: rolled
    rolled : ∀ p {q} → p ≡ false → (Data.Bool.not p Data.Bool.∧ q) ≡ false → q ≡ false
    rolled false refl e = e

    endF : ∀ {Δ} {ds′ : Defs Δ} {Es A B S U′} {g : LTm Δ A B} {k : Codeᴵ (Es ∣ B ∷ S) U′} {r : Ret U′ T₀} {es : Slots Es} {v : MV A}
             {w : MV B} {os : Stk S} {n n′ t σ h k₀} {ℓ} {X : Set ℓ}
         → (fs : FinS (prim ds′ g)) → armPlain (prim ds′ g) k fs ≡ false
         → (R : Run ds′ g mone v n (gives w n′) t) → InvI (es ∥ v ∷ˢ os) r n h
         → (b : BaseR (prim ds′ g ⨾ k) r (es ∥ v ∷ˢ os) n σ k₀) → InA (VRelated.v-pt (BaseR.rel b))
         → (Land (StepI.i-prim {k = k} {r = r} {es = es} {os = os} R) σ k₀ → X)
         → ((La : Land (StepI.i-prim {k = k} {r = r} {es = es} {os = os} R) σ (suc k₀)) → InT (VRelated.v-pt (BaseR.rel (Land.base′ La))) → X) → X
    endF {k = k} fin-l ap R inv b ia toL toT = bsplitT (isPops k) (λ e → endP (popsV k) e R inv b ia toL) (λ np → toL (land-armRoll (injV _ k) (rolled (isPops k) np ap) R inv b ia))
    endF {k = k} fin-r ap R inv b ia toL toT = bsplitT (isPops k) (λ e → endN (popsV k) e R inv b ia toT) (λ np → toL (land-armRoll (injV _ k) (rolled (isPops k) np ap) R inv b ia))
    endF fin-o () R inv b ia toL toT

  arm-end : ∀ {Δ} {ds′ : Defs Δ} {Es A B S U′} {g : LTm Δ A B} {k : Codeᴵ (Es ∣ B ∷ S) U′} {r : Ret U′ T₀} {es : Slots Es} {v : MV A}
              {w : MV B} {os : Stk S} {n n′ t σ h k₀} {ℓ} {X : Set ℓ}
          → (R : Run ds′ g mone v n (gives w n′) t) → InvI (es ∥ v ∷ˢ os) r n h
          → (b : BaseR (prim ds′ g ⨾ k) r (es ∥ v ∷ˢ os) n σ k₀) → InA (VRelated.v-pt (BaseR.rel b))
          → armPlain (prim ds′ g) k (finS (prim ds′ g)) ≡ false
          → (Land (StepI.i-prim {k = k} {r = r} {es = es} {os = os} R) σ k₀ → X)
         → ((La : Land (StepI.i-prim {k = k} {r = r} {es = es} {os = os} R) σ (suc k₀)) → InT (VRelated.v-pt (BaseR.rel (Land.base′ La))) → X) → X
  arm-end {ds′ = ds′} {g = g} R inv b ia ap toL toT = endF (finS (prim ds′ g)) ap R inv b ia toL toT
