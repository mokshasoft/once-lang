-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Step.InjFuse — plan 0.159, ana Part B, B1 (G1): ★ A PRIM'S POINT, FUSED OR PLAIN. The
-- lowering reads a prim with what follows it (`Lower.lowSI` over `injV`): an injection then a case is the arm it picks
-- (`Step.InjCase`), an injection then a roll at a null-nil layout the node it picks (`Step.InjRoll`); anything else
-- is the prim lowered as itself, then the rest (`Relation.PlainP`, the prim's own landings). Decided here, from the
-- code alone, the way the lowering decides it.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ)
open import Data.Bool using (Bool; true; false)
open import Data.List using (List; _∷_)
open import Data.Product using (Σ; _×_; _,_)
open import Function.Base using (case_of_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst₂)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr)

module Once.LinCore.VCode.Sim.Step.InjFuse
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; LF; _⊕t_; linl; linr; μt; LF∙; lIn; Kone; _⊕f_)
open import Once.LinCore.Image.Machine fmt bw using (Codeᴵ; prim; _⨾_)
open import Once.LinCore.Image.Run fmt ans bw using (Ret; StepI)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; _∥_; Slots; Stk; _∷ˢ_)
open import Once.LinCore.Core.Values fmt bw using (MV; mone; wsz)
open import Once.LinCore.Image.HoldsImage fmt ans bw using (InvI)
open import Once.LinCore.Events.Semantics fmt ans bw using (Run; gives)
open import Once.LinCore.VCode.Syntax fmt using (VFun)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; muLay; MuLay; lay-null; lay-cell; _∥ₙ_)
open import Once.LinCore.VCode.Compile.NullKeys fmt bw using (null-inv)
open import Once.LinCore.VCode.Lowering.PointLowering fmt bw using (module At)
open import Once.LinCore.Image.Universe fmt bw using (module ProgramW; univ)
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Base.Relation
import Once.LinCore.VCode.Sim.Step.InjCase
import Once.LinCore.VCode.Sim.Step.InjRoll

module IF {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (Pv : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf using (VRelated; module VRelated; T₀; vp-low; PlainP)
  open Once.LinCore.VCode.Sim.Base.Relation.BR fmt ans bw {FS} ds f ldConst fr wordOf using (BaseR; base; module BaseR; module L)
  open L Pv using (Land)
  open At U ncty using (vlow)
  open Lowering U ncty using (InjV; iv-l; iv-r; iv-in; iv-o; injV; InjS; is-l; is-r; RollV; rv-in; rv-o; rollV; rollAt; rollPick)
  open Once.LinCore.VCode.Sim.Step.InjCase.IC fmt ans bw {FS} ds f ldConst fr wordOf Pv using (land-injL; land-injR)
  open Once.LinCore.VCode.Sim.Step.InjRoll.IR fmt ans bw {FS} ds f ldConst fr wordOf Pv using (land-rollN; land-rollC)

  -- ★ a roll's lowering, from the term alone: anything but a null-nil roll is lowered as it would be without the
  -- injection (`gen`); a null-nil roll is `lIn` at `Kone ⊕f G` (its type's equations, so a caller matching on them
  -- learns the injection's sides)
  data RollD {Γ′ X Y} (t : LTm Γ′ X Y) : Set where
    rd-gen  : (∀ s ns kr gen σ → rollAt t (rollV t) s ns kr gen σ ≡ gen σ) → RollD t
    rd-null : ∀ G (eX : X ≡ (One ⊕t LF∙ G (μt (Kone ⊕f G)))) (eY : Y ≡ μt (Kone ⊕f G))
            → subst₂ (LTm Γ′) eX eY t ≡ lIn {F = Kone ⊕f G} → RollD t

  private
    rollD-lay : ∀ {Γ′} F (l : MuLay) → muLay F ≡ l → rollV {Γ′} (lIn {F = F}) ≡ rv-in → RollD {Γ′} (lIn {F = F})
    rollD-lay F lay-cell eL e = rd-gen (λ s ns kr gen σ → cong (λ l → rollPick l (wsz (LF∙ F (μt F))) s ns kr gen σ) eL)
    rollD-lay F lay-null eL e = case null-inv F eL of λ where
      (G , refl) → rd-null G refl refl refl

    rollD-v : ∀ {Γ′ X Y} (t : LTm Γ′ X Y) (v : RollV t) → rollV t ≡ v → RollD t
    rollD-v t rv-o e = rd-gen (λ s ns kr gen σ → cong (λ v → rollAt t v s ns kr gen σ) e)
    rollD-v (lIn {F = F}) rv-in e = rollD-lay F (muLay F) refl e

  rollD : ∀ {Γ′ X Y} (t : LTm Γ′ X Y) → RollD t
  rollD t = rollD-v t (rollV t) refl

  private
    -- `inl` then `prim t`: a null-nil roll the null node, else plain
    fuse-l : ∀ {Δ Δ′} {ds′ : Defs Δ} {ds″ : Defs Δ′} {Es A B C S U′} {t : LTm Δ′ (A ⊕t B) C} {c : Codeᴵ (Es ∣ C ∷ S) U′}
               {r : Ret U′ T₀} {es : Slots Es} {v : MV A} {w : MV (A ⊕t B)} {os : Stk S} {n n′ tr σ h k₀}
           → RollD t → (R : Run ds′ (linl {A = A} {B = B}) mone v n (gives w n′) tr) → InvI (es ∥ v ∷ˢ os) r n h
           → (b : BaseR (prim ds′ (linl {A = A} {B = B}) ⨾ prim ds″ t ⨾ c) r (es ∥ v ∷ˢ os) n σ k₀)
           → (PlainP (VRelated.v-pt (BaseR.rel b)) → Land (StepI.i-prim {k = prim ds″ t ⨾ c} {r = r} {es = es} {os = os} R) σ k₀)
           → Land (StepI.i-prim {k = prim ds″ t ⨾ c} {r = r} {es = es} {os = os} R) σ k₀
    fuse-l (rd-gen q) R inv b@(base record { v-pt = vp-low ρ (vlow nm (ei , (et , ec)) kk kg σL fi) } _ _ _ _) cont =
      cont (q false _ _ _ σL)
    fuse-l {v = mone} (rd-null G refl refl refl) R inv b cont = land-rollN R inv b

    -- `inr` then `prim t`: a null-nil roll a cell of the payload, else plain
    fuse-r : ∀ {Δ Δ′} {ds′ : Defs Δ} {ds″ : Defs Δ′} {Es A B C S U′} {t : LTm Δ′ (A ⊕t B) C} {c : Codeᴵ (Es ∣ C ∷ S) U′}
               {r : Ret U′ T₀} {es : Slots Es} {v : MV B} {w : MV (A ⊕t B)} {os : Stk S} {n n′ tr σ h k₀}
           → RollD t → (R : Run ds′ (linr {A = A} {B = B}) mone v n (gives w n′) tr) → InvI (es ∥ v ∷ˢ os) r n h
           → (b : BaseR (prim ds′ (linr {A = A} {B = B}) ⨾ prim ds″ t ⨾ c) r (es ∥ v ∷ˢ os) n σ k₀)
           → (PlainP (VRelated.v-pt (BaseR.rel b)) → Land (StepI.i-prim {k = prim ds″ t ⨾ c} {r = r} {es = es} {os = os} R) σ k₀)
           → Land (StepI.i-prim {k = prim ds″ t ⨾ c} {r = r} {es = es} {os = os} R) σ k₀
    fuse-r (rd-gen q) R inv b@(base record { v-pt = vp-low ρ (vlow nm (ei , (et , ec)) kk kg σL fi) } _ _ _ _) cont =
      cont (q true _ _ _ σL)
    fuse-r (rd-null G refl refl refl) R inv b cont = land-rollC R inv b

    fuse : ∀ {Δ} {ds′ : Defs Δ} {Es A B S U′} {g : LTm Δ A B} {k : Codeᴵ (Es ∣ B ∷ S) U′} {r : Ret U′ T₀}
             {es : Slots Es} {v : MV A} {w : MV B} {os : Stk S} {n n′ tr σ h k₀}
         → (iv : InjV (prim ds′ g) k) → injV (prim ds′ g) k ≡ iv
         → (R : Run ds′ g mone v n (gives w n′) tr) → InvI (es ∥ v ∷ˢ os) r n h
         → (b : BaseR (prim ds′ g ⨾ k) r (es ∥ v ∷ˢ os) n σ k₀)
         → (PlainP (VRelated.v-pt (BaseR.rel b)) → Land (StepI.i-prim {k = k} {r = r} {es = es} {os = os} R) σ k₀)
         → Land (StepI.i-prim {k = k} {r = r} {es = es} {os = os} R) σ k₀
    fuse {ds′ = ds′} {g = g} {k = k} iv-o e R inv b@(base record { v-pt = vp-low ρ (vlow nm (ei , ec) kk kg σL fi) } _ _ _ _) cont =
      cont (cong (λ x → Lowering.lowSI U ncty nm (prim ds′ g) k ei ec kk σL x) e)
    fuse iv-l               e R inv b cont = land-injL R inv b
    fuse iv-r               e R inv b cont = land-injR R inv b
    fuse (iv-in {t = t} is-l) e R inv b cont = fuse-l (rollD t) R inv b cont
    fuse (iv-in {t = t} is-r) e R inv b cont = fuse-r (rollD t) R inv b cont

  -- ★ a prim's step: fused (G1) or, plain, the prim's own landing
  land-fuse : ∀ {Δ} {ds′ : Defs Δ} {Es A B S U′} {g : LTm Δ A B} {k : Codeᴵ (Es ∣ B ∷ S) U′} {r : Ret U′ T₀}
                {es : Slots Es} {v : MV A} {w : MV B} {os : Stk S} {n n′ tr σ h k₀}
            → (R : Run ds′ g mone v n (gives w n′) tr) → InvI (es ∥ v ∷ˢ os) r n h
            → (b : BaseR (prim ds′ g ⨾ k) r (es ∥ v ∷ˢ os) n σ k₀)
            → (PlainP (VRelated.v-pt (BaseR.rel b)) → Land (StepI.i-prim {k = k} {r = r} {es = es} {os = os} R) σ k₀)
            → Land (StepI.i-prim {k = k} {r = r} {es = es} {os = os} R) σ k₀
  land-fuse {ds′ = ds′} {g = g} {k = k} R inv b cont = fuse (injV (prim ds′ g) k) refl R inv b cont
