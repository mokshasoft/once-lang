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
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst; subst₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit using (⊤; tt)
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
open import Once.LinCore.VCode.Compile.While fmt bw using (finS)
open import Once.LinCore.VCode.Lowering.PointLowering fmt bw using (module At; module Md; module Fu)
open import Once.LinCore.Image.Universe fmt bw using (module ProgramW; univ)
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Base.Relation
import Once.LinCore.VCode.Sim.Step.InjCase
import Once.LinCore.VCode.Sim.Step.InjRoll

module IF {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (Pv : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf using (VRelated; module VRelated; T₀; vp-low; vp-disp; vp-halt; VPnt; PlainP; InK)
  open Once.LinCore.VCode.Sim.Base.Relation.BR fmt ans bw {FS} ds f ldConst fr wordOf using (BaseR; base; module BaseR; module L)
  open L Pv using (Land)
  open At U ncty using (vlow)
  open Md U ncty using (Mode; mK; mT₁; mT₂; mArm; isK; armPlain; notIn)
  open Fu U ncty using (unfused; genRoll; cellLay)
  open Lowering U ncty using (InjV; iv-l; iv-r; iv-in; iv-o; injV; InjS; is-l; is-r; RollV; rv-in; rv-o; rollV; rollAt; rollPick)
  open Once.LinCore.VCode.Sim.Step.InjCase.IC fmt ans bw {FS} ds f ldConst fr wordOf Pv using (land-injL; land-injR)
  open Once.LinCore.VCode.Sim.Step.InjRoll.IR fmt ans bw {FS} ds f ldConst fr wordOf Pv using (IsR; InR; land-rollN; land-rollC)

  -- ★ a roll's lowering, from the term alone: anything but a null-nil roll is lowered as it would be without the
  -- injection (`Fu.genRoll`); a null-nil roll is `lIn` at `Kone ⊕f G` (its type's equations, so a caller matching on
  -- them learns the injection's sides)
  data RollD {Γ′ X Y} (t : LTm Γ′ X Y) : Set where
    rd-gen  : genRoll (rollV t) ≡ true → RollD t
    rd-null : ∀ G (eX : X ≡ (One ⊕t LF∙ G (μt (Kone ⊕f G)))) (eY : Y ≡ μt (Kone ⊕f G))
            → subst₂ (LTm Γ′) eX eY t ≡ lIn {F = Kone ⊕f G} → RollD t

  private
    rollD-lay : ∀ {Γ′} F (l : MuLay) → muLay F ≡ l → rollV {Γ′} (lIn {F = F}) ≡ rv-in → RollD {Γ′} (lIn {F = F})
    rollD-lay F lay-cell eL e = rd-gen (subst (λ l → cellLay l ≡ true) (sym eL) refl)
    rollD-lay F lay-null eL e = case null-inv F eL of λ where
      (G , refl) → rd-null G refl refl refl

    rollD-v : ∀ {Γ′ X Y} (t : LTm Γ′ X Y) (v : RollV t) → rollV t ≡ v → RollD t
    rollD-v t rv-o e = rd-gen (subst (λ v → genRoll v ≡ true) (sym e) refl)
    rollD-v (lIn {F = F}) rv-in e = rollD-lay F (muLay F) refl e

  rollD : ∀ {Γ′ X Y} (t : LTm Γ′ X Y) → RollD t
  rollD t = rollD-v t (rollV t) refl

  private
    bsplitT : ∀ {ℓ} {P : Set ℓ} (b : Bool) → (b ≡ true → P) → (b ≡ false → P) → P
    bsplitT true  t f = t refl
    bsplitT false t f = f refl

    t≢f : true ≡ false → ⊥
    t≢f ()

    -- `inl` then `prim t`, fused: a null-nil roll, the null node (any other roll is lowered as itself)
    fuse-l : ∀ {Δ Δ′} {ds′ : Defs Δ} {ds″ : Defs Δ′} {Es A B C S U′} {t : LTm Δ′ (A ⊕t B) C} {c : Codeᴵ (Es ∣ C ∷ S) U′}
               {r : Ret U′ T₀} {es : Slots Es} {v : MV A} {w : MV (A ⊕t B)} {os : Stk S} {n n′ tr σ h k₀}
           → RollD t → genRoll (rollV t) ≡ false → (R : Run ds′ (linl {A = A} {B = B}) mone v n (gives w n′) tr) → InvI (es ∥ v ∷ˢ os) r n h
           → (b : BaseR (prim ds′ (linl {A = A} {B = B}) ⨾ prim ds″ t ⨾ c) r (es ∥ v ∷ˢ os) n σ k₀) → InR (VRelated.v-pt (BaseR.rel b))
           → Land (StepI.i-prim {k = prim ds″ t ⨾ c} {r = r} {es = es} {os = os} R) σ k₀
    fuse-l (rd-gen g) uf R inv b kin = ⊥-elim (t≢f (trans (sym g) uf))
    fuse-l {v = mone} (rd-null G refl refl refl) uf R inv b kin = land-rollN R inv b kin

    -- `inr` then `prim t`, fused: a null-nil roll, a cell of the payload
    fuse-r : ∀ {Δ Δ′} {ds′ : Defs Δ} {ds″ : Defs Δ′} {Es A B C S U′} {t : LTm Δ′ (A ⊕t B) C} {c : Codeᴵ (Es ∣ C ∷ S) U′}
               {r : Ret U′ T₀} {es : Slots Es} {v : MV B} {w : MV (A ⊕t B)} {os : Stk S} {n n′ tr σ h k₀}
           → RollD t → genRoll (rollV t) ≡ false → (R : Run ds′ (linr {A = A} {B = B}) mone v n (gives w n′) tr) → InvI (es ∥ v ∷ˢ os) r n h
           → (b : BaseR (prim ds′ (linr {A = A} {B = B}) ⨾ prim ds″ t ⨾ c) r (es ∥ v ∷ˢ os) n σ k₀) → InR (VRelated.v-pt (BaseR.rel b))
           → Land (StepI.i-prim {k = prim ds″ t ⨾ c} {r = r} {es = es} {os = os} R) σ k₀
    fuse-r (rd-gen g) uf R inv b kin = ⊥-elim (t≢f (trans (sym g) uf))
    fuse-r (rd-null G refl refl refl) uf R inv b kin = land-rollC R inv b kin

    -- the function's walk rolls
    k→r : ∀ {sh T} {c : Codeᴵ sh T} (p : VPnt c) → InK p → InR p
    k→r (vp-low ρ (vlow _ _ (mK _ _) _ _ _)) _ = tt
    k→r (vp-low ρ (vlow _ _ (mT₁ _ _ _ _ _) _ _ _)) ()
    k→r (vp-low ρ (vlow _ _ (mT₂ _ _ _) _ _ _)) ()
    k→r (vp-low ρ (vlow _ _ (mArm _ _ _ _ _ _ _) _ _ _)) ()
    k→r (vp-disp _ _ _ _) ()
    k→r vp-halt ()

    -- in the function's walk, not lowered as itself: an injection then a case, or then a null-nil roll
    fuseK : ∀ {Δ} {ds′ : Defs Δ} {Es A B S U′} {g : LTm Δ A B} {k : Codeᴵ (Es ∣ B ∷ S) U′} {r : Ret U′ T₀}
              {es : Slots Es} {v : MV A} {w : MV B} {os : Stk S} {n n′ tr σ h k₀}
          → (iv : InjV (prim ds′ g) k) → unfused iv ≡ false
          → (R : Run ds′ g mone v n (gives w n′) tr) → InvI (es ∥ v ∷ˢ os) r n h
          → (b : BaseR (prim ds′ g ⨾ k) r (es ∥ v ∷ˢ os) n σ k₀) → InK (VRelated.v-pt (BaseR.rel b))
          → Land (StepI.i-prim {k = k} {r = r} {es = es} {os = os} R) σ k₀
    fuseK iv-o                 () R inv b kin
    fuseK iv-l                 uf R inv b kin = land-injL R inv b kin
    fuseK iv-r                 uf R inv b kin = land-injR R inv b kin
    fuseK (iv-in {t = t} is-l) uf R inv b kin = fuse-l (rollD t) uf R inv b (k→r (VRelated.v-pt (BaseR.rel b)) kin)
    fuseK (iv-in {t = t} is-r) uf R inv b kin = fuse-r (rollD t) uf R inv b (k→r (VRelated.v-pt (BaseR.rel b)) kin)

  -- a point in an arm of a while's round
  IsA : ∀ {T} → Mode T → Set
  IsA (mK _ _)              = ⊥
  IsA (mT₁ _ _ _ _ _)       = ⊥
  IsA (mT₂ _ _ _)             = ⊥
  IsA (mArm _ _ _ _ _ _ _)  = ⊤

  InA : ∀ {sh T} {c : Codeᴵ sh T} → VPnt c → Set
  InA (vp-low ρ L) = IsA (At.VLow.m L)
  InA (vp-disp ρ L pl nT) = ⊥
  InA vp-halt = ⊥

  private
    a→r : ∀ {sh T} {c : Codeᴵ sh T} (p : VPnt c) → InA p → InR p
    a→r (vp-low ρ (vlow _ _ (mArm _ _ _ _ _ _ _) _ _ _)) _ = tt
    a→r (vp-low ρ (vlow _ _ (mT₁ _ _ _ _ _) _ _ _)) ()
    a→r (vp-low ρ (vlow _ _ (mT₂ _ _ _) _ _ _)) ()
    a→r (vp-low ρ (vlow _ _ (mK _ _) _ _ _)) ()
    a→r (vp-disp _ _ _ _) ()
    a→r vp-halt ()

  -- ★ (B3) in a while's arm, an injection rolled into a null-nil node (`Lower.lowArmJ`): the node it picks
  land-armRoll : ∀ {Δ} {ds′ : Defs Δ} {Es A B S U′} {g : LTm Δ A B} {k : Codeᴵ (Es ∣ B ∷ S) U′} {r : Ret U′ T₀}
                   {es : Slots Es} {v : MV A} {w : MV B} {os : Stk S} {n n′ tr σ h k₀}
               → (iv : InjV (prim ds′ g) k) → notIn iv ≡ false
               → (R : Run ds′ g mone v n (gives w n′) tr) → InvI (es ∥ v ∷ˢ os) r n h
               → (b : BaseR (prim ds′ g ⨾ k) r (es ∥ v ∷ˢ os) n σ k₀) → InA (VRelated.v-pt (BaseR.rel b))
               → Land (StepI.i-prim {k = k} {r = r} {es = es} {os = os} R) σ k₀
  land-armRoll iv-o                 () R inv b ia
  land-armRoll iv-l                 () R inv b ia
  land-armRoll iv-r                 () R inv b ia
  land-armRoll (iv-in {t = t} is-l) ni R inv b ia = fuse-l (rollD t) ni R inv b (a→r (VRelated.v-pt (BaseR.rel b)) ia)
  land-armRoll (iv-in {t = t} is-r) ni R inv b ia = fuse-r (rollD t) ni R inv b (a→r (VRelated.v-pt (BaseR.rel b)) ia)

  -- ★ a prim's step: plain (the prim's own landing), or fused as its walk lowers it (`Md.plainB`); (plan 0.159, ana
  -- Part B, B3) in a while's arm, not lowered as itself — the arm's last injection (then only pops: the exit `x`, or
  -- the next round's `movesT`), or an injection rolled into a node (`Lower.lowArmJ`) — given back to the caller
  -- (`arm`): the next round's lands in its test, owing (`Base.Assembly`)
  land-fuse : ∀ {Δ} {ds′ : Defs Δ} {Es A B S U′} {g : LTm Δ A B} {k : Codeᴵ (Es ∣ B ∷ S) U′} {r : Ret U′ T₀}
                {es : Slots Es} {v : MV A} {w : MV B} {os : Stk S} {n n′ tr σ h k₀} {ℓ} {X : Set ℓ}
            → (R : Run ds′ g mone v n (gives w n′) tr) → InvI (es ∥ v ∷ˢ os) r n h
            → (b : BaseR (prim ds′ g ⨾ k) r (es ∥ v ∷ˢ os) n σ k₀)
            → (Land (StepI.i-prim {k = k} {r = r} {es = es} {os = os} R) σ k₀ → X)
            → (PlainP (VRelated.v-pt (BaseR.rel b)) → X)
            → (InA (VRelated.v-pt (BaseR.rel b)) → armPlain (prim ds′ g) k (finS (prim ds′ g)) ≡ false → X)
            → X
  land-fuse {ds′ = ds′} {g = g} {k = k} R inv b@(base record { v-pt = vp-low ρ (vlow nm (ei , ec) (mK κ kg) ok σL fi) } _ _ _ _) toX cont arm =
    bsplitT (unfused (injV (prim ds′ g) k)) cont (λ uf → toX (fuseK (injV (prim ds′ g) k) uf R inv b isK))
  -- a while's round: every instruction lowered as itself
  land-fuse R inv b@(base record { v-pt = vp-low ρ (vlow nm (ei , ec) (mT₁ _ _ _ _ _) ok σL fi) } _ _ _ _) toX cont arm = cont refl
  land-fuse R inv b@(base record { v-pt = vp-low ρ (vlow nm (ei , ec) (mT₂ _ _ _) ok σL fi) } _ _ _ _) toX cont arm = cont refl
  land-fuse {ds′ = ds′} {g = g} {k = k} R inv b@(base record { v-pt = vp-low ρ (vlow nm (ei , ec) (mArm _ _ _ _ _ _ _) ok σL fi) } _ _ _ _) toX cont arm =
    bsplitT (armPlain (prim ds′ g) k (finS (prim ds′ g))) cont (arm tt)
