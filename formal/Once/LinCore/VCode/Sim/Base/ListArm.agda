-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Base.ListArm — plan 0.159 arm 5 (list-map) B2(a): ★★ THE BASE RELATION'S STEP AT A LIST
-- WRITE'S CALL. A fold the list write takes (`Lower.listOn`, `Lowering.listArm?`: its block's function the written
-- list's loop) owes, per key, the core's run of the fold (`o-run`) and the machine's run of the call at any run's
-- value (`o-call`, its answer the walked cells at a placement of its own); the call then lands (`land-list`, by
-- `Sim.Base.Recursion.land-recL`). `ListOwes`: every list key of the universe owes it (`Shape.OwedArmLands`: proved
-- where the cover reads the key, else owed).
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

module Once.LinCore.VCode.Sim.Base.ListArm
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; Tm; LF∙; μt; lcata; owns)
open import Once.LinCore.Image.Machine fmt bw using (Codeᴵ; kfold; Key; BSig; bsig; compᴵ)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Image.Run fmt ans bw using (Ret; StepI)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; _∥_; Slots; Stk; _∷ˢ_; see)
open import Once.LinCore.Image.Universe fmt bw using (allK; univ; module In; module ProgramW)
open import Once.LinCore.Core.Values fmt bw using (MV)
open import Once.LinCore.Image.HoldsImage fmt ans bw using (InvI; InvH)
open import Once.LinCore.VCode.Sim.TopOperandOwned fmt ans bw using (Inj)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module Machine; module Step)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (listOn)
open import Once.LinCore.VCode.Arm.Recursion.Step fmt ans bw using (RecOutW; module RecOutW)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe.Base using (just)
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Base.Relation
import Once.LinCore.VCode.Sim.Base.Recursion
import Once.LinCore.VCode.Trace.Residue

module LA {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
          (Pv : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U)
  open In U using (CIn)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf using (VRelated; module VRelated; T₀; FrameKeep)
  open Once.LinCore.VCode.Sim.Base.Relation.BR fmt ans bw {FS} ds f ldConst fr wordOf using (BaseR; module L)
  open L Pv using (Land)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; module Mem)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; module VState; stepsS)
  open Once.LinCore.VCode.Sim.Base.Recursion.SR fmt ans bw {FS} ds f ldConst fr wordOf Pv using (land-recL)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr Pv using (Tr)

  -- ★ what a list write's key owes: the core's run of the fold, and the machine's run of the call at it
  record ListOwed {Γ′} (ds′ : Defs Γ′) {F E A} (pa : SrcPath) (alg : Tm Γ′ E (LF∙ F A) A) : Set where
    field
      o-run  : ∀ e v n → RecOutW ds′ pa owns alg e v n
      o-call : ∀ {Es S U′} {k : Codeᴵ (E ∷ Es ∣ A ∷ S) U′} {r : Ret U′ T₀} {es : Slots (E ∷ Es)} {v : MV (μt F)}
                 {os : Stk S} {n σ h}
             → (V : VRelated (compᴵ ds′ (lcata F {at = pa} owns alg) k) r (es ∥ v ∷ˢ os) n σ)
             → InvH (es ∥ (v ∷ˢ os)) r n h → Inj (VRelated.v-θ V) h
             → ∀ n″ → Σ ℕ λ N → Σ VState λ σ′ → stepsS Pv N σ ≡ σ′
                × Σ (VRelated k r (es ∥ RecOutW.w (o-run (see es) v n) ∷ˢ os) n″ σ′)
                    (λ W → ∀ {h″} → InvH (es ∥ (RecOutW.w (o-run (see es) v n) ∷ˢ os)) r n″ h″ → Inj (VRelated.v-θ W) h″)
                × LocState.ev-log (Mem.loc (VState.vmem σ′)) ≡ LocState.ev-log (Mem.loc (VState.vmem σ))
                × FrameKeep σ σ′
                × Tr N σ

  -- ★ every list write's key of the universe owes it
  record ListOwes : Set₁ where
    field
      owes-l : ∀ {Γ′} {ds′ : Defs Γ′} {F E A} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ F A) A}
             → (bsig (just E) (μt F) A , kfold {at = pa} ds′ F alg) ∈ allK U
             → listOn (kfold {at = pa} ds′ F alg) ≡ true → ListOwed ds′ pa alg

  -- ★★ the call lands, at a fold with what it owes
  land-list : ∀ {Γ′} {ds′ : Defs Γ′} {F E A Es S U′} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ F A) A}
                {k : Codeᴵ (E ∷ Es ∣ A ∷ S) U′} {r : Ret U′ T₀}
                {es : Slots (E ∷ Es)} {v : MV (μt F)} {os : Stk S} {n σ h k₀}
                {sh′ U″} {c′ : Codeᴵ sh′ U″} {r′ : Ret U″ T₀} {m′ n′ t}
            → ListOwed ds′ pa alg
            → (st : StepI (compᴵ ds′ (lcata F {at = pa} owns alg) k) r (es ∥ v ∷ˢ os) n t c′ r′ m′ n′)
            → InvI (es ∥ v ∷ˢ os) r n h → CIn (compᴵ ds′ (lcata F {at = pa} owns alg) k)
            → BaseR (compᴵ ds′ (lcata F {at = pa} owns alg) k) r (es ∥ v ∷ˢ os) n σ k₀
            → Land st σ k₀
  land-list O st inv C b = land-recL st inv C b (ListOwed.o-run O _ _ _) (λ V iv ij → ListOwed.o-call O V iv ij)
