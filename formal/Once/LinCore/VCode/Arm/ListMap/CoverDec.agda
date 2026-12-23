-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.ListMap.CoverDec — plan 0.159 arm 5 (list-map) B2(d): ★ THE MAP'S COVER, DECIDED AT A KEY, as
-- the root narrows by it (`Shape.OwedArmLands.list-owed`) and the decided-check reports it (`Passes.Decided`): the key
-- a list of words into a list of words (`ListView`), its algebra read by the cover (`Arm.ListMap.Cover.CM.covM?`), `h`'s
-- code plain (`Arm.Recursion.Expr.PL.plainE`: the step's run, `Arm.ListMap.StepRun.MS.Word`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _,_; proj₂)
open import Data.Bool.Base using (Bool; true; false; _∧_; if_then_else_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (AbstractInstr)
open import Once.LinCore.Core.FlatTypes using (Base; Lit)

module Once.LinCore.VCode.Arm.ListMap.CoverDec (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF; LTy; LF∙; μt; Kone; Kb; Idf; _⊕f_; _⊗f_; _⊗t_; shapeF)
open import Once.LinCore.Image.Universe fmt bw using (Univ; module Univ; cty; allK)
open import Once.LinCore.Image.Machine fmt bw using (Key; kfold; kbfold)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (listOn)
open import Once.LinCore.VCode.Arm.ListMap.Cover fmt bw using (module MapRead)
import Once.LinCore.VCode.Arm.ListMap.Cover
import Once.LinCore.VCode.Arm.ListMap.CoverB
import Once.LinCore.VCode.Arm.Recursion.Expr

-- a list of words into a list of words, or another fold
data ListView : LF → LTy → Set where
  isMap : ∀ b₁ b₂ → ListView (Kone ⊕f (Kb b₁ ⊗f Idf)) (μt (Kone ⊕f (Kb b₂ ⊗f Idf)))
  other : ∀ {F A} → ListView F A

listView : ∀ F A → ListView F A
listView (Kone ⊕f (Kb b₁ ⊗f Idf)) (μt (Kone ⊕f (Kb b₂ ⊗f Idf))) = isMap b₁ b₂
{-# CATCHALL #-}
listView F A = other

module CD {FS : FrameSemantics} (ldConst : ∀ {b} → Lit b → AbstractInstr)
          (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) where
  open Once.LinCore.VCode.Arm.ListMap.Cover.CM fmt bw U ncty using (CovM; module CovM; covM?)
  open Once.LinCore.VCode.Arm.ListMap.CoverB.CMB fmt bw U ncty using (CovMB; module CovMB; covMB?)
  open Once.LinCore.VCode.Arm.Recursion.Expr.PL fmt ans bw {FS} ldConst using (plainE)

  covOf : ∀ {Γ′} {ds′ : Defs Γ′} {E b₁ b₂} {alg : Tm Γ′ E (LF∙ (Kone ⊕f (Kb b₁ ⊗f Idf)) (μt (Kone ⊕f (Kb b₂ ⊗f Idf)))) (μt (Kone ⊕f (Kb b₂ ⊗f Idf)))}
        → Maybe (CovM ds′ alg) → Bool
  covOf (just C) = plainE (MapRead.h (CovM.R C))
  covOf nothing  = false

  covV : ∀ {Γ′} (ds′ : Defs Γ′) {F A E} → ListView F A → Tm Γ′ E (LF∙ F A) A → Bool
  covV ds′ (isMap b₁ b₂) alg = covOf (covM? ds′ alg)
  covV ds′ other         alg = false

  -- ★ the cover reads the key
  listCov : ∀ {Γ′} (ds′ : Defs Γ′) (F : LF) (A : LTy) {E} (alg : Tm Γ′ E (LF∙ F A) A) → Bool
  listCov ds′ F A alg = covV ds′ (listView F A) alg

  -- (plan 0.159 arm 6) …and at a lent fold: the lent map's cover (`Arm.ListMap.CoverB.CMB.covMB?`)
  covOfB : ∀ {Γ′} {ds′ : Defs Γ′} {E b₁ b₂}
             {alg : Tm Γ′ (LF∙ (Kone ⊕f (Kb b₁ ⊗f Idf)) (μt (Kone ⊕f (Kb b₁ ⊗f Idf))) ⊗t E) (LF∙ (Kone ⊕f (Kb b₁ ⊗f Idf)) (μt (Kone ⊕f (Kb b₂ ⊗f Idf)))) (μt (Kone ⊕f (Kb b₂ ⊗f Idf)))}
         → Maybe (CovMB ds′ alg) → Bool
  covOfB (just C) = plainE (MapRead.h (CovMB.R C))
  covOfB nothing  = false

  covVB : ∀ {Γ′} (ds′ : Defs Γ′) {F A E} → ListView F A → Tm Γ′ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A → Bool
  covVB ds′ (isMap b₁ b₂) alg = covOfB (covMB? ds′ alg)
  covVB ds′ other         alg = false

  listCovB : ∀ {Γ′} (ds′ : Defs Γ′) (F : LF) (A : LTy) {E} (alg : Tm Γ′ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A) → Bool
  listCovB ds′ F A alg = covVB ds′ (listView F A) alg

  -- ★ every list write's key of the universe read by the cover (what the decided-check reports)
  keyCov : ∀ {σ} → Key σ → Bool
  keyCov κ@(kfold ds′ F {A = A} alg) = if listOn κ then listCov ds′ F A alg else true
  keyCov κ@(kbfold ds′ F {A = A} p alg) = if listOn κ then listCovB ds′ F A alg else true
  {-# CATCHALL #-}
  keyCov κ = true

  allCov : List (Σ _ Key) → Bool
  allCov []            = true
  allCov ((_ , κ) ∷ ks) = keyCov κ ∧ allCov ks
