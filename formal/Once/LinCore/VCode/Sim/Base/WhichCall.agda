-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Base.WhichCall (was `VBaseCall`, T4b) — plan 0.159 R2b (D710): ★ WHICH CALL THE ARM
-- TAKES. A call's key is a recognised list sum fold (`SumKey`: `kfold` of
-- `LIST` whose algebra `sumFold?` reads) or not (`NotSum`), decided on the
-- key (`sum?`): `sumFold-inv` makes the functor `LIST` when the reading
-- succeeds. The base simulation's call case dispatches on it: a sum fold
-- runs the arm (`VCode.Sim.Base.FoldCall.land-sum`), any other call is the lowering's
-- general call (an obligation).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ)
open import Data.Integer.Base using (ℤ)
open import Data.Bool.Base using (Bool)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (_×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥)
open import Function.Base using (case_of_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; int)

module Once.LinCore.VCode.Sim.Base.WhichCall
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF∙; Bt; Sig)
open import Once.LinCore.CoreOpt.Rewrite fmt using (sumFold?)
open import Once.LinCore.Image.Machine fmt bw using (Key; BSig; kbody1; kbodyω; kfold; kbfold; kobs; kcopy; kfree; ktr1; ktrω; ktro; ktrc; ktrf)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.VCode.Arm.ListSum.ImageRun fmt ans bw using (LIST; sumFold-inv; sum-inv)

-- ★ a recognised list sum fold's key
data SumKey : ∀ {σ : BSig} → Key σ → Set where
  sk : ∀ {Γ′} {ds′ : Defs Γ′} {E} {alg : Tm Γ′ E (LF∙ LIST (Bt int)) (Bt int)} {c : ℤ} {s : Sig} {hf : Bool} {pa : SrcPath}
     → sumFold? ds′ LIST alg ≡ just (c , s , hf) → SumKey (kfold {at = pa} ds′ LIST alg)

NotSum : ∀ {σ : BSig} → Key σ → Set
NotSum κ = SumKey κ → ⊥

private
  just≢nothing : ∀ {X : Set} {x : X} → just x ≡ nothing → ⊥
  just≢nothing ()

  -- the fold's reading, with its equation
  fold? : ∀ {Γ′} (ds′ : Defs Γ′) F {E A} {pa : SrcPath} (alg : Tm Γ′ E (LF∙ F A) A) (m : Maybe (ℤ × Sig × Bool))
        → sumFold? ds′ F alg ≡ m → SumKey (kfold {at = pa} ds′ F alg) ⊎ NotSum (kfold {at = pa} ds′ F alg)
  fold? ds′ F alg (just (c , s , hf)) q = case sumFold-inv ds′ F alg q of λ where
    (sum-inv _) → inj₁ (sk q)
  fold? ds′ F alg nothing q = inj₂ λ where
    (sk q′) → just≢nothing (trans (sym q′) q)

-- ★ the decision, on the key
sum? : ∀ {σ : BSig} (κ : Key σ) → SumKey κ ⊎ NotSum κ
sum? (kbody1 _ _ _)       = inj₂ λ ()
sum? (kbodyω _ _ _)       = inj₂ λ ()
sum? (kfold ds′ F alg)    = fold? ds′ F alg (sumFold? ds′ F alg) refl
sum? (kbfold _ _ _ _)     = inj₂ λ ()
sum? (kobs _ _ _)         = inj₂ λ ()
sum? (kcopy _)            = inj₂ λ ()
sum? (kfree _)            = inj₂ λ ()
sum? (ktr1 _ _ _)         = inj₂ λ ()
sum? (ktrω _ _ _)         = inj₂ λ ()
sum? (ktro _ _ _)         = inj₂ λ ()
sum? (ktrc _ _)           = inj₂ λ ()
sum? (ktrf _ _)           = inj₂ λ ()
