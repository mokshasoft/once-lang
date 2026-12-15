-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson
------------------------------------------------------------------------
-- Once.LinCore.Bridge.Expr.Now.Stream — plan 0.159 imf-cl: A PURE STREAM'S FORCE RETURNS AT ONCE, and the
-- structure maps (`Surface.Map`) are related.
--
-- `Out` at a pure stream forces it: the relation's `NowNu` hands the layer back at once, its recursive
-- positions again pure streams (`outL`); the IR's coercions carry it to the layer object (`Fold.layN`) and
-- `outIR`'s cast to the source's (`Fold.layS`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)

module Once.LinCore.Bridge.Expr.Now.Stream (fmt : TargetNum) (ans : FFIAnswers) where

open import Data.Unit.Base using (⊤; tt)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core using (sym)
import Once.Spec.Grade as G
import Once.Spec.Type as ST
open import Once.Spec.Type using (Ty)
open import Once.Spec.Word using (Carrier)
open import Once.IR.Semantics.Value Carrier Carrier using (coerce-ν-out)
open import Once.IR.Semantics.StreamInf using (νᴵ)
open import Once.Spec.Polynomial using (SFunctor; ⟦_⟧SF)
open import Once.IR.Semantics.FunctorMeaning using (translateF)
open import Once.IRTy using (IRTy; ⌈_⌉F; ⌊_⌋; ⌊⟧T-commute)
import Once.IRTy as I
open import Once.IRTy.WF using (wf-⌈⌉; wf-⌊⌋)
import Once.IR as M
open import Once.Denotation.DenotTrace using (CallEnv)
open import Once.Surface.Map using (Map; mp-id; mp-fst; mp-snd; mp-terminal; mp-inl; mp-inr; mp-initial; mp-apply; mp-In; mp-Out; mp-toFloat)
open import Once.TypeCheck.Table using (mapIR)
open import Once.LinCore.Events.Bisimilarity fmt ans using (≈-refl; ≈-blk)
open import Agda.Builtin.Equality using (refl)
open import Once.LinCore.Bridge.Expr.Now fmt ans
  using (Gr; gr; Now; LayerNu; NowNu; forceN; bind-pure; NowT; nowT; now-id; now-fst; now-snd; now-terminal; now-inl; now-inr; now-initial;
         now-apply; now-curryᵖ; now-cod; now-top; ret-dom)
open import Once.LinCore.Bridge.Expr.Now.Fold fmt ans using (LayerNow; grTI; layN; layS)

-- the stream functor of an IR functor
H : I.IRFunctor → SFunctor
H F = translateF Carrier Carrier ⌈ F ⌉F

-- a pure stream's forced layer, read at the IR's functor: its recursive positions pure streams
outL : ∀ {F} (G : I.IRFunctor) (wg : I.WellFormedFI G) (l : ⟦ H G ⟧SF (νᴵ (H F))) → LayerNu (H F) (H G) l
     → LayerNow G (I.ν-type F) G.pureᶠ (coerce-ν-out (wf-⌈⌉ wg) _ l)
outL (I.K A)     (I.wf-K b)      l        n         = tt
outL I.Id        I.wf-Id         l        n         = n
outL (G₁ I.⊕ G₂) (I.wf-Sum a b)  (inj₁ x) n         = outL G₁ a x n
outL (G₁ I.⊕ G₂) (I.wf-Sum a b)  (inj₂ y) n         = outL G₂ b y n
outL (G₁ I.⊗ G₂) (I.wf-Prod a b) (x , y)  (nx , ny) = outL G₁ a x nx , outL G₂ b y ny

module _ (ρ : CallEnv) where

  -- ★ the force of a pure stream
  now-Out : ∀ {F} (wf : I.WellFormedFI F) → NowT ρ G.pureᶠ (grTI F G.pureᶠ) (M.Out wf)
  now-Out {F} wf = nowT λ v n →
    let r = forceN n
    in _ , bind-pure (proj₁ (proj₂ r)) , layN wf (I.ν-type F) G.pureᶠ (coerce-ν-out (wf-⌈⌉ wf) _ (proj₁ r)) (outL F wf (proj₁ r) (proj₂ (proj₂ r)))

  -- ★ every structure map, at the source's grades
  now-map : ∀ {m} {A B : Ty m} (mp : Map A B) → NowT ρ (gr A) (gr B) (mapIR mp)
  now-map mp-id                      = now-id ρ
  now-map mp-fst                     = now-fst ρ
  now-map mp-snd                     = now-snd ρ
  now-map mp-terminal                = now-terminal ρ
  now-map mp-inl                     = now-inl ρ
  now-map mp-inr                     = now-inr ρ
  now-map mp-initial                 = now-initial ρ
  now-map (mp-apply A B G.pure)      = now-apply ρ
  now-map (mp-apply A B G.act)       = now-curryᵖ ρ tt
  now-map (mp-apply A B G.eff)       = now-curryᵖ ρ tt
  now-map (mp-In F w)                = now-top ρ (λ _ → tt) (ret-dom ρ (sym (⌊⟧T-commute F (ST.μ F))) (λ x → _ , ≈-refl))
  now-map (mp-Out F G.pureᶠ w)       = now-cod ρ (sym (⌊⟧T-commute F (ST.ν F G.pureᶠ))) (layS F w (ST.ν F G.pureᶠ)) (now-Out (wf-⌊⌋ w))
  now-map (mp-Out F G.actᶠ w)        = now-curryᵖ ρ tt
  now-map mp-toFloat                 = now-top ρ (λ _ → tt) (λ x → _ , ≈-blk refl ≈-refl)
