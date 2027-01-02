-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson
------------------------------------------------------------------------
-- Once.LinCore.Bridge.Expr.Now.Env — plan 0.159 imf-cl: THE ELABORATOR'S ENVIRONMENT PLUMBING KEEPS THE
-- RELATION, at the environment's source grades (`gr ⟦ Γ ↾ Ψ ⟧ᶜ`): projections and pairings only.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)

module Once.LinCore.Bridge.Expr.Now.Env (fmt : TargetNum) (ans : FFIAnswers) where

open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (_,_)
import Data.Fin.Base as Fin
import Once.Spec.Grade as G
open import Once.Spec.Type using (Ty)
import Once.Spec.Context as SC
open import Once.Spec.Context using (Ctx; Usage; []; _⊑ᵘ_; _⊑∷_; singleUse; lookup)
open import Once.Context using (⟦_⟧ᶜ; _↾_; z≤z; z≤o; z≤m; o≤o; o≤m; m≤m)
open import Once.IRTy using (IRTy; ⌊_⌋)
import Once.IR as M
open import Once.Denotation.DenotTrace using (CallEnv)
open import Once.Surface.Elaborate using (restrictEnv; projUsed; bindEnv; distribute)
open import Once.LinCore.Bridge.Expr.Now fmt ans
  using (Gr; gr; NowT; now-id; now-∘; now-pair; now-fst; now-snd; now-inl; now-inr; now-case; now-curry; now-app)

module _ (ρ : CallEnv) (am : M.AllocMode) where

  now-restrict : ∀ {m n} {Γ : Ctx m n} {Ψ Ψ′ : Usage n} (u : Ψ′ ⊑ᵘ Ψ) → NowT ρ (gr ⟦ Γ ↾ Ψ ⟧ᶜ) (gr ⟦ Γ ↾ Ψ′ ⟧ᶜ) (restrictEnv {Γ = Γ} am u)
  now-restrict {Γ = SC.∅}       []         = now-id ρ
  now-restrict {Γ = Γ SC.▸ A} (z≤z ⊑∷ u) = now-restrict {Γ = Γ} u
  now-restrict {Γ = Γ SC.▸ A} (z≤o ⊑∷ u) = now-∘ ρ (now-restrict {Γ = Γ} u) (now-fst ρ)
  now-restrict {Γ = Γ SC.▸ A} (z≤m ⊑∷ u) = now-∘ ρ (now-restrict {Γ = Γ} u) (now-fst ρ)
  now-restrict {Γ = Γ SC.▸ A} (o≤o ⊑∷ u) = now-pair ρ (now-∘ ρ (now-restrict {Γ = Γ} u) (now-fst ρ)) (now-snd ρ)
  now-restrict {Γ = Γ SC.▸ A} (o≤m ⊑∷ u) = now-pair ρ (now-∘ ρ (now-restrict {Γ = Γ} u) (now-fst ρ)) (now-snd ρ)
  now-restrict {Γ = Γ SC.▸ A} (m≤m ⊑∷ u) = now-pair ρ (now-∘ ρ (now-restrict {Γ = Γ} u) (now-fst ρ)) (now-snd ρ)

  now-proj : ∀ {m n} {Γ : Ctx m n} (i : Fin n) → NowT ρ (gr ⟦ Γ ↾ singleUse i G.One ⟧ᶜ) (gr (lookup Γ i)) (projUsed {Γ = Γ} i)
  now-proj {Γ = Γ SC.▸ A} Fin.zero    = now-snd ρ
  now-proj {Γ = Γ SC.▸ A} (Fin.suc i) = now-proj {Γ = Γ} i

  now-bindEnv : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A : Ty m} (q : G.Quantity)
              → NowT ρ (gr ⟦ Γ ↾ Ψ ⟧ᶜ , gr A) (gr ⟦ (Γ SC.▸ A) ↾ (q SC.∷ Ψ) ⟧ᶜ) (bindEnv {Γ = Γ} {Ψ' = Ψ} {A = A} am q)
  now-bindEnv G.Zero = now-fst ρ
  now-bindEnv G.One  = now-id ρ
  now-bindEnv G.Many = now-id ρ

  now-distribute : ∀ {X A B gx ga gb} → NowT ρ (gx , (ga , gb)) ((gx , ga) , (gx , gb)) (distribute {X} {A} {B} am)
  now-distribute =
    now-∘ ρ (now-app ρ (now-∘ ρ (now-case ρ (now-curry ρ (now-∘ ρ (now-inl ρ) (now-pair ρ (now-snd ρ) (now-fst ρ))))
                                             (now-curry ρ (now-∘ ρ (now-inr ρ) (now-pair ρ (now-snd ρ) (now-fst ρ)))))
                                (now-fst ρ))
                     (now-snd ρ))
            (now-pair ρ (now-snd ρ) (now-fst ρ))
