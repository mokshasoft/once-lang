-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson
------------------------------------------------------------------------
-- Once.LinCore.Bridge.Expr.Now.SigOp — plan 0.159 imf-cl: A FOREIGN OPERATION NAMED IN THE SOURCE ACTS AT ONCE.
--
-- `sigOpIR` builds a closure (at an arrow) or calls a constant (at a first-order type). An effectful
-- arrow is the runner's (`NowArr` asks nothing); a pure one and a constant read the world's answer
-- (`ffiV`), which returns at once where the world provides the contract (`SigNow`: a declared value
-- contract, answered; every interpretation answers its own value contracts, `Interp.pures`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)

module Once.LinCore.Bridge.Expr.Now.SigOp (fmt : TargetNum) (ans : FFIAnswers) where

open import Data.Unit.Base using (tt)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Relation.Binary.PropositionalEquality.Core using (cong)
import Once.Spec.Grade as G
open import Once.Spec.Type using (Type; Base; ∅ₖ; b-var; b-Unit; b-Void; b-Int; b-Float; b-*; b-+; _⇒[_]_)
open import Once.Spec.Name using (CanonicalName)
open import Once.Name using (showCanonical)
open import Once.Contract using (contractOf; value; Key; key; ISig; valueKeys)
open import Once.ContractLaws using (value-∈)
open import Data.List.Membership.Propositional using (_∈_)
open import Once.Res using (Res; returns; mapRes)
open import Once.IR.Semantics.Trace using (T; fmapT; resT)
open import Once.IR.Semantics.Iterative using (T∞; embed; return∞)
open import Once.Type.Concrete using (IsConcrete; con-base; con-fun)
open import Once.IRTy using (⌊_⌋)
import Once.IR as M
open import Once.Denotation.DenotTrace using (CallEnv; module CallEnv)
open import Once.Surface.Elaborate using (sigOpIR)
open import Once.LinCore.Events.Bisimilarity fmt ans using (_≈_; ≈-refl; ≈-blk; ≈-trans; ret-bind)
open import Once.LinCore.Bridge.Expr.Now fmt ans using (Gr; gr; Now; NowR; NowT; nowT)

-- a first-order value is in the relation
now-baseB : ∀ {A : Type} → Base ∅ₖ A → ∀ v → Now ⌊ A ⌋ (gr A) v
now-baseB (b-var {()} _)
now-baseB b-Unit    v        = tt
now-baseB b-Void    v        = tt
now-baseB b-Int     v        = tt
now-baseB b-Float   v        = tt
now-baseB (b-* a b) (x , y)  = now-baseB a x , now-baseB b y
now-baseB (b-+ a b) (inj₁ x) = now-baseB a x
now-baseB (b-+ a b) (inj₂ y) = now-baseB b y

-- a computation returning at once a first-order value
nowR-base : ∀ {A : Type} (b : Base ∅ₖ A) {m : T∞ _} {c} → m ≈ return∞ c → NowR ⌊ A ⌋ (gr A) m
nowR-base b {c = c} e = c , e , now-baseB b c

-- the world answers the operation's value contract, if it is one, at every argument (the key named by the
-- declaration, as `contractOf` names it)
SigNow : FFIAnswers → CanonicalName → Type → Set
SigNow φ name A = ∀ {D C : Type} → contractOf (showCanonical name) A ≡ value (key (showCanonical name) D C) → ∀ x → Σ _ λ y → φ name D C x ≡ returns y

-- ★ a world answering every declared value key at once (`EffectSoundness.World.AnswersOK`; an
-- interpretation's pure half does, `World.pureHalf-ok`) provides each declared operation
sigNow-decl : ∀ {σ : ISig} {φ : FFIAnswers} {name : CanonicalName} {A : Type}
            → (∀ c D C x → key (showCanonical c) D C ∈ valueKeys σ → Σ _ λ v → φ c D C x ≡ returns v)
            → (showCanonical name , A) ∈ σ → SigNow φ name A
sigNow-decl ok d e x = ok _ _ _ x (value-∈ d e)

-- an answer the world gives, as a computation: it returns at once
res-now : ∀ {W X Y : Set} (k : X → Y) (h : W → X) (m : Res W) {y : W} → m ≡ returns y → embed (fmapT k (resT (mapRes h m))) ≈ return∞ (k (h y))
res-now k h (returns y) refl = ≈-blk refl ≈-refl

module _ (ρ : CallEnv) where

  -- ★ a source SigOp, at every input: its closure (or constant) at once, related
  now-sigOp : ∀ {X} {gx : Gr X} {A : Type} (name : CanonicalName) (c : IsConcrete A) → SigNow (CallEnv.ffiE ρ) name A
            → NowT ρ gx (gr A) (sigOpIR {X} A name c)
  now-sigOp {A = Dom ⇒[ G.mk-kind G.Zero G.pure ] Cod} name (con-fun bD bC) sn =
    nowT λ γ n → _ , ≈-refl , λ a _ → _ , ≈-trans ret-bind (res-now _ _ _ (proj₂ (sn refl _))) , now-baseB bC _
  now-sigOp {A = Dom ⇒[ G.mk-kind G.Zero G.eff ] Cod} name (con-fun bD bC) sn = nowT λ γ n → _ , ≈-refl , tt
  now-sigOp {A = Dom ⇒[ G.mk-kind G.Zero G.act ] Cod} name (con-fun bD bC) sn = nowT λ γ n → _ , ≈-refl , tt
  now-sigOp {A = Dom ⇒[ G.mk-kind G.One G.pure ] Cod} name (con-fun bD bC) sn =
    nowT λ γ n → _ , ≈-refl , λ a _ → _ , ≈-trans ret-bind (res-now _ _ _ (proj₂ (sn refl _))) , now-baseB bC _
  now-sigOp {A = Dom ⇒[ G.mk-kind G.One G.eff ] Cod} name (con-fun bD bC) sn = nowT λ γ n → _ , ≈-refl , tt
  now-sigOp {A = Dom ⇒[ G.mk-kind G.One G.act ] Cod} name (con-fun bD bC) sn = nowT λ γ n → _ , ≈-refl , tt
  now-sigOp {A = Dom ⇒[ G.mk-kind G.Many G.pure ] Cod} name (con-fun bD bC) sn =
    nowT λ γ n → _ , ≈-refl , λ a _ → _ , ≈-trans ret-bind (res-now _ _ _ (proj₂ (sn refl _))) , now-baseB bC _
  now-sigOp {A = Dom ⇒[ G.mk-kind G.Many G.eff ] Cod} name (con-fun bD bC) sn = nowT λ γ n → _ , ≈-refl , tt
  now-sigOp {A = Dom ⇒[ G.mk-kind G.Many G.act ] Cod} name (con-fun bD bC) sn = nowT λ γ n → _ , ≈-refl , tt
  now-sigOp name (con-base b-Unit) sn =
    nowT λ γ n → nowR-base b-Unit (≈-trans ret-bind (res-now _ _ _ (proj₂ (sn refl _))))
  now-sigOp name (con-base b-Void) sn =
    nowT λ γ n → nowR-base b-Void (≈-trans ret-bind (res-now _ _ _ (proj₂ (sn refl _))))
  now-sigOp name (con-base b-Int) sn =
    nowT λ γ n → nowR-base b-Int (≈-trans ret-bind (res-now _ _ _ (proj₂ (sn refl _))))
  now-sigOp name (con-base b-Float) sn =
    nowT λ γ n → nowR-base b-Float (≈-trans ret-bind (res-now _ _ _ (proj₂ (sn refl _))))
  now-sigOp name (con-base b@(b-* x y)) sn =
    nowT λ γ n → nowR-base b (≈-trans ret-bind (res-now _ _ _ (proj₂ (sn refl _))))
  now-sigOp name (con-base b@(b-+ x y)) sn =
    nowT λ γ n → nowR-base b (≈-trans ret-bind (res-now _ _ _ (proj₂ (sn refl _))))
  now-sigOp name (con-base (b-var {()} _)) sn
