-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson
------------------------------------------------------------------------
-- Once.LinCore.Bridge.Expr.Now.Closed — plan 0.159 C10: WHAT USES NOTHING OF THE CONTEXT RETURNS AT ONCE,
-- whatever the environment (`Translate.CN`), and so does a closed fold called on data (`Translate.FDA`).
--
-- The fundamental lemma (`Now.Expr.now-elab`) asks a related environment; these read none, so they owe nothing
-- of it. With it a read may take an application's argument before its function (`ContextLaws.read-appV`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)

module Once.LinCore.Bridge.Expr.Now.Closed (fmt : TargetNum) (ans : FFIAnswers) where

open import Data.Unit.Base using (tt)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.String using (String)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Relation.Binary.PropositionalEquality.Core using (subst)
open import Relation.Nullary using (Dec; yes; no)
import Once.Spec.Grade as G
open import Once.Spec.Type using (Ty; Type; _⇒[_]_)
import Once.Spec.Context as SC
open import Once.Spec.Context using (Ctx; Usage)
open import Once.Spec.Name using (CanonicalName; bare)
open import Once.Spec.Sub using (_<:_)
open import Once.Context using (⟦_⟧ᶜ; _↾_)
open import Once.IRTy using (IRTy; ⌊_⌋)
import Once.IRTy as I
import Once.IR as M
open import Once.IR.Ref using (refIR)
open import Once.IR.Semantics.Iterative using (return∞)
open import Once.Denotation.ValueDomain using (⟦_⟧ᴰᴵ)
open import Once.Denotation.DenotTrace using (evalᴰ; CallEnv)
open import Once.Denotation.SurfaceRefs using (Refs)
open import Once.Surface.Syntax using (Expr; app)
open import Once.Surface.Elaborate using (elaborate; sigOpIR)
open import Once.Surface.CoerceIR using (runCoe-dec; voidFree?; VoidFree; erase-eq)
open import Once.Type.Concrete using (IsConcrete)
open import Once.LinCore.Events.Bisimilarity fmt ans using (_≈_; ≈-refl; ≈-trans; ret-bind)
open import Once.LinCore.Bridge.Expr.Meaning fmt ans using (restrict-pure)
open import Once.LinCore.Bridge.Expr.Translate fmt using (CN; cn-unit; cn-closed; cn-coe; cn-app; FDC; fdc; fdc-coe; fc; FDA; fda; FA)
open import Once.LinCore.Bridge.Expr.Now fmt ans using (Gr; gr; Now; NowR; NowT; nowT; bind-pure; now-bind)
open NowT using (at)
open import Once.LinCore.Bridge.Expr.Now.Coerce fmt ans using (now-coe; now-vf)
open import Once.LinCore.Bridge.Expr.Now.Expr fmt ans using (module Fundamental)

module Closed (ρ : CallEnv) (am : M.AllocMode) {m : _} {Ps : CanonicalName → Type → Set} {Pc Pp : String → Ty m → Set}
  (sigN  : ∀ {X : IRTy} {gx : Gr X} {A : Type} name (c : IsConcrete A) → Ps name A → NowT ρ gx (gr A) (sigOpIR {X} A name c))
  (refN  : ∀ (T : Ty m) x → Pc x T → NowT ρ tt (gr T) (refIR T (bare x)))
  (polyN : ∀ (T : Ty m) x → Pp x T → NowT ρ tt (gr T) (refIR T (bare x)))
  where
  open Fundamental ρ am sigN refN polyN using (now-elab)

  -- an expression's meaning at one environment: a related value at once
  At : ∀ {n} {Γ : Ctx m n} {Ψ : Usage n} {A : Ty m} → Expr Γ Ψ A → ⟦ ⌊ ⟦ Γ ↾ Ψ ⟧ᶜ ⌋ ⟧ᴰᴵ → Set
  At {A = A} e z = NowR ⌊ A ⌋ (gr A) (evalᴰ fmt ρ (elaborate am e) z)

  private
    cod-at : ∀ {Z Y Y′ : IRTy} {gy gy′} (e : Y ≡ Y′) (t : M.IR Z Y) z → (∀ v → Now Y gy v → Now Y′ gy′ (subst ⟦_⟧ᴰᴵ e v))
           → NowR Y gy (evalᴰ fmt ρ t z) → NowR Y′ gy′ (evalᴰ fmt ρ (subst (M.IR Z) e t) z)
    cod-at refl t z tr (c , e , n) = c , e , tr c n

  -- a coercion of what is there
  coe-at : ∀ {Z} {A B : Ty m} (p : A <: B) (d : Dec (VoidFree p)) (t : M.IR Z ⌊ A ⌋) z
         → NowR ⌊ A ⌋ (gr A) (evalᴰ fmt ρ t z) → NowR ⌊ B ⌋ (gr B) (evalᴰ fmt ρ (runCoe-dec p d t) z)
  coe-at p (yes vf) t z n = cod-at (erase-eq p vf) t z (now-vf p vf) n
  coe-at {A = A} {B} p (no _) t z n = now-bind {X = ⌊ A ⌋} {Y = ⌊ B ⌋} {gx = gr A} {gy = gr B} n (at (now-coe ρ p))

  -- an application, its function and its argument at the environments their shares give
  app-at : ∀ {n} {Γ : Ctx m n} {Ψ₁ Ψ₂ : Usage n} {A B : Ty m} (f : Expr Γ Ψ₁ (A ⇒[ G.mk-kind G.Many G.pure ] B)) (x : Expr Γ Ψ₂ A)
         → (∀ z → At f z) → (∀ z → At x z) → ∀ z → At (app {q = G.Many} f x) z
  app-at {Γ = Γ} f x nf nx z =
    let (fv , fe , fn) = nf _
        (xv , xe , xn) = nx _
        (c , ce , cn)  = fn xv xn
    in c , ≈-trans (bind-pure (≈-trans (bind-pure (≈-trans (bind-pure (restrict-pure ρ am {Γ = Γ} _ z)) fe))
                                       (bind-pure (≈-trans (bind-pure (restrict-pure ρ am {Γ = Γ} _ z)) xe)))) ce
         , cn

  -- ★ a term that uses nothing of the context
  cn-at : ∀ {n} {Γ : Ctx m n} {Ψ : Usage n} {A : Ty m} {e : Expr Γ Ψ A} → CN e → Refs Ps Pc Pp e → ∀ z → At e z
  cn-at cn-unit       r         z = tt , ≈-refl , tt
  cn-at (cn-closed e) r         z = let (c , p , n) = at (now-elab e r) tt tt in c , ≈-trans ret-bind p , n
  cn-at (cn-coe p {e = e} d) r  z = coe-at p (voidFree? p) (elaborate am e) z (cn-at d r z)
  cn-at {Γ = Γ} (cn-app {f = f} {x = x} c d) (rf , rx) z = app-at {Γ = Γ} f x (cn-at c rf) (cn-at d rx) z

  -- a closed fold uses nothing of it
  fdcCN : ∀ {n} {Γ : Ctx m n} {Ψ : Usage n} {A : Ty m} {e : Expr Γ Ψ A} → FDC e → CN e
  fdcCN (fdc c)            = cn-closed _
  fdcCN (fdc-coe p vf h c) = cn-coe p (cn-closed _)

  -- ★ … and called on data that returns at once (first-order: related whatever it is)
  fda-at : ∀ {n} {Γ : Ctx m n} {Ψ : Usage n} {A : Ty m} {e : Expr Γ Ψ A}
         → (∀ {Ψ₂ : Usage n} {B} {x : Expr Γ Ψ₂ B} → FA x → ∀ z → Σ ⟦ ⌊ B ⌋ ⟧ᴰᴵ λ v → evalᴰ fmt ρ (elaborate am x) z ≈ return∞ v)
         → FDA e → Refs Ps Pc Pp e → ∀ z → At e z
  fda-at {Γ = Γ} ha (fda {f = f} {x = x} c@(fdc (fc wf alg n)) a) (rf , rx) z =
    app-at {Γ = Γ} f x (cn-at (fdcCN c) rf) (λ z₂ → proj₁ (ha a z₂) , proj₂ (ha a z₂) , tt) z
  fda-at {Γ = Γ} ha (fda {f = f} {x = x} c@(fdc-coe _ _ _ (fc wf alg n)) a) (rf , rx) z =
    app-at {Γ = Γ} f x (cn-at (fdcCN c) rf) (λ z₂ → proj₁ (ha a z₂) , proj₂ (ha a z₂) , tt) z
