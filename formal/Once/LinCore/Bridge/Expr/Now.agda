-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson
------------------------------------------------------------------------
-- Once.LinCore.Bridge.Expr.Now — plan 0.159 M-Bridge (a), `imf-cl`: WHAT EVERY EXPRESSION'S MEANING DOES AT
-- ONCE, a logical relation over the IR's objects.
--
-- The source evaluates every expression at once (D250, D313): an effect is a suspended value (`effApp`
-- builds an arrow, `loop` an effectful one), `app` applies only a pure arrow, a fold returns at once
-- (`FoldNow.cataE`), an unfold is a value. So a pure arrow's value applies at once, hereditarily, and that
-- is the relation `Now`: ⊤ at data (μ values first-order, `ValueDomain`; ν a first-order stream), the
-- components at × and ⊎, at a PURE arrow every application of a related argument returns at once a
-- related answer, ⊤ at an effectful arrow (applied only by the runner, never by an expression).
--
-- `NowT t`: the morphism `t` returns at once, related, on every related input. The combinators keep it
-- (this module); the fundamental lemma over `Surface.Elaborate.elaborate` composes them (`NowExpr`), under
-- the linkage premise (a named definition's call returns at once, related; the world's pure contracts
-- answer), which holds of a linked program and table.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)

module Once.LinCore.Bridge.Expr.Now (fmt : TargetNum) (ans : FFIAnswers) where

open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
import Once.Spec.Grade as G
open import Once.IRTy using (IRTy)
import Once.IRTy as I
import Once.IR as M
open import Once.Denotation.DenotTrace using (evalᴰ; CallEnv)
open import Once.Denotation.ValueDomain using (⟦_⟧ᴰᴵ)
open import Once.IR.Semantics.Iterative using (T∞; return∞; _>>=∞_)
open import Once.LinCore.Events.Bisimilarity fmt ans using (_≈_; ret-bind; ≈-refl; ≈-trans; >>=-cong)

------------------------------------------------------------------------
-- The relation
------------------------------------------------------------------------

-- a value of the object, what it does at once
mutual
  Now : (C : IRTy) → ⟦ C ⟧ᴰᴵ → Set
  Now (A I.* B)      (a , b)  = Now A a × Now B b
  Now (A I.+ B)      (inj₁ a) = Now A a
  Now (A I.+ B)      (inj₂ b) = Now B b
  Now (A I.⇛[ π ] B) f        = NowArr π A B f
  {-# CATCHALL #-}
  Now _              _        = ⊤

  -- an arrow by its purity: a pure one applies at once, related; an effectful one is the runner's
  NowArr : G.Purity → (A B : IRTy) → ⟦ A I.⇛[ G.pure ] B ⟧ᴰᴵ → Set
  NowArr G.pure A B f = ∀ a → Now A a → Σ ⟦ B ⟧ᴰᴵ λ c → f a ≈ return∞ c × Now B c
  {-# CATCHALL #-}
  NowArr _      A B f = ⊤

-- a computation that returns at once a related value
NowR : (C : IRTy) → T∞ ⟦ C ⟧ᴰᴵ → Set
NowR C m = Σ ⟦ C ⟧ᴰᴵ λ c → m ≈ return∞ c × Now C c

bind-pure : ∀ {X Y} {m : T∞ X} {x : X} {k : X → T∞ Y} → m ≈ return∞ x → (m >>=∞ k) ≈ k x
bind-pure p = ≈-trans (>>=-cong p (λ _ → ≈-refl)) ret-bind

-- a related computation, then a step that is related at its value
now-bind : ∀ {X Y} {m : T∞ ⟦ X ⟧ᴰᴵ} {k : ⟦ X ⟧ᴰᴵ → T∞ ⟦ Y ⟧ᴰᴵ} → NowR X m → (∀ x → Now X x → NowR Y (k x)) → NowR Y (m >>=∞ k)
now-bind (x , e , n) h = proj₁ (h x n) , ≈-trans (bind-pure e) (proj₁ (proj₂ (h x n))) , proj₂ (proj₂ (h x n))

------------------------------------------------------------------------
-- Morphisms
------------------------------------------------------------------------

module _ (ρ : CallEnv) where

  -- a morphism that returns at once, related, on every related input
  NowT : ∀ {X Y} → M.IR X Y → Set
  NowT {X} {Y} t = ∀ x → Now X x → NowR Y (evalᴰ fmt ρ t x)

  now-id : ∀ {A} → NowT (M.id {A})
  now-id x n = x , ≈-refl , n

  now-∘ : ∀ {A B C} {f : M.IR B C} {g : M.IR A B} → NowT f → NowT g → NowT (f M.∘ g)
  now-∘ {B = B} {C} nf ng x n = now-bind {X = B} {Y = C} (ng x n) nf

  now-pair : ∀ {A B C} {f : M.IR A B} {g : M.IR A C} → NowT f → NowT g → NowT M.⟨ f , g ⟩
  now-pair {B = B} {C} nf ng x n = now-bind {X = B} {Y = B I.* C} (nf x n) (λ b nb → now-bind {X = C} {Y = B I.* C} (ng x n) (λ c nc → (b , c) , ≈-refl , nb , nc))

  now-fst : ∀ {A B} → NowT (M.fst {A} {B})
  now-fst (a , b) (na , nb) = a , ≈-refl , na

  now-snd : ∀ {A B} → NowT (M.snd {A} {B})
  now-snd (a , b) (na , nb) = b , ≈-refl , nb

  now-inl : ∀ {A B} → NowT (M.inl {A} {B})
  now-inl a n = inj₁ a , ≈-refl , n

  now-inr : ∀ {A B} → NowT (M.inr {A} {B})
  now-inr b n = inj₂ b , ≈-refl , n

  now-case : ∀ {A B C} {f : M.IR A C} {g : M.IR B C} → NowT f → NowT g → NowT (M.case f g)
  now-case nf ng (inj₁ a) n = nf a n
  now-case nf ng (inj₂ b) n = ng b n

  now-terminal : ∀ {A} → NowT (M.terminal {A})
  now-terminal x n = tt , ≈-refl , tt

  -- ★ a closure: at a pure arrow its application is its body's, at once on related inputs
  now-curry : ∀ {A X Y π} {t : M.IR (A I.* X) Y} → NowT t → NowT (M.curry {π = π} t)
  now-curry {π = G.pure} {t = t} nt a na = (λ b → evalᴰ fmt ρ t (a , b)) , ≈-refl , λ b nb → nt (a , b) (na , nb)
  now-curry {π = G.act}  {t = t} nt a na = (λ b → evalᴰ fmt ρ t (a , b)) , ≈-refl , tt
  now-curry {π = G.eff}  {t = t} nt a na = (λ b → evalᴰ fmt ρ t (a , b)) , ≈-refl , tt

  -- ★ an application of a pure arrow to a related argument
  now-app : ∀ {Z A B} {F : M.IR Z (A I.⇛[ G.pure ] B)} {X : M.IR Z A} → NowT F → NowT X → NowT (M.apply M.∘ M.⟨ F , X ⟩)
  now-app {Z} {A} {B} {F} {X} nF nX z n = now-bind {X = (A I.⇛[ G.pure ] B) I.* A} {Y = B} (now-pair {A = Z} {B = A I.⇛[ G.pure ] B} {C = A} {f = F} {g = X} nF nX z n) (λ { (f , a) (nf , na) → nf a na })
