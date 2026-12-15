-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson
------------------------------------------------------------------------
-- Once.LinCore.Bridge.Expr.Now.Expr — plan 0.159 imf-cl: ★ THE FUNDAMENTAL LEMMA. Every expression's
-- elaboration returns at once, related, on every related environment, at the source's grades.
--
-- Clause for clause `Surface.Elaborate.elaborate`, composing the combinators. Its premises are at the
-- leaves, in `SurfaceRefs.Refs`' shape (as `Adequacy.ElaborateLinked`): a SigOp named in the source returns
-- at once (a pure contract the world provides), a reference to a definition is related (the table's
-- entries, by the telescope).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)

module Once.LinCore.Bridge.Expr.Now.Expr (fmt : TargetNum) (ans : FFIAnswers) where

open import Data.Unit.Base using (⊤; tt)
open import Data.Product.Base using (_×_; _,_)
open import Data.String using (String)
open import Agda.Builtin.Equality using (refl)
open import Relation.Binary.PropositionalEquality.Core using (sym)
import Once.Spec.Grade as G
open import Once.Spec.Type using (Ty; Type)
import Once.Spec.Context as SC
open import Once.Spec.Context using (Ctx; Usage; []; _∷_)
open import Once.Spec.Name using (CanonicalName; bare)
import Once.Spec.Theory as Th
open import Once.Context using (⟦_⟧ᶜ; _↾_)
open import Once.Type.Concrete using (IsConcrete)
open import Once.IRTy using (IRTy; ⌊_⌋; ⌊wk₀⌋)
import Once.IRTy as I
import Once.IR as M
open import Once.IR.Ref using (refIR)
open import Once.Denotation.DenotTrace using (CallEnv)
open import Once.Denotation.SurfaceRefs using (Refs)
open import Once.Surface.Syntax
open import Once.Surface.Properties using (erase-arg-usage)
open import Once.Surface.Elaborate using (elaborate; sigOpIR; numIR)
open import Once.Surface.CoerceIR using (voidFree?)
open import Once.LinCore.Events.Bisimilarity fmt ans using (≈-refl; ≈-blk)
open import Once.LinCore.Bridge.Expr.Now fmt ans
  using (Gr; gr; NowT; now-∘; now-pair; now-fst; now-snd; now-inl; now-inr; now-case; now-terminal; now-initial; now-curry; now-curryᵖ;
         now-app; now-subst; now-cod; now-top; now-comp; now-copair; now-fork; now-curryIR; now-loopM)
open import Once.LinCore.Bridge.Expr.Now.Fold fmt ans using (now-base; now-cataM)
open import Once.LinCore.Bridge.Expr.Now.Stream fmt ans using (now-map; now-anaM)
open import Once.LinCore.Bridge.Expr.Now.Coerce fmt ans using (now-runCoe; now-wkC)
open import Once.LinCore.Bridge.Expr.Now.Env fmt ans using (now-restrict; now-proj; now-bindEnv; now-distribute)

module _ (ρ : CallEnv) (am : M.AllocMode) where

  -- a numeric symbol: an internal primitive, returning at once a first-order value
  now-num : ∀ {m A U k} (h : Th.Has A U) (o : Th.Sym U k) {g} → NowT ρ g (gr (Th.symCod {m} A k)) (numIR {m} h o)
  now-num {A = Th.int}   {k = Th.unary}   h o = now-top ρ (now-base I.base-Int _) (λ x → _ , ≈-blk refl ≈-refl)
  now-num {A = Th.int}   {k = Th.binary}  h o = now-top ρ (now-base I.base-Int _) (λ x → _ , ≈-blk refl ≈-refl)
  now-num {A = Th.int}   {k = Th.compare} h o = now-top ρ (now-base (I.base-Sum I.base-Unit I.base-Unit) _) (λ x → _ , ≈-blk refl ≈-refl)
  now-num {A = Th.float} {k = Th.unary}   h o = now-top ρ (now-base I.base-Float _) (λ x → _ , ≈-blk refl ≈-refl)
  now-num {A = Th.float} {k = Th.binary}  h o = now-top ρ (now-base I.base-Float _) (λ x → _ , ≈-blk refl ≈-refl)
  now-num {A = Th.float} {k = Th.compare} h o = now-top ρ (now-base (I.base-Sum I.base-Unit I.base-Unit) _) (λ x → _ , ≈-blk refl ≈-refl)

  module Fundamental {m : _} {Ps : CanonicalName → Type → Set} {Pc Pp : String → Ty m → Set}
    (sigN  : ∀ {X : IRTy} {gx : Gr X} {A : Type} name (c : IsConcrete A) → Ps name A → NowT ρ gx (gr A) (sigOpIR {X} A name c))
    (refN  : ∀ (T : Ty m) x → Pc x T → NowT ρ tt (gr T) (refIR T (bare x)))
    (polyN : ∀ (T : Ty m) x → Pp x T → NowT ρ tt (gr T) (refIR T (bare x)))
    where

    -- ★ every expression
    now-elab : ∀ {n} {Γ : Ctx m n} {Ψ : Usage n} {A : Ty m} (e : Expr Γ Ψ A) → Refs Ps Pc Pp e
             → NowT ρ (gr ⟦ Γ ↾ Ψ ⟧ᶜ) (gr A) (elaborate am e)
    now-elab {Γ = Γ} (var i) r = now-proj ρ am {Γ = Γ} i
    now-elab (lam {q' = G.Zero} G.Zero _ e) r = now-curry ρ (now-∘ ρ (now-elab e r) (now-fst ρ))
    now-elab (lam {q' = G.Zero} G.One  _ e) r = now-curry ρ (now-∘ ρ (now-elab e r) (now-fst ρ))
    now-elab (lam {q' = G.Zero} G.Many _ e) r = now-curry ρ (now-∘ ρ (now-elab e r) (now-fst ρ))
    now-elab (lam {q' = G.One}  G.One  _ e) r = now-curry ρ (now-elab e r)
    now-elab (lam {q' = G.One}  G.Many _ e) r = now-curry ρ (now-elab e r)
    now-elab (lam {q' = G.Many} G.Many _ e) r = now-curry ρ (now-elab e r)
    now-elab (lam {q' = G.One}  G.Zero () e) r
    now-elab (lam {q' = G.Many} G.Zero () e) r
    now-elab (lam {q' = G.Many} G.One  () e) r
    now-elab {Γ = Γ} (comp' f g) (rf , rg) =
      now-∘ ρ (now-comp ρ am) (now-pair ρ (now-∘ ρ (now-elab f rf) (now-restrict ρ am {Γ = Γ} _)) (now-∘ ρ (now-elab g rg) (now-restrict ρ am {Γ = Γ} _)))
    now-elab {Γ = Γ} (copair' f g) (rf , rg) =
      now-∘ ρ (now-copair ρ am) (now-pair ρ (now-∘ ρ (now-elab f rf) (now-restrict ρ am {Γ = Γ} _)) (now-∘ ρ (now-elab g rg) (now-restrict ρ am {Γ = Γ} _)))
    now-elab {Γ = Γ} (fork' f g) (rf , rg) =
      now-∘ ρ (now-fork ρ am) (now-pair ρ (now-∘ ρ (now-elab f rf) (now-restrict ρ am {Γ = Γ} _)) (now-∘ ρ (now-elab g rg) (now-restrict ρ am {Γ = Γ} _)))
    now-elab (curry' f) r = now-∘ ρ (now-curryIR ρ am) (now-elab f r)
    now-elab {Γ = Γ} {A = B} (app {Ψ₁ = Ψ₁} {Ψ₂ = Ψ₂} {q = G.Zero} f x) (rf , rx) =
      now-subst ρ (λ Φ → ⌊ ⟦ Γ ↾ Φ ⟧ᶜ ⌋) (λ _ → ⌊ B ⌋) (λ Φ → gr ⟦ Γ ↾ Φ ⟧ᶜ) (λ _ → gr B) (sym (erase-arg-usage Ψ₁ Ψ₂))
                (now-app ρ (now-elab f rf) (now-terminal ρ))
    now-elab {Γ = Γ} (app {q = G.One} f x) (rf , rx) =
      now-app ρ (now-∘ ρ (now-elab f rf) (now-restrict ρ am {Γ = Γ} _)) (now-∘ ρ (now-elab x rx) (now-restrict ρ am {Γ = Γ} _))
    now-elab {Γ = Γ} (app {q = G.Many} f x) (rf , rx) =
      now-app ρ (now-∘ ρ (now-elab f rf) (now-restrict ρ am {Γ = Γ} _)) (now-∘ ρ (now-elab x rx) (now-restrict ρ am {Γ = Γ} _))
    now-elab {Γ = Γ} {A = U} (effApp {Ψ₁ = Ψ₁} {Ψ₂ = Ψ₂} {q = G.Zero} {g = G.eg-act} f x) r =
      now-subst ρ (λ Φ → ⌊ ⟦ Γ ↾ Φ ⟧ᶜ ⌋) (λ _ → ⌊ U ⌋) (λ Φ → gr ⟦ Γ ↾ Φ ⟧ᶜ) (λ _ → gr U) (sym (erase-arg-usage Ψ₁ Ψ₂)) (now-curryᵖ ρ tt)
    now-elab {Γ = Γ} {A = U} (effApp {Ψ₁ = Ψ₁} {Ψ₂ = Ψ₂} {q = G.Zero} {g = G.eg-eff} f x) r =
      now-subst ρ (λ Φ → ⌊ ⟦ Γ ↾ Φ ⟧ᶜ ⌋) (λ _ → ⌊ U ⌋) (λ Φ → gr ⟦ Γ ↾ Φ ⟧ᶜ) (λ _ → gr U) (sym (erase-arg-usage Ψ₁ Ψ₂)) (now-curryᵖ ρ tt)
    now-elab (effApp {q = G.One}  {g = G.eg-act} f x) r = now-curryᵖ ρ tt
    now-elab (effApp {q = G.One}  {g = G.eg-eff} f x) r = now-curryᵖ ρ tt
    now-elab (effApp {q = G.Many} {g = G.eg-act} f x) r = now-curryᵖ ρ tt
    now-elab (effApp {q = G.Many} {g = G.eg-eff} f x) r = now-curryᵖ ρ tt
    now-elab {Γ = Γ} (pair a b) (ra , rb) =
      now-pair ρ (now-∘ ρ (now-elab a ra) (now-restrict ρ am {Γ = Γ} _)) (now-∘ ρ (now-elab b rb) (now-restrict ρ am {Γ = Γ} _))
    now-elab (coerce p f) r = now-runCoe ρ p (voidFree? p) (now-elab f r)
    now-elab (fst' p) r = now-∘ ρ (now-fst ρ) (now-elab p r)
    now-elab (snd' p) r = now-∘ ρ (now-snd ρ) (now-elab p r)
    now-elab (inl' a) r = now-∘ ρ (now-inl ρ) (now-elab a r)
    now-elab (inr' b) r = now-∘ ρ (now-inr ρ) (now-elab b r)
    now-elab {Γ = Γ} (case' {qℓ = qℓ} {qr = qr} s l r) (rs , rl , rr) =
      now-∘ ρ (now-case ρ (now-∘ ρ (now-elab l rl) (now-∘ ρ (now-bindEnv ρ am {Γ = Γ} qℓ) (now-pair ρ (now-∘ ρ (now-restrict ρ am {Γ = Γ} _) (now-fst ρ)) (now-snd ρ))))
                          (now-∘ ρ (now-elab r rr) (now-∘ ρ (now-bindEnv ρ am {Γ = Γ} qr) (now-pair ρ (now-∘ ρ (now-restrict ρ am {Γ = Γ} _) (now-fst ρ)) (now-snd ρ)))))
              (now-∘ ρ (now-distribute ρ am) (now-pair ρ (now-restrict ρ am {Γ = Γ} _) (now-∘ ρ (now-elab s rs) (now-restrict ρ am {Γ = Γ} _))))
    now-elab unit r = now-terminal ρ
    now-elab (absurd v) r = now-∘ ρ (now-initial ρ) (now-elab v r)
    now-elab {Γ = Γ} {A = B} (let' {Ψ₁ = Ψ₁} {Ψ₂ = Ψ₂} {q = G.Zero} e1 e2) (r1 , r2) =
      now-subst ρ (λ Φ → ⌊ ⟦ Γ ↾ Φ ⟧ᶜ ⌋) (λ _ → ⌊ B ⌋) (λ Φ → gr ⟦ Γ ↾ Φ ⟧ᶜ) (λ _ → gr B) (sym (erase-arg-usage Ψ₂ Ψ₁)) (now-elab e2 r2)
    now-elab {Γ = Γ} (let' {Ψ₂ = Ψ₂} {q = G.One} {A = A} e1 e2) (r1 , r2) =
      now-∘ ρ (now-elab e2 r2) (now-∘ ρ (now-bindEnv ρ am {Γ = Γ} {Ψ = Ψ₂} {A = A} G.One) (now-pair ρ (now-restrict ρ am {Γ = Γ} _) (now-∘ ρ (now-elab e1 r1) (now-restrict ρ am {Γ = Γ} _))))
    now-elab {Γ = Γ} (let' {Ψ₂ = Ψ₂} {q = G.Many} {A = A} e1 e2) (r1 , r2) =
      now-∘ ρ (now-elab e2 r2) (now-∘ ρ (now-bindEnv ρ am {Γ = Γ} {Ψ = Ψ₂} {A = A} G.Many) (now-pair ρ (now-restrict ρ am {Γ = Γ} _) (now-∘ ρ (now-elab e1 r1) (now-restrict ρ am {Γ = Γ} _))))
    now-elab (int n) r = now-∘ ρ (now-top ρ (λ _ → tt) (λ x → _ , ≈-refl)) (now-terminal ρ)
    now-elab (float d) r = now-∘ ρ (now-top ρ (λ _ → tt) (λ x → _ , ≈-refl)) (now-terminal ρ)
    now-elab (num h o e) r = now-∘ ρ (now-num h o) (now-elab e r)
    now-elab (sigOp {A = A} name c) r = now-cod ρ (sym (⌊wk₀⌋ A)) (now-wkC c) (sigN name c r)
    now-elab {A = A} (closure name) r = now-∘ ρ (refN A name r) (now-terminal ρ)
    now-elab (poly name T) r = now-∘ ρ (polyN T name r) (now-terminal ρ)
    now-elab (closed e) r = now-∘ ρ (now-elab e r) (now-terminal ρ)
    now-elab (lift-morphism morph) r = now-curry ρ (now-∘ ρ (now-map ρ morph) (now-snd ρ))
    now-elab {Γ = Γ} (morph-app morph x) (rm , rx) = now-∘ ρ (now-map ρ morph) (now-∘ ρ (now-elab x rx) (now-restrict ρ am {Γ = Γ} _))
    now-elab {Γ = Γ} (cata wf alg) r = now-∘ ρ (now-cataM ρ wf am) (now-∘ ρ (now-elab alg r) (now-restrict ρ am {Γ = Γ} _))
    now-elab {Γ = Γ} (ana wf coalg) r = now-∘ ρ (now-anaM ρ wf am) (now-∘ ρ (now-elab coalg r) (now-restrict ρ am {Γ = Γ} _))
    now-elab {Γ = Γ} (loop {A = A} {B = B} round) r = now-∘ ρ (now-loopM ρ {A = A} {B = B} am) (now-∘ ρ (now-elab round r) (now-restrict ρ am {Γ = Γ} _))
