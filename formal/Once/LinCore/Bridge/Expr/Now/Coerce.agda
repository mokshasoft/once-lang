-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson
------------------------------------------------------------------------
-- Once.LinCore.Bridge.Expr.Now.Coerce — plan 0.159 imf-cl: A COERCION KEEPS THE RELATION.
--
-- `coeIR` by the derivation (an arrow's argument contravariantly, `wrapArr`); a void-free one is the identity
-- on values, so the relation moves along `erase-eq` (`now-vf`) — a stream's grade may only rise, a pure one
-- read as acting. A SigOp's concrete type read over type variables (`⌊wk₀⌋`) likewise (`now-wkC`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)

module Once.LinCore.Bridge.Expr.Now.Coerce (fmt : TargetNum) (ans : FFIAnswers) where

open import Data.Unit.Base using (⊤; tt)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Relation.Binary.PropositionalEquality.Core using (subst; sym; cong; cong₂)
open import Relation.Nullary using (Dec; yes; no)
import Once.Spec.Grade as G
open import Once.Spec.Type using (Ty; Type)
open import Once.Spec.Sub using (_<:_; sub-void; sub-var; sub-unit; sub-int; sub-float; sub-arr; sub-*; sub-+; sub-μ; sub-ν)
open import Once.Type.Core using (wk₀)
open import Once.Type.Concrete using (IsConcrete; con-base; con-fun)
open import Once.IRTy using (IRTy; ⌊_⌋; ⌊wk₀⌋)
import Once.IRTy as I
open import Once.IRTy.WF using (base-⌊⌋)
import Once.IR as M
open import Once.Denotation.ValueDomain using (⟦_⟧ᴰᴵ)
open import Once.Denotation.DenotTrace using (CallEnv)
open import Once.Surface.CoerceIR using (coeIR; runCoe-dec; VoidFree; erase-eq; vf-void; vf-unit; vf-int; vf-float; vf-var; vf-arr; vf-prod; vf-sum; vf-μ; vf-ν)
open import Once.LinCore.Events.Bisimilarity fmt ans using (≈-refl)
open import Once.LinCore.Bridge.Expr.Now fmt ans
  using (Gr; gr; Now; NowT; nowT; now-id; now-∘; now-pair; now-fst; now-snd; now-inl; now-inr; now-case; now-initial; now-apply; now-app;
         now-curry; now-curryᵖ; now-cod)
open import Once.LinCore.Bridge.Expr.Now.Fold fmt ans using (now-base)
open import Once.LinCore.Bridge.Expr.Now.Stream fmt ans using (subᴵ⁺-inl; subᴵ⁺-inr; subᴵ⁺-pair)

------------------------------------------------------------------------
-- An arrow moved along its objects' equations (the argument contravariantly)
------------------------------------------------------------------------

-- the same arrow at weaker grades
arr-mono : ∀ π {X Y : IRTy} {gx gx′ gy gy′} (f : ⟦ X I.⇛[ π ] Y ⟧ᴰᴵ)
         → (∀ a → Now X gx′ a → Now X gx a) → (∀ b → Now Y gy b → Now Y gy′ b)
         → Now (X I.⇛[ π ] Y) (gx , gy) f → Now (X I.⇛[ π ] Y) (gx′ , gy′) f
arr-mono G.pure f ta tb nf = λ a na → let r = nf a (ta a na) in proj₁ r , proj₁ (proj₂ r) , tb _ (proj₂ (proj₂ r))
arr-mono G.act  f ta tb nf = tt
arr-mono G.eff  f ta tb nf = tt

arr-vf : ∀ π {X X′ Y Y′ : IRTy} (p : X′ ≡ X) (q : Y ≡ Y′) {gx gx′ gy gy′} (f : ⟦ X I.⇛[ π ] Y ⟧ᴰᴵ)
       → (∀ a → Now X′ gx′ a → Now X gx (subst ⟦_⟧ᴰᴵ p a)) → (∀ b → Now Y gy b → Now Y′ gy′ (subst ⟦_⟧ᴰᴵ q b))
       → Now (X I.⇛[ π ] Y) (gx , gy) f → Now (X′ I.⇛[ π ] Y′) (gx′ , gy′) (subst ⟦_⟧ᴰᴵ (cong₂ (λ x y → x I.⇛[ π ] y) (sym p) q) f)
arr-vf π refl refl f ta tb nf = arr-mono π f ta tb nf

arr-vf₀ : ∀ π {Y Y′ : IRTy} (q : Y ≡ Y′) {gy gy′} (f : ⟦ I.Unit I.⇛[ π ] Y ⟧ᴰᴵ)
        → (∀ b → Now Y gy b → Now Y′ gy′ (subst ⟦_⟧ᴰᴵ q b))
        → Now (I.Unit I.⇛[ π ] Y) (tt , gy) f → Now (I.Unit I.⇛[ π ] Y′) (tt , gy′) (subst ⟦_⟧ᴰᴵ (cong (I.Unit I.⇛[ π ]_) q) f)
arr-vf₀ π refl f tb nf = arr-mono π f (λ a n → n) tb nf

arr-sym : ∀ π {X X′ Y Y′ : IRTy} (p : X′ ≡ X) (q : Y′ ≡ Y) {gx gx′ gy gy′} (f : ⟦ X I.⇛[ π ] Y ⟧ᴰᴵ)
        → (∀ a → Now X′ gx′ a → Now X gx (subst ⟦_⟧ᴰᴵ p a)) → (∀ b → Now Y gy b → Now Y′ gy′ (subst ⟦_⟧ᴰᴵ (sym q) b))
        → Now (X I.⇛[ π ] Y) (gx , gy) f → Now (X′ I.⇛[ π ] Y′) (gx′ , gy′) (subst ⟦_⟧ᴰᴵ (sym (cong₂ (λ x y → x I.⇛[ π ] y) p q)) f)
arr-sym π refl refl f ta tb nf = arr-mono π f ta tb nf

arr-sym₀ : ∀ π {X X′ Y Y′ : IRTy} (p : X′ ≡ X) (q : Y′ ≡ Y) {gy gy′} (f : ⟦ I.Unit I.⇛[ π ] Y ⟧ᴰᴵ)
         → (∀ b → Now Y gy b → Now Y′ gy′ (subst ⟦_⟧ᴰᴵ (sym q) b))
         → Now (I.Unit I.⇛[ π ] Y) (tt , gy) f → Now (I.Unit I.⇛[ π ] Y′) (tt , gy′) (subst ⟦_⟧ᴰᴵ (sym (cong₂ (λ x y → I.Unit I.⇛[ π ] y) p q)) f)
arr-sym₀ π refl refl f tb nf = arr-mono π f (λ a n → n) tb nf

------------------------------------------------------------------------
-- A void-free coercion: the identity on values
------------------------------------------------------------------------

now-vf : ∀ {m} {A B : Ty m} (p : A <: B) (vf : VoidFree p) (v : ⟦ ⌊ A ⌋ ⟧ᴰᴵ) → Now ⌊ A ⌋ (gr A) v → Now ⌊ B ⌋ (gr B) (subst ⟦_⟧ᴰᴵ (erase-eq p vf) v)
now-vf _ vf-void  v n = n
now-vf _ vf-unit  v n = n
now-vf _ vf-int   v n = n
now-vf _ vf-float v n = n
now-vf _ vf-var   v n = n
now-vf _ vf-μ     v n = n
now-vf (sub-ν G.⊑-pure) vf-ν v n = n
now-vf (sub-ν G.⊑-pa)   vf-ν v n = tt
now-vf (sub-ν G.⊑-act)  vf-ν v n = tt
now-vf (sub-arr {q = G.Zero} {π = π} a b _) (vf-arr va vb) f n = arr-vf₀ π (erase-eq b vb) f (now-vf b vb) n
now-vf (sub-arr {q = G.One}  {π = π} a b _) (vf-arr va vb) f n = arr-vf π (erase-eq a va) (erase-eq b vb) f (now-vf a va) (now-vf b vb) n
now-vf (sub-arr {q = G.Many} {π = π} a b _) (vf-arr va vb) f n = arr-vf π (erase-eq a va) (erase-eq b vb) f (now-vf a va) (now-vf b vb) n
now-vf {B = B} (sub-* a b) (vf-prod va vb) (x , y) (nx , ny) =
  subst (Now ⌊ B ⌋ (gr B)) (sym (subᴵ⁺-pair (erase-eq a va) (erase-eq b vb) x y)) (now-vf a va x nx , now-vf b vb y ny)
now-vf {B = B} (sub-+ a b) (vf-sum va vb) (inj₁ x) n =
  subst (Now ⌊ B ⌋ (gr B)) (sym (subᴵ⁺-inl (erase-eq a va) (erase-eq b vb) x)) (now-vf a va x n)
now-vf {B = B} (sub-+ a b) (vf-sum va vb) (inj₂ y) n =
  subst (Now ⌊ B ⌋ (gr B)) (sym (subᴵ⁺-inr (erase-eq a va) (erase-eq b vb) y)) (now-vf b vb y n)

-- a concrete type read over type variables (a SigOp's, `Surface.Elaborate`'s `sigOp`): base arguments and results
now-wkC : ∀ {m} {A : Type} (c : IsConcrete A) (v : ⟦ ⌊ A ⌋ ⟧ᴰᴵ) → Now ⌊ A ⌋ (gr A) v → Now ⌊ wk₀ {m} A ⌋ (gr (wk₀ {m} A)) (subst ⟦_⟧ᴰᴵ (sym (⌊wk₀⌋ A)) v)
now-wkC {m} {A} (con-base ib) v n = now-base (subst I.IsBaseTypeI (sym (⌊wk₀⌋ {m} A)) (base-⌊⌋ ib)) _ _
now-wkC {m} (con-fun {Dom} {Cod} {G.mk-kind G.Zero π} bD bC) f n =
  arr-sym₀ π (⌊wk₀⌋ {m} Dom) (⌊wk₀⌋ {m} Cod) f (λ b nb → now-base (subst I.IsBaseTypeI (sym (⌊wk₀⌋ {m} Cod)) (base-⌊⌋ bC)) _ _) n
now-wkC {m} (con-fun {Dom} {Cod} {G.mk-kind G.One π} bD bC) f n =
  arr-sym π (⌊wk₀⌋ {m} Dom) (⌊wk₀⌋ {m} Cod) f (λ a na → now-base (base-⌊⌋ bD) _ _) (λ b nb → now-base (subst I.IsBaseTypeI (sym (⌊wk₀⌋ {m} Cod)) (base-⌊⌋ bC)) _ _) n
now-wkC {m} (con-fun {Dom} {Cod} {G.mk-kind G.Many π} bD bC) f n =
  arr-sym π (⌊wk₀⌋ {m} Dom) (⌊wk₀⌋ {m} Cod) f (λ a na → now-base (base-⌊⌋ bD) _ _) (λ b nb → now-base (subst I.IsBaseTypeI (sym (⌊wk₀⌋ {m} Cod)) (base-⌊⌋ bC)) _ _) n

------------------------------------------------------------------------
-- Coercions
------------------------------------------------------------------------

module _ (ρ : CallEnv) where

  now-coe : ∀ {m} {A B : Ty m} (c : A <: B) → NowT ρ (gr A) (gr B) (coeIR c)
  now-coe sub-void  = now-initial ρ
  now-coe sub-var   = now-id ρ
  now-coe sub-unit  = now-id ρ
  now-coe sub-int   = now-id ρ
  now-coe sub-float = now-id ρ
  now-coe (sub-arr {q = G.Zero} a b G.⊑-pure) = now-curry ρ (now-∘ ρ (now-coe b) (now-apply ρ))
  now-coe (sub-arr {q = G.Zero} a b G.⊑-pa)   = now-curryᵖ ρ tt
  now-coe (sub-arr {q = G.Zero} a b G.⊑-pe)   = now-curryᵖ ρ tt
  now-coe (sub-arr {q = G.Zero} a b G.⊑-act)  = now-curryᵖ ρ tt
  now-coe (sub-arr {q = G.Zero} a b G.⊑-ae)   = now-curryᵖ ρ tt
  now-coe (sub-arr {q = G.Zero} a b G.⊑-eff)  = now-curryᵖ ρ tt
  now-coe (sub-arr {q = G.One} a b G.⊑-pure)  = now-curry ρ (now-∘ ρ (now-coe b) (now-app ρ (now-fst ρ) (now-∘ ρ (now-coe a) (now-snd ρ))))
  now-coe (sub-arr {q = G.One} a b G.⊑-pa)    = now-curryᵖ ρ tt
  now-coe (sub-arr {q = G.One} a b G.⊑-pe)    = now-curryᵖ ρ tt
  now-coe (sub-arr {q = G.One} a b G.⊑-act)   = now-curryᵖ ρ tt
  now-coe (sub-arr {q = G.One} a b G.⊑-ae)    = now-curryᵖ ρ tt
  now-coe (sub-arr {q = G.One} a b G.⊑-eff)   = now-curryᵖ ρ tt
  now-coe (sub-arr {q = G.Many} a b G.⊑-pure) = now-curry ρ (now-∘ ρ (now-coe b) (now-app ρ (now-fst ρ) (now-∘ ρ (now-coe a) (now-snd ρ))))
  now-coe (sub-arr {q = G.Many} a b G.⊑-pa)   = now-curryᵖ ρ tt
  now-coe (sub-arr {q = G.Many} a b G.⊑-pe)   = now-curryᵖ ρ tt
  now-coe (sub-arr {q = G.Many} a b G.⊑-act)  = now-curryᵖ ρ tt
  now-coe (sub-arr {q = G.Many} a b G.⊑-ae)   = now-curryᵖ ρ tt
  now-coe (sub-arr {q = G.Many} a b G.⊑-eff)  = now-curryᵖ ρ tt
  now-coe (sub-* a b) = now-pair ρ (now-∘ ρ (now-coe a) (now-fst ρ)) (now-∘ ρ (now-coe b) (now-snd ρ))
  now-coe (sub-+ a b) = now-case ρ (now-∘ ρ (now-inl ρ) (now-coe a)) (now-∘ ρ (now-inr ρ) (now-coe b))
  now-coe sub-μ       = now-id ρ
  now-coe (sub-ν G.⊑-pure) = now-id ρ
  now-coe (sub-ν G.⊑-pa)   = nowT λ x n → x , ≈-refl , tt
  now-coe (sub-ν G.⊑-act)  = nowT λ x n → x , ≈-refl , tt

  -- ★ the elaborator's coercion (`CoerceIR.runCoe-dec`)
  now-runCoe : ∀ {m} {A B : Ty m} {Z : IRTy} {gz : Gr Z} (p : A <: B) (d : Dec (VoidFree p)) {t : M.IR Z ⌊ A ⌋}
             → NowT ρ gz (gr A) t → NowT ρ gz (gr B) (runCoe-dec p d t)
  now-runCoe p (yes vf) nt = now-cod ρ (erase-eq p vf) (now-vf p vf) nt
  now-runCoe p (no _)   nt = now-∘ ρ (now-coe p) nt
