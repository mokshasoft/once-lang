-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson
------------------------------------------------------------------------
-- Once.LinCore.Bridge.Expr.Conversion — A CONVERSION means its coercion (`CoerceIR.coeIR`), by induction on the
-- subtyping derivation; where no `Void` is converted it means the identity (`rel-vf`), so the elaborator's
-- choice between the two (`runCoe-dec`) does not matter (`rel-coeD`, `rel-coeR`, `rel-coeRG`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)

module Once.LinCore.Bridge.Expr.Conversion (fmt : TargetNum) (ans : FFIAnswers) where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Relation.Binary.PropositionalEquality.Core using (cong; cong₂; subst; sym)
open import Agda.Builtin.Sigma using (_,_; fst; snd)
open import Data.Unit.Base using (tt)
import Data.Sum.Relation.Binary.Pointwise

import Once.Spec.Grade as G
open import Once.Spec.Type using (Ty; _+_)
open import Once.IRTy using (⌊_⌋)
import Once.IR as M
open import Once.Surface.Syntax
open import Once.Spec.Sub using (_<:_; sub-void; sub-var; sub-unit; sub-int; sub-float; sub-arr; sub-*; sub-+; sub-μ; sub-ν)
open import Once.Surface.CoerceIR using (coeIR; runCoe-dec; erase-eq; VoidFree; vf-void; vf-unit; vf-int; vf-float; vf-var; vf-μ; vf-ν; vf-arr; vf-prod; vf-sum)
open import Relation.Nullary using (Dec; yes; no)
open import Once.Denotation.DenotTrace using (evalᴰ; CallEnv)
open import Once.Denotation.ValueDomain using (⟦_⟧ᴰᴵ)

open import Once.LinCore.Core.Syntax fmt
open import Once.IR.Semantics.Iterative using (T∞; _>>=∞_)
open import Once.LinCore.Core.Meaning fmt ans
open Sem using (Lᶜ; cataC; travC)
open import Once.LinCore.Bridge.Expr.Translate fmt using (ty; apω; cast; coeL; coeR)
open import Once.LinCore.Bridge.IR.Translate fmt using (⟪_⟫; grade)
open import Once.IRTy using (IRTy; _⇛[_]_)
import Once.IRTy as I
open import Once.LinCore.Bridge.IR.Relation fmt ans using (W)
open import Once.LinCore.Events.Bisimilarity fmt ans using (_≈_; ≈-blk; ret-bind; bind-return; bind-assoc; ≈-refl; ≈-trans; ≈-sym; >>=-cong; _≈[_]_; ret≈R; >>=-congR; ≈-≈R; ≈R-≈; module _≈_; module _≈[_]_)
open _≈[_]_ using (blockR)
open _≈_ using (block≈)
open import Data.Sum using (inj₁; inj₂)

open import Once.LinCore.Bridge.Expr.Meaning fmt ans
open import Once.LinCore.Bridge.Expr.ContextParts fmt ans using (module RelU)
open import Once.LinCore.Bridge.Expr.ContextLaws fmt ans

module Conversion {L : Cx} (δ : Env L) (ρ : CallEnv) (am : M.AllocMode) where
  open RelM δ ρ
  open RelGen δ ρ am
  open RelClo δ ρ
  open RelU δ ρ am using (RelG; mkRelG; relGOf; rel-∘G)

  -- a term's codomain along an equation
  rel-cod : ∀ {X B B′ : IRTy} (e : B ≡ B′) {t : LTm L ⟪ X ⟫ ⟪ B ⟫} {t′ : M.IR X B}
          → Rel t t′ → Rel (cast refl (cong ⟪_⟫ e) t) (subst (M.IR X) e t′)
  rel-cod refl r = r

  rel-codG : ∀ {X : LTy} {Y B B′ : IRTy} {Ri : ⟦ X ⟧ → ⟦ Y ⟧ᴰᴵ → Set} (e : B ≡ B′) {t : LTm L X ⟪ B ⟫} {t′ : M.IR Y B}
           → RelG Ri (W B) t t′ → RelG Ri (W B′) (cast refl (cong ⟪_⟫ e) t) (subst (M.IR Y) e t′)
  rel-codG refl r = r

  rel-lcase : ∀ {A B C : IRTy} {f : LTm L ⟪ A ⟫ ⟪ C ⟫} {f′ : M.IR A C} {g : LTm L ⟪ B ⟫ ⟪ C ⟫} {g′ : M.IR B C}
            → Rel f f′ → Rel g g′ → Rel (lcase f g) (M.case f′ g′)
  rel-lcase rf rg = mkRel λ { (Data.Sum.Relation.Binary.Pointwise.inj₁ w) → relOf rf w ; (Data.Sum.Relation.Binary.Pointwise.inj₂ w) → relOf rg w }

  -- ★ A CONVERSION, along the subtyping derivation (`coeIR`)
  -- (the argument converted, the closure beside it)
  rel-arg : ∀ {F X X′ : IRTy} {f : LTm L ⟪ X′ ⟫ ⟪ X ⟫} {f′ : M.IR X′ X}
          → Rel f f′ → Rel (lid {A = ⟪ F ⟫} ⊗l f) M.⟨ M.fst {F} {X′} , f′ M.∘ M.snd ⟩
  rel-arg rf = mkRel λ { {Fv , x} {Fv′ , x′} (wF , wx) →
    ≈-≈R ret-bind (≈R-≈ (>>=-congR (relOf rf wx) (λ r → ret≈R (wF , r)))
                        (≈-sym (≈-trans ret-bind (>>=-cong ret-bind (λ _ → ≈-refl))))) }

  -- ★ D497: a coerced arrow's lent body (the closure read) means its owned body (the closure moved in)
  lent≈ : ∀ {g X X′ Y Y′} (f : LTm L X′ X) (h : LTm L Y Y′) (c : ⟦ Fn many g X Y ⟧) (a : ⟦ X′ ⟧)
        → Lᶜ δ (blift h ∘l bev {g = g} ∘l blift f) c a ≈ Lᶜ δ (h ∘l apω {g = g} ∘l (lid ⊗l f)) tt (c , a)
  lent≈ f h c a =
    ≈-sym (≈-blk refl (>>=-cong (≈-trans (bind-assoc (Lᶜ δ f tt a) _ _) (>>=-cong ≈-refl (λ b → ret-bind))) (λ _ → ≈-refl)))

  rel-coeL : ∀ {m} {A B : Ty m} (p : A <: B) → Rel (coeL {L} p) (coeIR p)
  rel-coeL sub-void   = rel-zero
  rel-coeL sub-unit   = rel-id
  rel-coeL sub-int    = rel-id
  rel-coeL sub-float  = rel-id
  -- (D497: the coerced arrow reads the closure it holds; its lent body means the owned one)
  rel-coeL (sub-arr {q = G.Zero} {π = π} {π′ = π′} a b r) =
    rel-cloL π′ _ (λ w wa → relOf (rel-∘ (rel-coeL b) (rel-apω {π = π})) (w , wa))
  rel-coeL (sub-arr {q = G.One}  {π = π} {π′ = π′} a b r) =
    rel-cloL π′ _ (λ {x} w {a₀} wa → ≈-≈R (lent≈ (coeL a) (coeL b) x a₀)
                                      (relOf (rel-∘ (rel-coeL b) (rel-∘ (rel-apω {π = π}) (rel-arg (rel-coeL a)))) (w , wa)))
  rel-coeL (sub-arr {q = G.Many} {π = π} {π′ = π′} a b r) =
    rel-cloL π′ _ (λ {x} w {a₀} wa → ≈-≈R (lent≈ (coeL a) (coeL b) x a₀)
                                      (relOf (rel-∘ (rel-coeL b) (rel-∘ (rel-apω {π = π}) (rel-arg (rel-coeL a)))) (w , wa)))
  rel-coeL (sub-* a b) = mkRel λ { {x , y} {x′ , y′} (wx , wy) →
    ≈R-≈ (>>=-congR (relOf (rel-coeL a) wx) (λ r → >>=-congR (relOf (rel-coeL b) wy) (λ r′ → ret≈R (r , r′))))
         (≈-sym (>>=-cong ret-bind (λ _ → >>=-cong ret-bind (λ _ → ≈-refl)))) }
  rel-coeL (sub-+ a b) = rel-lcase (rel-∘ rel-inl (rel-coeL a)) (rel-∘ rel-inr (rel-coeL b))
  rel-coeL sub-μ      = rel-id
  rel-coeL (sub-ν _)  = rel-id
  rel-coeL sub-var    = rel-id

  -- ★ … which is the identity where no `Void` is converted (`CoerceIR.erase-eq`): an arrow re-wrapped applies as
  -- the arrow does
  private
    vfArr : ∀ {π} {X X′ Y Y′ : IRTy} (e₁ : X′ ≡ X) (e₂ : Y ≡ Y′) {ca : LTm L ⟪ X′ ⟫ ⟪ X ⟫} {cb : LTm L ⟪ Y ⟫ ⟪ Y′ ⟫} {γ : Gd (grade π) (blift cb ∘l bev {g = grade π} ∘l blift ca)}
          → Rel ca (subst (M.IR X′) e₁ M.id) → Rel cb (subst (M.IR Y) e₂ M.id)
          → Rel (llamω (blift cb ∘l bev {g = grade π} ∘l blift ca) γ) (subst (M.IR (X ⇛[ π ] Y)) (cong₂ (λ x y → x ⇛[ π ] y) (sym e₁) e₂) M.id)
    vfArr {π} {X} {Y = Y} refl refl {ca} {cb} {γ} ra rb = mkRel λ w →
      relOf (rel-cloL π {b′ = M.apply {X} {Y} {π}} γ
              (λ {x} wf {a₀} wa → ≈-≈R (lent≈ ca cb x a₀)
                 (≈R-≈ (relOf (rel-∘ rb (rel-∘ (rel-apω {π = π}) (rel-arg ra))) (wf , wa))
                       (≈-trans bind-return (bind-pure (≈-trans ret-bind (≈-trans (>>=-cong ret-bind (λ _ → ≈-refl)) ret-bind))))))) w

    vfArr₀ : ∀ {π} {Y Y′ : IRTy} (e₂ : Y ≡ Y′) {cb : LTm L ⟪ Y ⟫ ⟪ Y′ ⟫} {γ : Gd (grade π) (blift cb ∘l bev {g = grade π} {One})}
           → Rel cb (subst (M.IR Y) e₂ M.id)
           → Rel (llamω (blift cb ∘l bev {g = grade π} {One}) γ) (subst (M.IR (I.Unit ⇛[ π ] Y)) (cong (I.Unit ⇛[ π ]_) e₂) M.id)
    vfArr₀ {π} {Y} refl {cb} {γ} rb = mkRel λ w →
      relOf (rel-cloL π {b′ = M.apply {I.Unit} {Y} {π}} γ
              (λ wf wa → ≈R-≈ (relOf (rel-∘ rb (rel-apω {π = π})) (wf , wa)) bind-return)) w

    vfPair : ∀ {X X′ Y Y′ : IRTy} (e₁ : X ≡ X′) (e₂ : Y ≡ Y′) {ca : LTm L ⟪ X ⟫ ⟪ X′ ⟫} {cb : LTm L ⟪ Y ⟫ ⟪ Y′ ⟫}
           → Rel ca (subst (M.IR X) e₁ M.id) → Rel cb (subst (M.IR Y) e₂ M.id)
           → Rel (ca ⊗l cb) (subst (M.IR (X I.* Y)) (cong₂ I._*_ e₁ e₂) M.id)
    vfPair refl refl ra rb = mkRel λ { (wx , wy) →
      ≈R-≈ (>>=-congR (relOf ra wx) (λ r → >>=-congR (relOf rb wy) (λ r′ → ret≈R (r , r′)))) (≈-trans ret-bind ret-bind) }

    vfSum : ∀ {X X′ Y Y′ : IRTy} (e₁ : X ≡ X′) (e₂ : Y ≡ Y′) {ca : LTm L ⟪ X ⟫ ⟪ X′ ⟫} {cb : LTm L ⟪ Y ⟫ ⟪ Y′ ⟫}
          → Rel ca (subst (M.IR X) e₁ M.id) → Rel cb (subst (M.IR Y) e₂ M.id)
          → Rel (lcase (linl ∘l ca) (linr ∘l cb)) (subst (M.IR (X I.+ Y)) (cong₂ I._+_ e₁ e₂) M.id)
    vfSum refl refl ra rb = mkRel λ { (Data.Sum.Relation.Binary.Pointwise.inj₁ w) → ≈R-≈ (relOf (rel-∘ rel-inl ra) w) ret-bind
                                    ; (Data.Sum.Relation.Binary.Pointwise.inj₂ w) → ≈R-≈ (relOf (rel-∘ rel-inr rb) w) ret-bind }

  rel-vf : ∀ {m} {A B : Ty m} (p : A <: B) (vf : VoidFree p) → Rel (coeL {L} p) (subst (M.IR ⌊ A ⌋) (erase-eq p vf) M.id)
  rel-vf _ vf-void  = mkRel λ { {()} }
  rel-vf _ vf-unit  = rel-id
  rel-vf _ vf-int   = rel-id
  rel-vf _ vf-float = rel-id
  rel-vf _ vf-var   = rel-id
  rel-vf _ vf-μ     = rel-id
  rel-vf _ vf-ν     = rel-id
  rel-vf (sub-arr {q = G.Zero} a b r) (vf-arr va vb) = vfArr₀ (erase-eq b vb) (rel-vf b vb)
  rel-vf (sub-arr {q = G.One}  a b r) (vf-arr va vb) = vfArr (erase-eq a va) (erase-eq b vb) (rel-vf a va) (rel-vf b vb)
  rel-vf (sub-arr {q = G.Many} a b r) (vf-arr va vb) = vfArr (erase-eq a va) (erase-eq b vb) (rel-vf a va) (rel-vf b vb)
  rel-vf (sub-* a b) (vf-prod va vb) = vfPair (erase-eq a va) (erase-eq b vb) (rel-vf a va) (rel-vf b vb)
  rel-vf (sub-+ a b) (vf-sum va vb)  = vfSum (erase-eq a va) (erase-eq b vb) (rel-vf a va) (rel-vf b vb)

  -- … so the conversion applied, whatever the elaborator decides, means its coercion
  rel-coeD : ∀ {m} {Z : IRTy} {A B : Ty m} (p : A <: B) (d : Dec (VoidFree p)) {mc : T∞ ⟦ ty A ⟧} (t′ : M.IR Z ⌊ A ⌋) z
           → mc ≈[ W ⌊ A ⌋ ] evalᴰ fmt ρ t′ z → (mc >>=∞ Lᶜ δ (coeL p) tt) ≈[ W ⌊ B ⌋ ] evalᴰ fmt ρ (runCoe-dec p d t′) z
  rel-coeD p (no _)   t′ z h = >>=-congR h (relOf (rel-coeL p))
  rel-coeD p (yes vf) t′ z h = ≈R-≈ (>>=-congR h (relOf (rel-vf p vf))) (sub-id (erase-eq p vf) t′ z)
    where
      sub-id : ∀ {Z Y Y′ : IRTy} (e : Y ≡ Y′) (t : M.IR Z Y) z → (evalᴰ fmt ρ t z >>=∞ evalᴰ fmt ρ (subst (M.IR Y) e M.id)) ≈ evalᴰ fmt ρ (subst (M.IR Z) e t) z
      sub-id refl t z = bind-return

  rel-coeR : ∀ {m} {Z : IRTy} {A B : Ty m} (p : A <: B) (d : Dec (VoidFree p)) {t : LTm L ⟪ Z ⟫ (ty A)} {t′ : M.IR Z ⌊ A ⌋}
           → Rel t t′ → Rel (coeR p d t) (runCoe-dec p d t′)
  rel-coeR p (yes vf) r = rel-cod (erase-eq p vf) r
  rel-coeR p (no _)   r = rel-∘ (rel-coeL p) r


  -- ★ D518: the same over any input relation (a restricted context)

  rel-coeRG : ∀ {m} {X : LTy} {Z : IRTy} {Ri : ⟦ X ⟧ → ⟦ Z ⟧ᴰᴵ → Set} {A B : Ty m} (p : A <: B) (d : Dec (VoidFree p))
                {t : LTm L X (ty A)} {t′ : M.IR Z ⌊ A ⌋}
            → RelG Ri (W ⌊ A ⌋) t t′ → RelG Ri (W ⌊ B ⌋) (coeR p d t) (runCoe-dec p d t′)
  rel-coeRG p (yes vf) r = rel-codG (erase-eq p vf) r
  rel-coeRG p (no _)   r = rel-∘G (rel-coeL p) r
