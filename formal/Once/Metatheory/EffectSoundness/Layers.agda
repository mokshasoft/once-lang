-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Metatheory.EffectSoundness.Layers — the silence predicate across a
-- functor's layer (D753 amended).
--
-- The recursion schemes move a layer between the source type `⟦ F ⟧F A`, the
-- IR's `⟦ ⌊F⌋ ⟧TI ⌊A⌋` and the semantic functors (`⟦_⟧F`, `⟦_⟧SF`), through
-- `⌊⟧T-commute`, `⌈⟧TI-commute` and the coercions. Silence crosses all of
-- them: a layer is silent exactly when its recursive positions are (its
-- constants are first-order). Three directions, one per scheme:
--
--   * `q-in`  — a fold's layer of silent results is a silent algebra input;
--   * `q-out` — a pure stream's forced layer is a silent `⟦ F ⟧F (ν F pure)`;
--   * `q-ana` — a silent coalgebra output is a layer of silent seeds.
--
-- And the two runs: `seqF-quiet` (a layer of silent runs sequences
-- silently) and `qs-ana` (a pure coalgebra unfolds to a pure stream,
-- coinductively).
------------------------------------------------------------------------

module Once.Metatheory.EffectSoundness.Layers where

open import Data.Unit using (tt)
open import Data.Product using (_×_; _,_)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst; cong; cong₂)

open import Once.Spec.Grade using (pureᶠ)
import Once.Spec.Type as T
open import Once.Spec.Type using (Ty; Type; Fun; KCtx; WFFun; wf-K; wf-Id; wf-⊕; wf-⊗; ν)
open import Once.IRTy using (IRTy; ⌊_⌋; ⌈_⌉; ⌈_⌉F; eraseF; _+_; _*_; ⟦_⟧TI; ν-type; ⌊⟧T-commute; ⌈⟧TI-commute)
open import Once.IRTy.WF using (wf-⌈⌉; wf-⌊⌋)
open import Once.Denotation.ValueDomain using (⟦_⟧ᴰ; ⟦_⟧ᴰᴵ; coerce-functor-D; coerce-functor⁻¹-D)
open import Once.Denotation.ValueRel using (FRel; fr-K; fr-Id; fr-inl; fr-inr; fr-pair; SRel)
open import Once.IR.Semantics.Iterative using (T∞; return∞; _>>=∞_; seqF∞)
open import Once.IR.Semantics.StreamInf using (νᴵ; anaᴵ; anaRun; anaBlock; mapAnaᴵ)
open import Once.Spec.Polynomial using (SFunctor; SId; SK; _S⊕_; _S⊗_; ⟦_⟧SF)
open import Once.IR.Semantics.FunctorMeaning using (translateF)
open import Once.Spec.Word using (Carrier)
open import Once.IR.Semantics.Value Carrier Carrier using (⟦_⟧F; coerce-ν-out; coerce-ν-in)
open import Once.Metatheory.EffectSoundness.Predicate

------------------------------------------------------------------------
-- 1. The transports of a sum's and a product's layer.
------------------------------------------------------------------------

private
  ⟦_⟧ᵀ : Type → Set
  ⟦ A ⟧ᵀ = ⟦ A ⟧ᴰ

  -- source-to-IR, a sum
  push⊎₁ : ∀ {X₁ X₂ Y₁ Y₂ : IRTy} {S₁ S₂ : Type} (c₁ : ⌈ X₁ ⌉ ≡ S₁) (c₂ : ⌈ X₂ ⌉ ≡ S₂) (d₁ : Y₁ ≡ X₁) (d₂ : Y₂ ≡ X₂) (y : ⟦ S₁ ⟧ᵀ)
         → subst ⟦_⟧ᴰᴵ (sym (cong₂ _+_ d₁ d₂)) (subst ⟦_⟧ᵀ (sym (cong₂ T._+_ c₁ c₂)) (inj₁ y))
           ≡ inj₁ (subst ⟦_⟧ᴰᴵ (sym d₁) (subst ⟦_⟧ᵀ (sym c₁) y))
  push⊎₁ refl refl refl refl y = refl

  push⊎₂ : ∀ {X₁ X₂ Y₁ Y₂ : IRTy} {S₁ S₂ : Type} (c₁ : ⌈ X₁ ⌉ ≡ S₁) (c₂ : ⌈ X₂ ⌉ ≡ S₂) (d₁ : Y₁ ≡ X₁) (d₂ : Y₂ ≡ X₂) (y : ⟦ S₂ ⟧ᵀ)
         → subst ⟦_⟧ᴰᴵ (sym (cong₂ _+_ d₁ d₂)) (subst ⟦_⟧ᵀ (sym (cong₂ T._+_ c₁ c₂)) (inj₂ y))
           ≡ inj₂ (subst ⟦_⟧ᴰᴵ (sym d₂) (subst ⟦_⟧ᵀ (sym c₂) y))
  push⊎₂ refl refl refl refl y = refl

  push× : ∀ {X₁ X₂ Y₁ Y₂ : IRTy} {S₁ S₂ : Type} (c₁ : ⌈ X₁ ⌉ ≡ S₁) (c₂ : ⌈ X₂ ⌉ ≡ S₂) (d₁ : Y₁ ≡ X₁) (d₂ : Y₂ ≡ X₂) (x : ⟦ S₁ ⟧ᵀ) (y : ⟦ S₂ ⟧ᵀ)
        → subst ⟦_⟧ᴰᴵ (sym (cong₂ _*_ d₁ d₂)) (subst ⟦_⟧ᵀ (sym (cong₂ T._*_ c₁ c₂)) (x , y))
          ≡ (subst ⟦_⟧ᴰᴵ (sym d₁) (subst ⟦_⟧ᵀ (sym c₁) x) , subst ⟦_⟧ᴰᴵ (sym d₂) (subst ⟦_⟧ᵀ (sym c₂) y))
  push× refl refl refl refl x y = refl

  -- IR-to-source, a sum
  pull⊎₁ : ∀ {X₁ X₂ Y₁ Y₂ : IRTy} {S₁ S₂ : Type} (c₁ : ⌈ X₁ ⌉ ≡ S₁) (c₂ : ⌈ X₂ ⌉ ≡ S₂) (d₁ : Y₁ ≡ X₁) (d₂ : Y₂ ≡ X₂) (y : ⟦ Y₁ ⟧ᴰᴵ)
         → subst ⟦_⟧ᵀ (cong₂ T._+_ c₁ c₂) (subst ⟦_⟧ᴰᴵ (cong₂ _+_ d₁ d₂) (inj₁ y))
           ≡ inj₁ (subst ⟦_⟧ᵀ c₁ (subst ⟦_⟧ᴰᴵ d₁ y))
  pull⊎₁ refl refl refl refl y = refl

  pull⊎₂ : ∀ {X₁ X₂ Y₁ Y₂ : IRTy} {S₁ S₂ : Type} (c₁ : ⌈ X₁ ⌉ ≡ S₁) (c₂ : ⌈ X₂ ⌉ ≡ S₂) (d₁ : Y₁ ≡ X₁) (d₂ : Y₂ ≡ X₂) (y : ⟦ Y₂ ⟧ᴰᴵ)
         → subst ⟦_⟧ᵀ (cong₂ T._+_ c₁ c₂) (subst ⟦_⟧ᴰᴵ (cong₂ _+_ d₁ d₂) (inj₂ y))
           ≡ inj₂ (subst ⟦_⟧ᵀ c₂ (subst ⟦_⟧ᴰᴵ d₂ y))
  pull⊎₂ refl refl refl refl y = refl

  pull× : ∀ {X₁ X₂ Y₁ Y₂ : IRTy} {S₁ S₂ : Type} (c₁ : ⌈ X₁ ⌉ ≡ S₁) (c₂ : ⌈ X₂ ⌉ ≡ S₂) (d₁ : Y₁ ≡ X₁) (d₂ : Y₂ ≡ X₂) (x : ⟦ Y₁ ⟧ᴰᴵ) (y : ⟦ Y₂ ⟧ᴰᴵ)
        → subst ⟦_⟧ᵀ (cong₂ T._*_ c₁ c₂) (subst ⟦_⟧ᴰᴵ (cong₂ _*_ d₁ d₂) (x , y))
          ≡ (subst ⟦_⟧ᵀ c₁ (subst ⟦_⟧ᴰᴵ d₁ x) , subst ⟦_⟧ᵀ c₂ (subst ⟦_⟧ᴰᴵ d₂ y))
  pull× refl refl refl refl x y = refl

------------------------------------------------------------------------
-- 2. A FOLD's layer: silent results make a silent algebra input.
------------------------------------------------------------------------

-- the layer the fold's algebra receives (`DenotTrace.cata-ev-algᴰ`, then `Elaborate.cataM`'s cast)
trIn : ∀ {m} {Δ : KCtx m} {G : Fun m} (wG : WFFun Δ G) (A : Ty m) → ⟦ ⌈ eraseF G ⌉F ⟧F ⟦ ⌈ ⌊ A ⌋ ⌉ ⟧ᴰ → ⟦ ⌊ T.⟦ G ⟧F A ⌋ ⟧ᴰᴵ
trIn {G = G} wG A l =
  subst ⟦_⟧ᴰᴵ (sym (⌊⟧T-commute G A))
    (subst ⟦_⟧ᵀ (sym (⌈⟧TI-commute (eraseF G) ⌊ A ⌋)) (coerce-functor⁻¹-D (wf-⌈⌉ (wf-⌊⌋ wG)) ⌈ ⌊ A ⌋ ⌉ l))

q-in : ∀ {m} {Δ : KCtx m} {G : Fun m} (wG : WFFun Δ G) (A : Ty m) (l : ⟦ ⌈ eraseF G ⌉F ⟧F ⟦ ⌈ ⌊ A ⌋ ⌉ ⟧ᴰ)
     → FRel (λ x _ → Q A x) ⌈ eraseF G ⌉F l l → Q (T.⟦ G ⟧F A) (trIn wG A l)
q-in (wf-K b)      A l       _             = q-base b _
q-in wf-Id         A l       (fr-Id q)     = q
q-in {G = G₁ T.⊕ G₂} (wf-⊕ w₁ w₂) A (inj₁ x) (fr-inl r) =
  subst (Q (T.⟦ G₁ T.⊕ G₂ ⟧F A))
        (sym (push⊎₁ (⌈⟧TI-commute (eraseF G₁) ⌊ A ⌋) (⌈⟧TI-commute (eraseF G₂) ⌊ A ⌋) (⌊⟧T-commute G₁ A) (⌊⟧T-commute G₂ A) _))
        (q-in w₁ A x r)
q-in {G = G₁ T.⊕ G₂} (wf-⊕ w₁ w₂) A (inj₂ y) (fr-inr r) =
  subst (Q (T.⟦ G₁ T.⊕ G₂ ⟧F A))
        (sym (push⊎₂ (⌈⟧TI-commute (eraseF G₁) ⌊ A ⌋) (⌈⟧TI-commute (eraseF G₂) ⌊ A ⌋) (⌊⟧T-commute G₁ A) (⌊⟧T-commute G₂ A) _))
        (q-in w₂ A y r)
q-in {G = G₁ T.⊗ G₂} (wf-⊗ w₁ w₂) A (x , y) (fr-pair r s) =
  subst (Q (T.⟦ G₁ T.⊗ G₂ ⟧F A))
        (sym (push× (⌈⟧TI-commute (eraseF G₁) ⌊ A ⌋) (⌈⟧TI-commute (eraseF G₂) ⌊ A ⌋) (⌊⟧T-commute G₁ A) (⌊⟧T-commute G₂ A) _ _))
        (q-in w₁ A x r , q-in w₂ A y s)

-- a layer of silent runs sequences silently (`seqF∞`)
seqF-quiet : ∀ {m} (G : Fun m) {X : Set} {P : X → Set} {l l′ : ⟦ G ⟧F (T∞ X)}
           → FRel (λ a _ → Quiet P a) G l l′ → Quiet (λ v → FRel (λ x _ → P x) G v v) (seqF∞ G l)
seqF-quiet (T.K A)   fr-K          = quiet-ret fr-K
seqF-quiet T.Id      (fr-Id q)     = quiet-map fr-Id q
seqF-quiet (G T.⊕ H) (fr-inl r)    = quiet-bind (seqF-quiet G r) (λ v p → quiet-ret (fr-inl p))
seqF-quiet (G T.⊕ H) (fr-inr r)    = quiet-bind (seqF-quiet H r) (λ v p → quiet-ret (fr-inr p))
seqF-quiet (G T.⊗ H) (fr-pair r s) =
  quiet-bind (seqF-quiet G r) (λ u p → quiet-bind (seqF-quiet H s) (λ v q → quiet-ret (fr-pair p q)))

------------------------------------------------------------------------
-- 3. A PURE STREAM's forced layer.
------------------------------------------------------------------------

module _ {m} (F : Fun m) where
  private
    H : SFunctor
    H = translateF Carrier Carrier ⌈ eraseF F ⌉F

  -- the layer `Out` returns (`DenotTrace.evalᴰ (Out _)`, then `TypeCheck.Table.outIR`'s cast)
  trOut : ∀ {Δ : KCtx m} {G : Fun m} (wG : WFFun Δ G) → ⟦ translateF Carrier Carrier ⌈ eraseF G ⌉F ⟧SF (νᴵ H)
        → ⟦ ⌊ T.⟦ G ⟧F (ν F pureᶠ) ⌋ ⟧ᴰᴵ
  trOut {G = G} wG l =
    subst ⟦_⟧ᴰᴵ (sym (⌊⟧T-commute G (ν F pureᶠ)))
      (subst ⟦_⟧ᵀ (sym (⌈⟧TI-commute (eraseF G) (ν-type (eraseF F))))
        (coerce-functor⁻¹-D (wf-⌈⌉ (wf-⌊⌋ wG)) ⌈ ν-type (eraseF F) ⌉ (coerce-ν-out (wf-⌈⌉ (wf-⌊⌋ wG)) (νᴵ H) l)))

  q-out : ∀ {Δ : KCtx m} {G : Fun m} (wG : WFFun Δ G) (l : ⟦ translateF Carrier Carrier ⌈ eraseF G ⌉F ⟧SF (νᴵ H))
        → QLay H (translateF Carrier Carrier ⌈ eraseF G ⌉F) l → Q (T.⟦ G ⟧F (ν F pureᶠ)) (trOut wG l)
  q-out (wf-K b)      l        _       = q-base b _
  q-out wf-Id         l        q       = q
  q-out {G = G₁ T.⊕ G₂} (wf-⊕ w₁ w₂) (inj₁ x) q =
    subst (Q (T.⟦ G₁ T.⊕ G₂ ⟧F (ν F pureᶠ)))
          (sym (push⊎₁ (⌈⟧TI-commute (eraseF G₁) (ν-type (eraseF F))) (⌈⟧TI-commute (eraseF G₂) (ν-type (eraseF F)))
                       (⌊⟧T-commute G₁ (ν F pureᶠ)) (⌊⟧T-commute G₂ (ν F pureᶠ)) _))
          (q-out w₁ x q)
  q-out {G = G₁ T.⊕ G₂} (wf-⊕ w₁ w₂) (inj₂ y) q =
    subst (Q (T.⟦ G₁ T.⊕ G₂ ⟧F (ν F pureᶠ)))
          (sym (push⊎₂ (⌈⟧TI-commute (eraseF G₁) (ν-type (eraseF F))) (⌈⟧TI-commute (eraseF G₂) (ν-type (eraseF F)))
                       (⌊⟧T-commute G₁ (ν F pureᶠ)) (⌊⟧T-commute G₂ (ν F pureᶠ)) _))
          (q-out w₂ y q)
  q-out {G = G₁ T.⊗ G₂} (wf-⊗ w₁ w₂) (x , y) (q , r) =
    subst (Q (T.⟦ G₁ T.⊗ G₂ ⟧F (ν F pureᶠ)))
          (sym (push× (⌈⟧TI-commute (eraseF G₁) (ν-type (eraseF F))) (⌈⟧TI-commute (eraseF G₂) (ν-type (eraseF F)))
                      (⌊⟧T-commute G₁ (ν F pureᶠ)) (⌊⟧T-commute G₂ (ν F pureᶠ)) _ _))
          (q-out w₁ x q , q-out w₂ y r)

------------------------------------------------------------------------
-- 4. An UNFOLD: a silent coalgebra output is a layer of silent seeds, and a
-- pure coalgebra unfolds to a pure stream.
------------------------------------------------------------------------

-- the layer `Ana` builds from the coalgebra's output (`DenotTrace.evalᴰ (Ana _)`, `anaFᴵ`)
trAna : ∀ {m} {Δ : KCtx m} {G : Fun m} (wG : WFFun Δ G) (A : Ty m) → ⟦ ⌊ T.⟦ G ⟧F A ⌋ ⟧ᴰᴵ
      → ⟦ translateF Carrier Carrier ⌈ eraseF G ⌉F ⟧SF ⟦ ⌈ ⌊ A ⌋ ⌉ ⟧ᴰ
trAna {G = G} wG A v =
  coerce-ν-in ⌈ eraseF G ⌉F ⟦ ⌈ ⌊ A ⌋ ⌉ ⟧ᴰ
    (coerce-functor-D (wf-⌈⌉ (wf-⌊⌋ wG)) ⌈ ⌊ A ⌋ ⌉
      (subst ⟦_⟧ᵀ (⌈⟧TI-commute (eraseF G) ⌊ A ⌋) (subst ⟦_⟧ᴰᴵ (⌊⟧T-commute G A) v)))

q-ana : ∀ {m} {Δ : KCtx m} {G : Fun m} (wG : WFFun Δ G) (A : Ty m) (v : ⟦ ⌊ T.⟦ G ⟧F A ⌋ ⟧ᴰᴵ)
      → Q (T.⟦ G ⟧F A) v → SRel (λ x _ → Q A x) (translateF Carrier Carrier ⌈ eraseF G ⌉F) (trAna wG A v) (trAna wG A v)
q-ana (wf-K b)      A v        q = refl
q-ana wf-Id         A v        q = q
q-ana {G = G₁ T.⊕ G₂} (wf-⊕ w₁ w₂) A (inj₁ x) q =
  subst (λ z → SRel (λ x _ → Q A x) (translateF Carrier Carrier ⌈ eraseF (G₁ T.⊕ G₂) ⌉F) (κ z) (κ z))
        (sym (pull⊎₁ (⌈⟧TI-commute (eraseF G₁) ⌊ A ⌋) (⌈⟧TI-commute (eraseF G₂) ⌊ A ⌋) (⌊⟧T-commute G₁ A) (⌊⟧T-commute G₂ A) x))
        (q-ana w₁ A x q)
  where κ = λ z → coerce-ν-in ⌈ eraseF (G₁ T.⊕ G₂) ⌉F ⟦ ⌈ ⌊ A ⌋ ⌉ ⟧ᴰ (coerce-functor-D (wf-⌈⌉ (wf-⌊⌋ (wf-⊕ w₁ w₂))) ⌈ ⌊ A ⌋ ⌉ z)
q-ana {G = G₁ T.⊕ G₂} (wf-⊕ w₁ w₂) A (inj₂ y) q =
  subst (λ z → SRel (λ x _ → Q A x) (translateF Carrier Carrier ⌈ eraseF (G₁ T.⊕ G₂) ⌉F) (κ z) (κ z))
        (sym (pull⊎₂ (⌈⟧TI-commute (eraseF G₁) ⌊ A ⌋) (⌈⟧TI-commute (eraseF G₂) ⌊ A ⌋) (⌊⟧T-commute G₁ A) (⌊⟧T-commute G₂ A) y))
        (q-ana w₂ A y q)
  where κ = λ z → coerce-ν-in ⌈ eraseF (G₁ T.⊕ G₂) ⌉F ⟦ ⌈ ⌊ A ⌋ ⌉ ⟧ᴰ (coerce-functor-D (wf-⌈⌉ (wf-⌊⌋ (wf-⊕ w₁ w₂))) ⌈ ⌊ A ⌋ ⌉ z)
q-ana {G = G₁ T.⊗ G₂} (wf-⊗ w₁ w₂) A (x , y) (q , r) =
  subst (λ z → SRel (λ x _ → Q A x) (translateF Carrier Carrier ⌈ eraseF (G₁ T.⊗ G₂) ⌉F) (κ z) (κ z))
        (sym (pull× (⌈⟧TI-commute (eraseF G₁) ⌊ A ⌋) (⌈⟧TI-commute (eraseF G₂) ⌊ A ⌋) (⌊⟧T-commute G₁ A) (⌊⟧T-commute G₂ A) x y))
        (q-ana w₁ A x q , q-ana w₂ A y r)
  where κ = λ z → coerce-ν-in ⌈ eraseF (G₁ T.⊗ G₂) ⌉F ⟦ ⌈ ⌊ A ⌋ ⌉ ⟧ᴰ (coerce-functor-D (wf-⌈⌉ (wf-⌊⌋ (wf-⊗ w₁ w₂))) ⌈ ⌊ A ⌋ ⌉ z)

-- ★ a coalgebra taking silent seeds to silent layers of silent seeds unfolds to a pure stream
module _ {H : SFunctor} {X : Set} {P : X → Set} {c : X → T∞ (⟦ H ⟧SF X)}
         (hc : ∀ x → P x → Quiet (λ l → SRel (λ y _ → P y) H l l) (c x)) where
  qs-ana : ∀ x → P x → QS H (anaᴵ H c x)
  run-q  : ∀ {r : T∞ (⟦ H ⟧SF X)} → Quiet (λ l → SRel (λ y _ → P y) H l l) r → Quiet (QLay H H) (anaRun H c r)
  map-q  : ∀ (G : SFunctor) (l : ⟦ G ⟧SF X) → SRel (λ y _ → P y) G l l → QLay H G (mapAnaᴵ H G c l)
  QS.qs (qs-ana x p) = run-q (hc x p)
  run-q (quiet l e s) = quiet (mapAnaᴵ H H c l) (cong (anaBlock H c) e) (map-q H l s)
  map-q (SK B)     l        s       = tt
  map-q SId        l        s       = qs-ana l s
  map-q (G₁ S⊕ G₂) (inj₁ x) s       = map-q G₁ x s
  map-q (G₁ S⊕ G₂) (inj₂ y) s       = map-q G₂ y s
  map-q (G₁ S⊗ G₂) (x , y)  (s , t) = map-q G₁ x s , map-q G₂ y t
