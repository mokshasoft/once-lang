-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson
------------------------------------------------------------------------
-- Once.LinCore.Bridge.Expr.Now.Fold — plan 0.159 imf-cl: THE FOLD RETURNS AT ONCE, RELATED, by its induction.
--
-- A fold's layer is related when its recursive positions are (its constants are first-order, `now-base`);
-- `ValueRel.sem-cata-rel` carries that up the value. The layer reaches the algebra through the IR's coercions
-- (`coerce-functor⁻¹-D` along `⌈⟧TI-commute`, `layN`) and `cataM`'s cast along `⌊⟧T-commute` (`layS`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)

module Once.LinCore.Bridge.Expr.Now.Fold (fmt : TargetNum) (ans : FFIAnswers) where

open import Data.Unit.Base using (⊤; tt)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Relation.Binary.PropositionalEquality.Core using (subst; sym; cong₂)
import Once.Spec.Grade as G
import Once.Spec.Type as ST
open import Once.Spec.Type using (Ty; WFFun; KCtx)
open import Once.Spec.Word using (Carrier)
open import Once.IR.Semantics.Value Carrier Carrier using (⟦_⟧F)
open import Once.IR.Semantics.Iterative using (T∞; return∞; seqF∞)
open import Once.IRTy using (IRTy; ⌈_⌉; ⌈_⌉F; ⌊_⌋; eraseF; ⌊⟧T-commute; ⌈⟧TI-commute)
import Once.IRTy as I
open import Once.IRTy.WF using (wf-⌈⌉; wf-⌊⌋; base-⌊⌋)
import Once.IR as M
import Once.Denotation.ValueDomain as VD
open import Once.Denotation.ValueDomain using (⟦_⟧ᴰᴵ; coerce-functor⁻¹-D)
open import Once.Denotation.DenotTrace using (evalᴰ; CallEnv; cata-ev-algᴰ)
open import Once.Denotation.ValueRel using (FRel; fr-K; fr-Id; fr-inl; fr-inr; fr-pair; sem-cata-rel)
open import Once.Surface.Elaborate using (cataM)
open import Once.LinCore.Events.Bisimilarity fmt ans using (_≈_; ret-bind; ≈-refl; ≈-trans)
open import Once.LinCore.Bridge.Expr.Now fmt ans using (Gr; gr; gr₀; Now; NowR; bind-pure; NowT; nowT; now-curry; now-curryᵖ)

------------------------------------------------------------------------
-- Layers
------------------------------------------------------------------------

-- every value of a base type, at any grades (a fold layer's constants)
now-base : ∀ {A} → I.IsBaseTypeI A → ∀ g v → Now A g v
now-base I.base-Unit       g         v        = tt
now-base I.base-Void       g         v        = tt
now-base I.base-Int        g         v        = tt
now-base I.base-Float      g         v        = tt
now-base (I.base-Prod a b) (ga , gb) (x , y)  = now-base a ga x , now-base b gb y
now-base (I.base-Sum a b)  (ga , gb) (inj₁ x) = now-base a ga x
now-base (I.base-Sum a b)  (ga , gb) (inj₂ y) = now-base b gb y

-- a layer object's grades: the carrier's at the recursive positions
grTI : (F : I.IRFunctor) {C : IRTy} → Gr C → Gr (I.⟦ F ⟧TI C)
grTI (I.K A)   g = gr₀ A
grTI I.Id      g = g
grTI (F I.⊕ G) g = grTI F g , grTI G g
grTI (F I.⊗ G) g = grTI F g , grTI G g

-- a fold layer whose recursive positions are related
LayerNow : (F : I.IRFunctor) (C : IRTy) → Gr C → ⟦ ⌈ F ⌉F ⟧F ⟦ C ⟧ᴰᴵ → Set
LayerNow (I.K A)    C g _        = ⊤
LayerNow I.Id       C g x        = Now C g x
LayerNow (F I.⊕ G)  C g (inj₁ x) = LayerNow F C g x
LayerNow (F I.⊕ G)  C g (inj₂ y) = LayerNow G C g y
LayerNow (F I.⊗ G)  C g (x , y)  = LayerNow F C g x × LayerNow G C g y

sub-inl : ∀ {m} {X X′ Y Y′ : Ty m} (p : X ≡ X′) (q : Y ≡ Y′) (x : VD.⟦ X′ ⟧ᴰ)
        → subst VD.⟦_⟧ᴰ (sym (cong₂ ST._+_ p q)) (inj₁ x) ≡ inj₁ (subst VD.⟦_⟧ᴰ (sym p) x)
sub-inl refl refl x = refl

sub-inr : ∀ {m} {X X′ Y Y′ : Ty m} (p : X ≡ X′) (q : Y ≡ Y′) (y : VD.⟦ Y′ ⟧ᴰ)
        → subst VD.⟦_⟧ᴰ (sym (cong₂ ST._+_ p q)) (inj₂ y) ≡ inj₂ (subst VD.⟦_⟧ᴰ (sym q) y)
sub-inr refl refl y = refl

sub-pair : ∀ {m} {X X′ Y Y′ : Ty m} (p : X ≡ X′) (q : Y ≡ Y′) (x : VD.⟦ X′ ⟧ᴰ) (y : VD.⟦ Y′ ⟧ᴰ)
         → subst VD.⟦_⟧ᴰ (sym (cong₂ ST._*_ p q)) (x , y) ≡ (subst VD.⟦_⟧ᴰ (sym p) x , subst VD.⟦_⟧ᴰ (sym q) y)
sub-pair refl refl x y = refl

-- the same over the IR's objects
subᴵ-inl : ∀ {X X′ Y Y′ : IRTy} (p : X ≡ X′) (q : Y ≡ Y′) (x : ⟦ X′ ⟧ᴰᴵ)
         → subst ⟦_⟧ᴰᴵ (sym (cong₂ I._+_ p q)) (inj₁ x) ≡ inj₁ (subst ⟦_⟧ᴰᴵ (sym p) x)
subᴵ-inl refl refl x = refl

subᴵ-inr : ∀ {X X′ Y Y′ : IRTy} (p : X ≡ X′) (q : Y ≡ Y′) (y : ⟦ Y′ ⟧ᴰᴵ)
         → subst ⟦_⟧ᴰᴵ (sym (cong₂ I._+_ p q)) (inj₂ y) ≡ inj₂ (subst ⟦_⟧ᴰᴵ (sym q) y)
subᴵ-inr refl refl y = refl

subᴵ-pair : ∀ {X X′ Y Y′ : IRTy} (p : X ≡ X′) (q : Y ≡ Y′) (x : ⟦ X′ ⟧ᴰᴵ) (y : ⟦ Y′ ⟧ᴰᴵ)
          → subst ⟦_⟧ᴰᴵ (sym (cong₂ I._*_ p q)) (x , y) ≡ (subst ⟦_⟧ᴰᴵ (sym p) x , subst ⟦_⟧ᴰᴵ (sym q) y)
subᴵ-pair refl refl x y = refl

-- the layer as the algebra reads it (`DenotTrace.cata-ev-algᴰ`): coerced to the IR's layer object
layN : ∀ {F} (w : I.WellFormedFI F) (C : IRTy) (g : Gr C) (l : ⟦ ⌈ F ⌉F ⟧F ⟦ C ⟧ᴰᴵ) → LayerNow F C g l
     → Now (I.⟦ F ⟧TI C) (grTI F g) (subst VD.⟦_⟧ᴰ (sym (⌈⟧TI-commute F C)) (coerce-functor⁻¹-D (wf-⌈⌉ w) ⌈ C ⌉ l))
layN (I.wf-K b)                  C g l        n = now-base b _ _
layN I.wf-Id                     C g l        n = n
layN {F I.⊕ G} (I.wf-Sum f h)    C g (inj₁ x) n =
  subst (Now (I.⟦ F ⟧TI C I.+ I.⟦ G ⟧TI C) (grTI F g , grTI G g))
        (sym (sub-inl (⌈⟧TI-commute F C) (⌈⟧TI-commute G C) (coerce-functor⁻¹-D (wf-⌈⌉ f) ⌈ C ⌉ x))) (layN f C g x n)
layN {F I.⊕ G} (I.wf-Sum f h)    C g (inj₂ y) n =
  subst (Now (I.⟦ F ⟧TI C I.+ I.⟦ G ⟧TI C) (grTI F g , grTI G g))
        (sym (sub-inr (⌈⟧TI-commute F C) (⌈⟧TI-commute G C) (coerce-functor⁻¹-D (wf-⌈⌉ h) ⌈ C ⌉ y))) (layN h C g y n)
layN {F I.⊗ G} (I.wf-Prod f h)   C g (x , y)  (nx , ny) =
  subst (Now (I.⟦ F ⟧TI C I.* I.⟦ G ⟧TI C) (grTI F g , grTI G g))
        (sym (sub-pair (⌈⟧TI-commute F C) (⌈⟧TI-commute G C) (coerce-functor⁻¹-D (wf-⌈⌉ f) ⌈ C ⌉ x) (coerce-functor⁻¹-D (wf-⌈⌉ h) ⌈ C ⌉ y)))
        (layN f C g x nx , layN h C g y ny)

-- ★ a layer of the IR's functor, read at the source's (`cataM`'s cast): the source type's grades
layS : ∀ {m} {Δ : KCtx m} (F : ST.Fun m) (wf : WFFun Δ F) (A : Ty m) (v : ⟦ I.⟦ eraseF F ⟧TI ⌊ A ⌋ ⟧ᴰᴵ)
     → Now (I.⟦ eraseF F ⟧TI ⌊ A ⌋) (grTI (eraseF F) (gr A)) v
     → Now ⌊ ST.⟦ F ⟧F A ⌋ (gr (ST.⟦ F ⟧F A)) (subst ⟦_⟧ᴰᴵ (sym (⌊⟧T-commute F A)) v)
layS (ST.K B)   (ST.wf-K b)   A v        n = now-base (base-⌊⌋ b) _ _
layS ST.Id      ST.wf-Id      A v        n = n
layS (F ST.⊕ G) (ST.wf-⊕ f h) A (inj₁ x) n =
  subst (Now ⌊ ST.⟦ F ⟧F A ST.+ ST.⟦ G ⟧F A ⌋ (gr (ST.⟦ F ⟧F A) , gr (ST.⟦ G ⟧F A)))
        (sym (subᴵ-inl (⌊⟧T-commute F A) (⌊⟧T-commute G A) x)) (layS F f A x n)
layS (F ST.⊕ G) (ST.wf-⊕ f h) A (inj₂ y) n =
  subst (Now ⌊ ST.⟦ F ⟧F A ST.+ ST.⟦ G ⟧F A ⌋ (gr (ST.⟦ F ⟧F A) , gr (ST.⟦ G ⟧F A)))
        (sym (subᴵ-inr (⌊⟧T-commute F A) (⌊⟧T-commute G A) y)) (layS G h A y n)
layS (F ST.⊗ G) (ST.wf-⊗ f h) A (x , y)  (nx , ny) =
  subst (Now ⌊ ST.⟦ F ⟧F A ST.* ST.⟦ G ⟧F A ⌋ (gr (ST.⟦ F ⟧F A) , gr (ST.⟦ G ⟧F A)))
        (sym (subᴵ-pair (⌊⟧T-commute F A) (⌊⟧T-commute G A) x y)) (layS F f A x nx , layS G h A y ny)

------------------------------------------------------------------------
-- The fold
------------------------------------------------------------------------

module _ (ρ : CallEnv) where

  seqN : ∀ (F : I.IRFunctor) {C : IRTy} {g : Gr C} {l l′ : ⟦ ⌈ F ⌉F ⟧F (T∞ ⟦ C ⟧ᴰᴵ)} → FRel (λ m _ → NowR C g m) ⌈ F ⌉F l l′
       → Σ (⟦ ⌈ F ⌉F ⟧F ⟦ C ⟧ᴰᴵ) λ v → seqF∞ ⌈ F ⌉F l ≈ return∞ v × LayerNow F C g v
  seqN (I.K A)   fr-K                    = _ , ≈-refl , tt
  seqN I.Id      (fr-Id n)               = n
  seqN (F I.⊕ G) {C} {g} (fr-inl r)      = inj₁ (proj₁ (seqN F {C} {g} r)) , bind-pure (proj₁ (proj₂ (seqN F {C} {g} r))) , proj₂ (proj₂ (seqN F {C} {g} r))
  seqN (F I.⊕ G) {C} {g} (fr-inr r)      = inj₂ (proj₁ (seqN G {C} {g} r)) , bind-pure (proj₁ (proj₂ (seqN G {C} {g} r))) , proj₂ (proj₂ (seqN G {C} {g} r))
  seqN (F I.⊗ G) {C} {g} (fr-pair r q)   =
    (proj₁ (seqN F {C} {g} r) , proj₁ (seqN G {C} {g} q))
    , ≈-trans (bind-pure (proj₁ (proj₂ (seqN F {C} {g} r)))) (bind-pure (proj₁ (proj₂ (seqN G {C} {g} q))))
    , proj₂ (proj₂ (seqN F {C} {g} r)) , proj₂ (proj₂ (seqN G {C} {g} q))

  cataStep : ∀ {F} (w : I.WellFormedFI F) {E C : IRTy} {g : Gr C} (alg : M.IR (E I.* I.⟦ F ⟧TI C) C) (e : ⟦ E ⟧ᴰᴵ)
           → (∀ v → Now (I.⟦ F ⟧TI C) (grTI F g) v → NowR C g (evalᴰ fmt ρ alg (e , v)))
           → ∀ {l l′ : ⟦ ⌈ F ⌉F ⟧F (T∞ ⟦ C ⟧ᴰᴵ)} → FRel (λ m _ → NowR C g m) ⌈ F ⌉F l l′ → NowR C g (cata-ev-algᴰ fmt ρ {F} {E} {C} w alg e l)
  cataStep {F} w {C = C} {g} alg e h fr =
    let s = seqN F {C} {g} fr
        r = h _ (layN w C g (proj₁ s) (proj₂ (proj₂ s)))
    in proj₁ r , ≈-trans (bind-pure (proj₁ (proj₂ s))) (proj₁ (proj₂ r)) , proj₂ (proj₂ r)

  cataN : ∀ {F} (w : I.WellFormedFI F) {E C : IRTy} {g : Gr C} (alg : M.IR (E I.* I.⟦ F ⟧TI C) C) (e : ⟦ E ⟧ᴰᴵ)
        → (∀ v → Now (I.⟦ F ⟧TI C) (grTI F g) v → NowR C g (evalᴰ fmt ρ alg (e , v))) → ∀ x → NowR C g (evalᴰ fmt ρ (M.Cata w alg) (e , x))
  cataN {F} w {E} {C} {g} alg e h x =
    sem-cata-rel (wf-⌈⌉ w) {R = λ m _ → NowR C g m} {alg₁ = cata-ev-algᴰ fmt ρ {F} {E} {C} w alg e} {alg₂ = cata-ev-algᴰ fmt ρ {F} {E} {C} w alg e}
                 (cataStep w {g = g} alg e h) x

  -- the fold's algebra as `cataM` builds it: the algebra's closure applied, along the layer's equation
  algN : ∀ {P Q C : IRTy} {gp gq gc} (eq : P ≡ Q) (f : ⟦ P I.⇛[ G.pure ] C ⟧ᴰᴵ) → Now (P I.⇛[ G.pure ] C) (gp , gc) f
       → (∀ v → Now Q gq v → Now P gp (subst ⟦_⟧ᴰᴵ (sym eq) v))
       → ∀ v → Now Q gq v → NowR C gc (evalᴰ fmt ρ (subst (λ o → M.IR ((P I.⇛[ G.pure ] C) I.* o) C) eq (M.apply M.∘ M.⟨ M.fst , M.snd ⟩)) (f , v))
  algN refl f nf tr v nv = let r = nf v (tr v nv) in proj₁ r , ≈-trans (bind-pure (≈-trans ret-bind ret-bind)) (proj₁ (proj₂ r)) , proj₂ (proj₂ r)

  -- ★ the fold, at its arrow's purity
  now-cataM : ∀ {m} {Δₖ : KCtx m} {F : ST.Fun m} {A : Ty m} {π} (wf : WFFun Δₖ F) (am : M.AllocMode)
            → NowT ρ (gr (ST.⟦ F ⟧F A) , gr A) (tt , gr A) (cataM {π} {π} {F = F} {A = A} wf am)
  now-cataM {F = F} {A} {G.pure} wf am =
    now-curry ρ (nowT λ { (f , x) (nf , _) →
      cataN (wf-⌊⌋ wf) {g = gr A} (subst (λ o → M.IR ((⌊ ST.⟦ F ⟧F A ⌋ I.⇛[ G.pure ] ⌊ A ⌋) I.* o) ⌊ A ⌋) (⌊⟧T-commute F A) (M.apply M.∘ M.⟨ M.fst , M.snd ⟩))
            f (algN (⌊⟧T-commute F A) f nf (layS F wf A)) x })
  now-cataM {π = G.act} wf am = now-curryᵖ ρ tt
  now-cataM {π = G.eff} wf am = now-curryᵖ ρ tt
