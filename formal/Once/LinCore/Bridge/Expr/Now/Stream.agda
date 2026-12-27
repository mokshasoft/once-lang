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
open import Relation.Binary.PropositionalEquality.Core using (sym; subst; cong; cong₂)
open import Agda.Builtin.Equality using (_≡_)
open import Data.Sum.Base using (_⊎_)
open import Once.IR.Semantics.Trace using (T; ret)
open import Once.IR.Semantics.Iterative using (T∞; return∞; fmap∞)
import Once.Denotation.ValueDomain as VD
open import Once.Denotation.ValueDomain using (⟦_⟧ᴰᴵ; coerce-functor-D)
open import Once.Denotation.DenotTrace using (evalᴰ)
open import Once.Spec.Type using (WFFun; KCtx)
open import Once.Surface.Elaborate using (anaM)
import Once.Spec.Grade as G
import Once.Spec.Type as ST
open import Once.Spec.Type using (Ty)
open import Once.Spec.Word using (Carrier)
open import Once.IR.Semantics.Value Carrier Carrier using (coerce-ν-out; coerce-ν-in)
open import Once.IR.Semantics.StreamInf using (νᴵ; anaᴵ; anaBlock; mapAnaᴵ)
open import Once.Spec.Polynomial using (SFunctor; SId; SK; _S⊕_; _S⊗_; ⟦_⟧SF)
open import Once.IR.Semantics.FunctorMeaning using (translateF)
open import Once.IRTy using (IRTy; ⌈_⌉; ⌈_⌉F; ⌊_⌋; eraseF; ⌊⟧T-commute; ⌈⟧TI-commute)
import Once.IRTy as I
open import Once.IRTy.WF using (wf-⌈⌉; wf-⌊⌋; base-⌊⌋)
import Once.IR as M
open import Once.Denotation.DenotTrace using (CallEnv)
open import Once.Surface.Map using (Map; mp-id; mp-fst; mp-snd; mp-terminal; mp-inl; mp-inr; mp-initial; mp-apply; mp-In; mp-Out; mp-toFloat)
open import Once.TypeCheck.Table using (mapIR)
open import Once.LinCore.Events.Bisimilarity fmt ans using (_≈_; ≈-refl; ≈-blk; Bl; ≈ret; module _≈_)
open _≈_ using (block≈)
open import Agda.Builtin.Equality using (refl)
open import Once.LinCore.Bridge.Expr.Now fmt ans
  using (Gr; gr; Now; LayerNu; NowNu; bind-pure; NowT; nowT; now-id; now-fst; now-snd; now-terminal; now-inl; now-inr; now-initial;
         now-apply; now-app; now-curry; now-curryᵖ; now-cod; now-top; ret-dom)
open NowNu using (forceN)
open NowT using (at)
open import Once.LinCore.Bridge.Expr.Now.Fold fmt ans using (LayerNow; grTI; layN; layS; now-base)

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

------------------------------------------------------------------------
-- The unfold
------------------------------------------------------------------------

-- a layer's seeds, by a predicate
SeedNow : ∀ {X : Set} (P : X → Set) (G : SFunctor) → ⟦ G ⟧SF X → Set
SeedNow P (SK B)     _        = ⊤
SeedNow P SId        x        = P x
SeedNow P (G₁ S⊕ G₂) (inj₁ x) = SeedNow P G₁ x
SeedNow P (G₁ S⊕ G₂) (inj₂ y) = SeedNow P G₂ y
SeedNow P (G₁ S⊗ G₂) (x , y)  = SeedNow P G₁ x × SeedNow P G₂ y

-- a block bisimilar to a return is that return
bl-ret : ∀ {X} {b : T (X ⊎ T∞ X)} {c} → Bl b (ret (inj₁ c)) → b ≡ ret (inj₁ c)
bl-ret ≈ret = refl

-- ★ an unfold whose coalgebra returns at once, on related seeds, a layer of related seeds is a pure stream
-- (by coinduction, `StreamInf.anaᴵ`'s own shape)
module Unfold (H : SFunctor) {X : Set} (c : X → T∞ (⟦ H ⟧SF X)) (P : X → Set)
              (hc : ∀ a → P a → Σ (⟦ H ⟧SF X) λ l → c a ≈ return∞ l × SeedNow P H l) where
  mutual
    nu-ana : ∀ a → P a → NowNu H (anaᴵ H c a)
    forceN (nu-ana a n) =
      mapAnaᴵ H H c (proj₁ (hc a n)) , ≈-blk (cong (anaBlock H c) (bl-ret (block≈ (proj₁ (proj₂ (hc a n)))))) ≈-refl
      , nu-map H (proj₁ (hc a n)) (proj₂ (proj₂ (hc a n)))

    nu-map : ∀ (G : SFunctor) (l : ⟦ G ⟧SF X) → SeedNow P G l → LayerNu H G (mapAnaᴵ H G c l)
    nu-map (SK B)     l        n         = tt
    nu-map SId        a        n         = nu-ana a n
    nu-map (G₁ S⊕ G₂) (inj₁ x) n         = nu-map G₁ x n
    nu-map (G₁ S⊕ G₂) (inj₂ y) n         = nu-map G₂ y n
    nu-map (G₁ S⊗ G₂) (x , y)  (nx , ny) = nu-map G₁ x nx , nu-map G₂ y ny

sub⁺-inl : ∀ {m} {X X′ Y Y′ : Ty m} (p : X ≡ X′) (q : Y ≡ Y′) (x : VD.⟦ X ⟧ᴰ)
         → subst VD.⟦_⟧ᴰ (cong₂ ST._+_ p q) (inj₁ x) ≡ inj₁ (subst VD.⟦_⟧ᴰ p x)
sub⁺-inl refl refl x = refl

sub⁺-inr : ∀ {m} {X X′ Y Y′ : Ty m} (p : X ≡ X′) (q : Y ≡ Y′) (y : VD.⟦ Y ⟧ᴰ)
         → subst VD.⟦_⟧ᴰ (cong₂ ST._+_ p q) (inj₂ y) ≡ inj₂ (subst VD.⟦_⟧ᴰ q y)
sub⁺-inr refl refl y = refl

sub⁺-pair : ∀ {m} {X X′ Y Y′ : Ty m} (p : X ≡ X′) (q : Y ≡ Y′) (x : VD.⟦ X ⟧ᴰ) (y : VD.⟦ Y ⟧ᴰ)
          → subst VD.⟦_⟧ᴰ (cong₂ ST._*_ p q) (x , y) ≡ (subst VD.⟦_⟧ᴰ p x , subst VD.⟦_⟧ᴰ q y)
sub⁺-pair refl refl x y = refl

subᴵ⁺-inl : ∀ {X X′ Y Y′ : IRTy} (p : X ≡ X′) (q : Y ≡ Y′) (x : ⟦ X ⟧ᴰᴵ)
          → subst ⟦_⟧ᴰᴵ (cong₂ I._+_ p q) (inj₁ x) ≡ inj₁ (subst ⟦_⟧ᴰᴵ p x)
subᴵ⁺-inl refl refl x = refl

subᴵ⁺-inr : ∀ {X X′ Y Y′ : IRTy} (p : X ≡ X′) (q : Y ≡ Y′) (y : ⟦ Y ⟧ᴰᴵ)
          → subst ⟦_⟧ᴰᴵ (cong₂ I._+_ p q) (inj₂ y) ≡ inj₂ (subst ⟦_⟧ᴰᴵ q y)
subᴵ⁺-inr refl refl y = refl

subᴵ⁺-pair : ∀ {X X′ Y Y′ : IRTy} (p : X ≡ X′) (q : Y ≡ Y′) (x : ⟦ X ⟧ᴰᴵ) (y : ⟦ Y ⟧ᴰᴵ)
           → subst ⟦_⟧ᴰᴵ (cong₂ I._*_ p q) (x , y) ≡ (subst ⟦_⟧ᴰᴵ p x , subst ⟦_⟧ᴰᴵ q y)
subᴵ⁺-pair refl refl x y = refl

-- the coalgebra's layer as `DenotTrace`'s `Ana` maps it into the stream functor: its seeds related
layIn : ∀ {A : IRTy} {g : Gr A} (G : I.IRFunctor) (wg : I.WellFormedFI G) (v : ⟦ I.⟦ G ⟧TI A ⟧ᴰᴵ) → Now (I.⟦ G ⟧TI A) (grTI G g) v
      → SeedNow (Now A g) (H G) (coerce-ν-in ⌈ G ⌉F ⟦ A ⟧ᴰᴵ (coerce-functor-D (wf-⌈⌉ wg) ⌈ A ⌉ (subst VD.⟦_⟧ᴰ (⌈⟧TI-commute G A) v)))
layIn (I.K B)     (I.wf-K b)      v        n = tt
layIn I.Id        I.wf-Id         v        n = n
layIn {A} {g} (G₁ I.⊕ G₂) (I.wf-Sum a b) (inj₁ x) n =
  subst (λ z → SeedNow (Now A g) (H G₁ S⊕ H G₂) (coerce-ν-in (⌈ G₁ ⌉F ST.⊕ ⌈ G₂ ⌉F) ⟦ A ⟧ᴰᴵ (coerce-functor-D (ST.wf-⊕ (wf-⌈⌉ a) (wf-⌈⌉ b)) ⌈ A ⌉ z)))
        (sym (sub⁺-inl (⌈⟧TI-commute G₁ A) (⌈⟧TI-commute G₂ A) x)) (layIn G₁ a x n)
layIn {A} {g} (G₁ I.⊕ G₂) (I.wf-Sum a b) (inj₂ y) n =
  subst (λ z → SeedNow (Now A g) (H G₁ S⊕ H G₂) (coerce-ν-in (⌈ G₁ ⌉F ST.⊕ ⌈ G₂ ⌉F) ⟦ A ⟧ᴰᴵ (coerce-functor-D (ST.wf-⊕ (wf-⌈⌉ a) (wf-⌈⌉ b)) ⌈ A ⌉ z)))
        (sym (sub⁺-inr (⌈⟧TI-commute G₁ A) (⌈⟧TI-commute G₂ A) y)) (layIn G₂ b y n)
layIn {A} {g} (G₁ I.⊗ G₂) (I.wf-Prod a b) (x , y) (nx , ny) =
  subst (λ z → SeedNow (Now A g) (H G₁ S⊗ H G₂) (coerce-ν-in (⌈ G₁ ⌉F ST.⊗ ⌈ G₂ ⌉F) ⟦ A ⟧ᴰᴵ (coerce-functor-D (ST.wf-⊗ (wf-⌈⌉ a) (wf-⌈⌉ b)) ⌈ A ⌉ z)))
        (sym (sub⁺-pair (⌈⟧TI-commute G₁ A) (⌈⟧TI-commute G₂ A) x y)) (layIn G₁ a x nx , layIn G₂ b y ny)

-- a source layer read at the IR's functor (`anaM`'s cast, `Fold.layS`'s converse)
layS⁻ : ∀ {m} {Δ : KCtx m} (F : ST.Fun m) (wf : WFFun Δ F) (A : Ty m) (v : ⟦ ⌊ ST.⟦ F ⟧F A ⌋ ⟧ᴰᴵ)
      → Now ⌊ ST.⟦ F ⟧F A ⌋ (gr (ST.⟦ F ⟧F A)) v
      → Now (I.⟦ eraseF F ⟧TI ⌊ A ⌋) (grTI (eraseF F) (gr A)) (subst ⟦_⟧ᴰᴵ (⌊⟧T-commute F A) v)
layS⁻ (ST.K B)   (ST.wf-K b)   A v        n = now-base (base-⌊⌋ b) _ _
layS⁻ ST.Id      ST.wf-Id      A v        n = n
layS⁻ (F ST.⊕ G) (ST.wf-⊕ f h) A (inj₁ x) n =
  subst (Now (I.⟦ eraseF F ⟧TI ⌊ A ⌋ I.+ I.⟦ eraseF G ⟧TI ⌊ A ⌋) (grTI (eraseF F) (gr A) , grTI (eraseF G) (gr A)))
        (sym (subᴵ⁺-inl (⌊⟧T-commute F A) (⌊⟧T-commute G A) x)) (layS⁻ F f A x n)
layS⁻ (F ST.⊕ G) (ST.wf-⊕ f h) A (inj₂ y) n =
  subst (Now (I.⟦ eraseF F ⟧TI ⌊ A ⌋ I.+ I.⟦ eraseF G ⟧TI ⌊ A ⌋) (grTI (eraseF F) (gr A) , grTI (eraseF G) (gr A)))
        (sym (subᴵ⁺-inr (⌊⟧T-commute F A) (⌊⟧T-commute G A) y)) (layS⁻ G h A y n)
layS⁻ (F ST.⊗ G) (ST.wf-⊗ f h) A (x , y)  (nx , ny) =
  subst (Now (I.⟦ eraseF F ⟧TI ⌊ A ⌋ I.* I.⟦ eraseF G ⟧TI ⌊ A ⌋) (grTI (eraseF F) (gr A) , grTI (eraseF G) (gr A)))
        (sym (subᴵ⁺-pair (⌊⟧T-commute F A) (⌊⟧T-commute G A) x y)) (layS⁻ F f A x nx , layS⁻ G h A y ny)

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

  -- the unfold's coalgebra as `DenotTrace` runs it, into the stream functor
  anaC : ∀ {F} (wf : I.WellFormedFI F) {E A : IRTy} (coalg : M.IR (E I.* A) (I.⟦ F ⟧TI A)) (e : ⟦ E ⟧ᴰᴵ) → ⟦ A ⟧ᴰᴵ → T∞ (⟦ H F ⟧SF ⟦ A ⟧ᴰᴵ)
  anaC {F} wf {E} {A} coalg e a = fmap∞ (coerce-ν-in ⌈ F ⌉F ⟦ A ⟧ᴰᴵ) (fmap∞ (λ x → coerce-functor-D (wf-⌈⌉ wf) ⌈ A ⌉ (subst VD.⟦_⟧ᴰ (⌈⟧TI-commute F A) x)) (evalᴰ fmt ρ coalg (e , a)))

  anaH : ∀ {F} (wf : I.WellFormedFI F) {E A : IRTy} {ge : Gr E} {ga : Gr A} (coalg : M.IR (E I.* A) (I.⟦ F ⟧TI A))
       → NowT ρ (ge , ga) (grTI F ga) coalg → ∀ {e} → Now E ge e
       → ∀ a → Now A ga a → Σ (⟦ H F ⟧SF ⟦ A ⟧ᴰᴵ) λ l → anaC wf coalg e a ≈ return∞ l × SeedNow (Now A ga) (H F) l
  anaH {F} wf coalg nc {e} ne a na =
    let r = at nc (e , a) (ne , na) in _ , bind-pure (bind-pure (proj₁ (proj₂ r))) , layIn F wf (proj₁ r) (proj₂ (proj₂ r))

  -- ★ an unfold whose coalgebra returns at once, related: a pure stream
  now-Ana : ∀ {F} (wf : I.WellFormedFI F) {E A : IRTy} {ge : Gr E} {ga : Gr A} (coalg : M.IR (E I.* A) (I.⟦ F ⟧TI A))
          → NowT ρ (ge , ga) (grTI F ga) coalg → NowT ρ (ge , ga) G.pureᶠ (M.Ana wf coalg)
  now-Ana {F} wf {E} {A} {ge} {ga} coalg nc =
    nowT λ { (e , a) (ne , na) → _ , ≈-refl , Unfold.nu-ana (H F) (anaC wf coalg e) (Now A ga) (anaH wf coalg nc ne) a na }

  -- ★ the unfold, at its stream's grade
  now-anaM : ∀ {m} {Δₖ : KCtx m} {F : ST.Fun m} {A : Ty m} {φ π₂} (wf : WFFun Δₖ F) (am : M.AllocMode)
           → NowT ρ (gr A , gr (ST.⟦ F ⟧F A)) (gr A , φ) (anaM {G.fin φ} {π₂} {F = F} {A = A} {φ = φ} wf am)
  now-anaM {F = F} {A} {G.pureᶠ} {π₂} wf am =
    now-curry ρ {π = π₂} (now-Ana (wf-⌊⌋ wf) _ (now-cod ρ (⌊⟧T-commute F A) (layS⁻ F wf A) (now-app ρ (now-fst ρ) (now-snd ρ))))
  now-anaM {φ = G.actᶠ} {π₂} wf am = now-curry ρ {π = π₂} (now-top ρ (λ _ → tt) (λ x → _ , ≈-refl))
