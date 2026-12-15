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
open import Agda.Builtin.Equality using (_≡_; refl)
open import Relation.Binary.PropositionalEquality.Core using (subst; sym; cong₂)
import Once.Spec.Type as ST
open import Once.Spec.Type using (Ty; WFFun; KCtx)
open import Once.Spec.Word using (Carrier)
open import Once.IR.Semantics.Value Carrier Carrier using (⟦_⟧F)
open import Once.IR.Semantics.Iterative using (seqF∞)
open import Once.IRTy using (⌈_⌉; ⌈_⌉F; ⌊_⌋; ⌊⟧T-commute; ⌈⟧TI-commute)
open import Once.IRTy.WF using (wf-⌈⌉; wf-⌊⌋)
import Once.Denotation.ValueDomain as VD
open import Once.Denotation.ValueDomain using (coerce-functor⁻¹-D)
open import Once.Denotation.DenotTrace using (cata-ev-algᴰ)
open import Once.Denotation.ValueRel using (FRel; fr-K; fr-Id; fr-inl; fr-inr; fr-pair; sem-cata-rel)
open import Once.Surface.Elaborate using (compIR; copairIR; forkIR; curryIR; distribIR; cataM; anaM; loopM)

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

-- every value of a base type (a fold layer's constants)
now-base : ∀ {A} → I.IsBaseTypeI A → ∀ v → Now A v
now-base I.base-Unit         v        = tt
now-base I.base-Void         v        = tt
now-base I.base-Int          v        = tt
now-base I.base-Float        v        = tt
now-base (I.base-Prod a b)   (x , y)  = now-base a x , now-base b y
now-base (I.base-Sum a b)    (inj₁ x) = now-base a x
now-base (I.base-Sum a b)    (inj₂ y) = now-base b y

-- a fold layer whose recursive positions are related
LayerNow : (F : I.IRFunctor) (C : IRTy) → ⟦ ⌈ F ⌉F ⟧F ⟦ C ⟧ᴰᴵ → Set
LayerNow (I.K A)    C _        = ⊤
LayerNow I.Id       C x        = Now C x
LayerNow (F I.⊕ G)  C (inj₁ x) = LayerNow F C x
LayerNow (F I.⊕ G)  C (inj₂ y) = LayerNow G C y
LayerNow (F I.⊗ G)  C (x , y)  = LayerNow F C x × LayerNow G C y

sub-inl : ∀ {m} {X X′ Y Y′ : Ty m} (p : X ≡ X′) (q : Y ≡ Y′) (x : VD.⟦ X′ ⟧ᴰ)
        → subst VD.⟦_⟧ᴰ (sym (cong₂ ST._+_ p q)) (inj₁ x) ≡ inj₁ (subst VD.⟦_⟧ᴰ (sym p) x)
sub-inl refl refl x = refl

sub-inr : ∀ {m} {X X′ Y Y′ : Ty m} (p : X ≡ X′) (q : Y ≡ Y′) (y : VD.⟦ Y′ ⟧ᴰ)
        → subst VD.⟦_⟧ᴰ (sym (cong₂ ST._+_ p q)) (inj₂ y) ≡ inj₂ (subst VD.⟦_⟧ᴰ (sym q) y)
sub-inr refl refl y = refl

sub-pair : ∀ {m} {X X′ Y Y′ : Ty m} (p : X ≡ X′) (q : Y ≡ Y′) (x : VD.⟦ X′ ⟧ᴰ) (y : VD.⟦ Y′ ⟧ᴰ)
         → subst VD.⟦_⟧ᴰ (sym (cong₂ ST._*_ p q)) (x , y) ≡ (subst VD.⟦_⟧ᴰ (sym p) x , subst VD.⟦_⟧ᴰ (sym q) y)
sub-pair refl refl x y = refl

-- the layer as the algebra reads it (`DenotTrace.cata-ev-algᴰ`): coerced to the IR's layer object
layN : ∀ {F} (w : I.WellFormedFI F) (C : IRTy) (l : ⟦ ⌈ F ⌉F ⟧F ⟦ C ⟧ᴰᴵ) → LayerNow F C l
     → Now (I.⟦ F ⟧TI C) (subst VD.⟦_⟧ᴰ (sym (⌈⟧TI-commute F C)) (coerce-functor⁻¹-D (wf-⌈⌉ w) ⌈ C ⌉ l))
layN (I.wf-K b)                  C l        n = now-base b _
layN I.wf-Id                     C l        n = n
layN {F I.⊕ G} (I.wf-Sum f g)    C (inj₁ x) n =
  subst (Now (I.⟦ F ⟧TI C I.+ I.⟦ G ⟧TI C)) (sym (sub-inl (⌈⟧TI-commute F C) (⌈⟧TI-commute G C) (coerce-functor⁻¹-D (wf-⌈⌉ f) ⌈ C ⌉ x))) (layN f C x n)
layN {F I.⊕ G} (I.wf-Sum f g)    C (inj₂ y) n =
  subst (Now (I.⟦ F ⟧TI C I.+ I.⟦ G ⟧TI C)) (sym (sub-inr (⌈⟧TI-commute F C) (⌈⟧TI-commute G C) (coerce-functor⁻¹-D (wf-⌈⌉ g) ⌈ C ⌉ y))) (layN g C y n)
layN {F I.⊗ G} (I.wf-Prod f g)   C (x , y)  (nx , ny) =
  subst (Now (I.⟦ F ⟧TI C I.* I.⟦ G ⟧TI C))
        (sym (sub-pair (⌈⟧TI-commute F C) (⌈⟧TI-commute G C) (coerce-functor⁻¹-D (wf-⌈⌉ f) ⌈ C ⌉ x) (coerce-functor⁻¹-D (wf-⌈⌉ g) ⌈ C ⌉ y)))
        (layN f C x nx , layN g C y ny)

-- what a pure arrow asks, and nothing at an effectful one
PureOnly : G.Purity → Set → Set
PureOnly G.pure X = X
{-# CATCHALL #-}
PureOnly _      X = ⊤

pureOnly : ∀ π {X : Set} → X → PureOnly π X
pureOnly G.pure x = x
pureOnly G.act  x = tt
pureOnly G.eff  x = tt

------------------------------------------------------------------------
-- Morphisms
------------------------------------------------------------------------

module _ (ρ : CallEnv) where

  -- a morphism that returns at once, related, on every related input (a record: the morphism stays an index
  -- unification sees, where the unfolded predicate would reduce `evalᴰ` and lose it)
  record NowT {X Y : IRTy} (t : M.IR X Y) : Set where
    constructor nowT
    field at : ∀ x → Now X x → NowR Y (evalᴰ fmt ρ t x)
  open NowT public

  now-id : ∀ {A} → NowT (M.id {A})
  now-id = nowT λ x n → x , ≈-refl , n

  now-∘ : ∀ {A B C} {f : M.IR B C} {g : M.IR A B} → NowT f → NowT g → NowT (f M.∘ g)
  now-∘ {B = B} {C} nf ng = nowT λ x n → now-bind {X = B} {Y = C} (at ng x n) (at nf)

  now-pair : ∀ {A B C} {f : M.IR A B} {g : M.IR A C} → NowT f → NowT g → NowT M.⟨ f , g ⟩
  now-pair {B = B} {C} nf ng = nowT λ x n →
    now-bind {X = B} {Y = B I.* C} (at nf x n) (λ b nb → now-bind {X = C} {Y = B I.* C} (at ng x n) (λ c nc → (b , c) , ≈-refl , nb , nc))

  now-fst : ∀ {A B} → NowT (M.fst {A} {B})
  now-fst = nowT λ { (a , b) (na , nb) → a , ≈-refl , na }

  now-snd : ∀ {A B} → NowT (M.snd {A} {B})
  now-snd = nowT λ { (a , b) (na , nb) → b , ≈-refl , nb }

  now-inl : ∀ {A B} → NowT (M.inl {A} {B})
  now-inl = nowT λ a n → inj₁ a , ≈-refl , n

  now-inr : ∀ {A B} → NowT (M.inr {A} {B})
  now-inr = nowT λ b n → inj₂ b , ≈-refl , n

  now-case : ∀ {A B C} {f : M.IR A C} {g : M.IR B C} → NowT f → NowT g → NowT (M.case f g)
  now-case nf ng = nowT λ { (inj₁ a) n → at nf a n ; (inj₂ b) n → at ng b n }

  now-terminal : ∀ {A} → NowT (M.terminal {A})
  now-terminal = nowT λ x n → tt , ≈-refl , tt

  -- ★ a closure: at a pure arrow its application is its body's, at once on related inputs; at an effectful
  -- one nothing is asked of the body
  now-curryᵖ : ∀ {A X Y π} {t : M.IR (A I.* X) Y} → PureOnly π (NowT t) → NowT (M.curry {π = π} t)
  now-curryᵖ {π = G.pure} {t = t} nt = nowT λ a na → (λ b → evalᴰ fmt ρ t (a , b)) , ≈-refl , λ b nb → at nt (a , b) (na , nb)
  now-curryᵖ {π = G.act}  {t = t} nt = nowT λ a na → (λ b → evalᴰ fmt ρ t (a , b)) , ≈-refl , tt
  now-curryᵖ {π = G.eff}  {t = t} nt = nowT λ a na → (λ b → evalᴰ fmt ρ t (a , b)) , ≈-refl , tt

  now-curry : ∀ {A X Y π} {t : M.IR (A I.* X) Y} → NowT t → NowT (M.curry {π = π} t)
  now-curry {π = π} nt = now-curryᵖ {π = π} (pureOnly π nt)

  -- a pure morphism whose values are related
  now-pure : ∀ {X Y} {t : M.IR X Y} (v : ⟦ X ⟧ᴰᴵ → ⟦ Y ⟧ᴰᴵ) → (∀ x → evalᴰ fmt ρ t x ≈ return∞ (v x)) → (∀ x → Now X x → Now Y (v x)) → NowT t
  now-pure v e n = nowT λ x nx → v x , e x , n x nx

  -- ★ an application of a pure arrow to a related argument
  now-app : ∀ {Z A B} {F : M.IR Z (A I.⇛[ G.pure ] B)} {X : M.IR Z A} → NowT F → NowT X → NowT (M.apply M.∘ M.⟨ F , X ⟩)
  now-app {A = A} {B} nF nX = nowT λ z n →
    now-bind {X = (A I.⇛[ G.pure ] B) I.* A} {Y = B} (at (now-pair nF nX) z n) (λ { (f , a) (nf , na) → nf a na })

  ------------------------------------------------------------------------
  -- The combinators (`Surface.Elaborate`)
  ------------------------------------------------------------------------

  -- (`Surface.Elaborate.distribIR`) a pure apply of two closures
  now-distrib : ∀ {G A B} (m : M.AllocMode) → NowT (distribIR {G} {A} {B} m)
  now-distrib m = now-app (now-∘ (now-case (now-curry (now-∘ now-inl (now-pair now-snd now-fst))) (now-curry (now-∘ now-inr (now-pair now-snd now-fst)))) now-snd) now-fst

  now-comp : ∀ {π A B C} (m : M.AllocMode) → NowT (compIR {π} {π} {π} {A} {B} {C} m)
  now-comp {G.pure} m = now-curry (now-app (now-∘ now-fst now-fst) (now-app (now-∘ now-snd now-fst) now-snd))
  now-comp {G.act}  m = now-curryᵖ tt
  now-comp {G.eff}  m = now-curryᵖ tt

  now-copair : ∀ {π A B C} (m : M.AllocMode) → NowT (copairIR {π} {π} {π} {A} {B} {C} m)
  now-copair {G.pure} m = now-curry (now-∘ (now-case (now-app (now-∘ now-fst now-fst) now-snd) (now-app (now-∘ now-snd now-fst) now-snd)) (now-distrib m))
  now-copair {G.act}  m = now-curryᵖ tt
  now-copair {G.eff}  m = now-curryᵖ tt

  now-fork : ∀ {π A B C} (m : M.AllocMode) → NowT (forkIR {π} {π} {π} {A} {B} {C} m)
  now-fork {G.pure} m = now-curry (now-pair (now-app (now-∘ now-fst now-fst) now-snd) (now-app (now-∘ now-snd now-fst) now-snd))
  now-fork {G.act}  m = now-curryᵖ tt
  now-fork {G.eff}  m = now-curryᵖ tt

  -- the inner arrow carries the purity; the outer one only builds the inner closure
  now-curryIR : ∀ {π₀ π A B C} (m : M.AllocMode) → NowT (curryIR {π} {π₀} {π} {A} {B} {C} m)
  now-curryIR {π₀} {G.pure} m = now-curry {π = π₀} (now-curry (now-app (now-∘ now-fst now-fst) (now-pair (now-∘ now-snd now-fst) now-snd)))
  now-curryIR {π₀} {G.act}  m = now-curry {π = π₀} (now-curryᵖ tt)
  now-curryIR {π₀} {G.eff}  m = now-curry {π = π₀} (now-curryᵖ tt)

  ------------------------------------------------------------------------
  -- The fold: by its induction, every layer related (`ValueRel.sem-cata-rel`)
  ------------------------------------------------------------------------

  seqN : ∀ (F : I.IRFunctor) {C : IRTy} {l l′ : ⟦ ⌈ F ⌉F ⟧F (T∞ ⟦ C ⟧ᴰᴵ)} → FRel (λ m _ → NowR C m) ⌈ F ⌉F l l′
       → Σ (⟦ ⌈ F ⌉F ⟧F ⟦ C ⟧ᴰᴵ) λ v → seqF∞ ⌈ F ⌉F l ≈ return∞ v × LayerNow F C v
  seqN (I.K A)   fr-K          = _ , ≈-refl , tt
  seqN I.Id      (fr-Id n)     = n
  seqN (F I.⊕ G) {C} (fr-inl r)    = inj₁ (proj₁ (seqN F {C} r)) , bind-pure (proj₁ (proj₂ (seqN F {C} r))) , proj₂ (proj₂ (seqN F {C} r))
  seqN (F I.⊕ G) {C} (fr-inr r)    = inj₂ (proj₁ (seqN G {C} r)) , bind-pure (proj₁ (proj₂ (seqN G {C} r))) , proj₂ (proj₂ (seqN G {C} r))
  seqN (F I.⊗ G) {C} (fr-pair r q) =
    (proj₁ (seqN F {C} r) , proj₁ (seqN G {C} q))
    , ≈-trans (bind-pure (proj₁ (proj₂ (seqN F {C} r)))) (bind-pure (proj₁ (proj₂ (seqN G {C} q))))
    , proj₂ (proj₂ (seqN F {C} r)) , proj₂ (proj₂ (seqN G {C} q))

  cataStep : ∀ {F} (w : I.WellFormedFI F) {E C : IRTy} (alg : M.IR (E I.* I.⟦ F ⟧TI C) C) (e : ⟦ E ⟧ᴰᴵ)
           → (∀ v → Now (I.⟦ F ⟧TI C) v → NowR C (evalᴰ fmt ρ alg (e , v)))
           → ∀ {l l′ : ⟦ ⌈ F ⌉F ⟧F (T∞ ⟦ C ⟧ᴰᴵ)} → FRel (λ m _ → NowR C m) ⌈ F ⌉F l l′ → NowR C (cata-ev-algᴰ fmt ρ {F} {E} {C} w alg e l)
  cataStep {F} w {C = C} alg e h fr =
    let s = seqN F fr
        r = h _ (layN w C (proj₁ s) (proj₂ (proj₂ s)))
    in proj₁ r , ≈-trans (bind-pure (proj₁ (proj₂ s))) (proj₁ (proj₂ r)) , proj₂ (proj₂ r)

  cataN : ∀ {F} (w : I.WellFormedFI F) {E C : IRTy} (alg : M.IR (E I.* I.⟦ F ⟧TI C) C) (e : ⟦ E ⟧ᴰᴵ)
        → (∀ v → Now (I.⟦ F ⟧TI C) v → NowR C (evalᴰ fmt ρ alg (e , v))) → ∀ x → NowR C (evalᴰ fmt ρ (M.Cata w alg) (e , x))
  cataN {F} w {E} {C} alg e h x =
    sem-cata-rel (wf-⌈⌉ w) {R = λ m _ → NowR C m} {alg₁ = cata-ev-algᴰ fmt ρ {F} {E} {C} w alg e} {alg₂ = cata-ev-algᴰ fmt ρ {F} {E} {C} w alg e} (cataStep w alg e h) x

  -- the fold's algebra as `cataM` builds it: the algebra's closure applied, along the layer's equation
  algN : ∀ {P Q C : IRTy} (eq : P ≡ Q) (f : ⟦ P I.⇛[ G.pure ] C ⟧ᴰᴵ) → Now (P I.⇛[ G.pure ] C) f
       → ∀ v → Now Q v → NowR C (evalᴰ fmt ρ (subst (λ o → M.IR ((P I.⇛[ G.pure ] C) I.* o) C) eq (M.apply M.∘ M.⟨ M.fst , M.snd ⟩)) (f , v))
  algN refl f nf v nv = let r = nf v nv in proj₁ r , ≈-trans (bind-pure (≈-trans ret-bind ret-bind)) (proj₁ (proj₂ r)) , proj₂ (proj₂ r)

  now-cataM : ∀ {m} {Δₖ : KCtx m} {F : ST.Fun m} {A : Ty m} {π} (wf : WFFun Δₖ F) (am : M.AllocMode) → NowT (cataM {π} {π} {F = F} {A = A} wf am)
  now-cataM {F = F} {A} {G.pure} wf am =
    now-curry (nowT λ { (f , x) (nf , _) → cataN (wf-⌊⌋ wf) (subst (λ o → M.IR ((⌊ ST.⟦ F ⟧F A ⌋ I.⇛[ G.pure ] ⌊ A ⌋) I.* o) ⌊ A ⌋) (⌊⟧T-commute F A) (M.apply M.∘ M.⟨ M.fst , M.snd ⟩)) f (algN (⌊⟧T-commute F A) f nf) x })
  now-cataM {π = G.act} wf am = now-curryᵖ tt
  now-cataM {π = G.eff} wf am = now-curryᵖ tt

  -- an unfold is a value (`DenotTrace`'s `Ana` returns at once), whatever its coalgebra
  now-anaM : ∀ {m} {Δₖ : KCtx m} {F : ST.Fun m} {A : Ty m} {φ π₁ π₂} (wf : WFFun Δₖ F) (am : M.AllocMode) → NowT (anaM {π₁} {π₂} {F = F} {A = A} {φ = φ} wf am)
  now-anaM wf am = now-curry (nowT λ a n → _ , ≈-refl , tt)

  -- a loop is an effectful arrow: the runner's
  now-loopM : ∀ {m} {A B : Ty m} {π₁} (am : M.AllocMode) → NowT (loopM {π₁} {G.eff} {A = A} {B = B} am)
  now-loopM am = now-curryᵖ tt
