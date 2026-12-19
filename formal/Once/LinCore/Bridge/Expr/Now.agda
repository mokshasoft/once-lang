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
open import Relation.Binary.PropositionalEquality.Core using (subst; sym)
open import Once.Spec.Type using (Ty)
open import Once.IRTy using (⌈_⌉F; ⌊_⌋)
import Once.Spec.Type as ST
open import Once.Spec.Word using (Carrier)
open import Once.Surface.Elaborate using (compIR; copairIR; forkIR; curryIR; distribIR; loopM)
open import Once.IR.Semantics.StreamInf using (νᴵ)
open νᴵ using (forceᴵ)
open import Once.Spec.Polynomial using (SFunctor; SId; SK; _S⊕_; _S⊗_; ⟦_⟧SF)
open import Once.IR.Semantics.FunctorMeaning using (translateF)

------------------------------------------------------------------------
-- The relation
------------------------------------------------------------------------

-- ★ the source grades an IR object erased: a stream's, at each ν (`IRTy.⌊_⌋` keeps an arrow's purity, not a
-- stream's, D233). A pure stream's force is a pure arrow's application, so the relation needs it.
Gr : IRTy → Set
Gr (A I.* B)      = Gr A × Gr B
Gr (A I.+ B)      = Gr A × Gr B
Gr (A I.⇛[ π ] B) = Gr A × Gr B
Gr (I.ν-type F)   = G.Finite
Gr I.Unit         = ⊤
Gr I.Void         = ⊤
Gr I.Int          = ⊤
Gr I.Float        = ⊤
Gr (I.μ-type F)   = ⊤

-- the source type's grades
gr : ∀ {m} (A : Ty m) → Gr ⌊ A ⌋
gr (A ST.* B)                        = gr A , gr B
gr (A ST.+ B)                        = gr A , gr B
gr (A ST.⇒[ G.mk-kind G.Zero π ] B)  = tt , gr B
gr (A ST.⇒[ G.mk-kind G.One π ] B)   = gr A , gr B
gr (A ST.⇒[ G.mk-kind G.Many π ] B)  = gr A , gr B
gr (ST.ν F φ)                        = φ
gr ST.Unit                           = tt
gr ST.Void                           = tt
gr ST.Int                            = tt
gr ST.Float                          = tt
gr (ST.μ F)                          = tt
gr (ST.var _)                        = tt

-- the weakest grades (a stream acting): for an IR object no source type names, a layer's constants
gr₀ : (C : IRTy) → Gr C
gr₀ (A I.* B)      = gr₀ A , gr₀ B
gr₀ (A I.+ B)      = gr₀ A , gr₀ B
gr₀ (A I.⇛[ π ] B) = gr₀ A , gr₀ B
gr₀ (I.ν-type F)   = G.actᶠ
gr₀ I.Unit         = tt
gr₀ I.Void         = tt
gr₀ I.Int          = tt
gr₀ I.Float        = tt
gr₀ (I.μ-type F)   = tt

-- a pure stream: its force returns at once a layer whose recursive positions are again such streams (its
-- constants are first-order)
record NowNu (H : SFunctor) (s : νᴵ H) : Set
LayerNu : (H G : SFunctor) → ⟦ G ⟧SF (νᴵ H) → Set

record NowNu H s where
  coinductive
  field forceN : Σ (⟦ H ⟧SF (νᴵ H)) λ l → forceᴵ s ≈ return∞ l × LayerNu H H l

LayerNu H (SK B)     _        = ⊤
LayerNu H SId        x        = NowNu H x
LayerNu H (G₁ S⊕ G₂) (inj₁ x) = LayerNu H G₁ x
LayerNu H (G₁ S⊕ G₂) (inj₂ y) = LayerNu H G₂ y
LayerNu H (G₁ S⊗ G₂) (x , y)  = LayerNu H G₁ x × LayerNu H G₂ y

open NowNu public

-- a stream by its grade
NowStream : G.Finite → (F : I.IRFunctor) → ⟦ I.ν-type F ⟧ᴰᴵ → Set
NowStream G.pureᶠ F s = NowNu (translateF Carrier Carrier ⌈ F ⌉F) s
NowStream G.actᶠ  F s = ⊤

-- a value of the object at its grades, what it does at once
mutual
  Now : (C : IRTy) → Gr C → ⟦ C ⟧ᴰᴵ → Set
  Now (A I.* B)      (ga , gb) (a , b)  = Now A ga a × Now B gb b
  Now (A I.+ B)      (ga , gb) (inj₁ a) = Now A ga a
  Now (A I.+ B)      (ga , gb) (inj₂ b) = Now B gb b
  Now (A I.⇛[ π ] B) (ga , gb) f        = NowArr π A B ga gb f
  Now (I.ν-type F)   g         s        = NowStream g F s
  {-# CATCHALL #-}
  Now _              _         _        = ⊤

  -- an arrow by its purity: a pure one applies at once, related; an effectful one is the runner's
  NowArr : G.Purity → (A B : IRTy) → Gr A → Gr B → ⟦ A I.⇛[ G.pure ] B ⟧ᴰᴵ → Set
  NowArr G.pure A B ga gb f = ∀ a → Now A ga a → Σ ⟦ B ⟧ᴰᴵ λ c → f a ≈ return∞ c × Now B gb c
  {-# CATCHALL #-}
  NowArr _      A B ga gb f = ⊤

-- a computation that returns at once a related value
NowR : (C : IRTy) → Gr C → T∞ ⟦ C ⟧ᴰᴵ → Set
NowR C g m = Σ ⟦ C ⟧ᴰᴵ λ c → m ≈ return∞ c × Now C g c

bind-pure : ∀ {X Y} {m : T∞ X} {x : X} {k : X → T∞ Y} → m ≈ return∞ x → (m >>=∞ k) ≈ k x
bind-pure p = ≈-trans (>>=-cong p (λ _ → ≈-refl)) ret-bind

-- a related computation, then a step that is related at its value
now-bind : ∀ {X Y gx gy} {m : T∞ ⟦ X ⟧ᴰᴵ} {k : ⟦ X ⟧ᴰᴵ → T∞ ⟦ Y ⟧ᴰᴵ} → NowR X gx m → (∀ x → Now X gx x → NowR Y gy (k x)) → NowR Y gy (m >>=∞ k)
now-bind (x , e , n) h = proj₁ (h x n) , ≈-trans (bind-pure e) (proj₁ (proj₂ (h x n))) , proj₂ (proj₂ (h x n))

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

  -- a morphism that returns at once, related, on every related input, at the given grades (a record: the
  -- morphism stays an index unification sees, where the unfolded predicate would reduce `evalᴰ` and lose it)
  record NowT {X Y : IRTy} (gx : Gr X) (gy : Gr Y) (t : M.IR X Y) : Set where
    constructor nowT
    field at : ∀ x → Now X gx x → NowR Y gy (evalᴰ fmt ρ t x)
  open NowT public

  now-id : ∀ {A} {g : Gr A} → NowT g g (M.id {A})
  now-id = nowT λ x n → x , ≈-refl , n

  now-∘ : ∀ {A B C ga gb gc} {f : M.IR B C} {g : M.IR A B} → NowT gb gc f → NowT ga gb g → NowT ga gc (f M.∘ g)
  now-∘ {B = B} {C} {gb = gb} {gc} nf ng = nowT λ x n → now-bind {X = B} {Y = C} {gx = gb} {gy = gc} (at ng x n) (at nf)

  now-pair : ∀ {A B C ga gb gc} {f : M.IR A B} {g : M.IR A C} → NowT ga gb f → NowT ga gc g → NowT ga (gb , gc) M.⟨ f , g ⟩
  now-pair {B = B} {C} {gb = gb} {gc} nf ng = nowT λ x n →
    now-bind {X = B} {Y = B I.* C} {gx = gb} {gy = gb , gc} (at nf x n)
      (λ b nb → now-bind {X = C} {Y = B I.* C} {gx = gc} {gy = gb , gc} (at ng x n) (λ c nc → (b , c) , ≈-refl , nb , nc))

  now-fst : ∀ {A B ga gb} → NowT (ga , gb) ga (M.fst {A} {B})
  now-fst = nowT λ { (a , b) (na , nb) → a , ≈-refl , na }

  now-snd : ∀ {A B ga gb} → NowT (ga , gb) gb (M.snd {A} {B})
  now-snd = nowT λ { (a , b) (na , nb) → b , ≈-refl , nb }

  now-inl : ∀ {A B ga gb} → NowT ga (ga , gb) (M.inl {A} {B})
  now-inl = nowT λ a n → inj₁ a , ≈-refl , n

  now-inr : ∀ {A B ga gb} → NowT gb (ga , gb) (M.inr {A} {B})
  now-inr = nowT λ b n → inj₂ b , ≈-refl , n

  now-case : ∀ {A B C ga gb gc} {f : M.IR A C} {g : M.IR B C} → NowT ga gc f → NowT gb gc g → NowT (ga , gb) gc (M.case f g)
  now-case nf ng = nowT λ { (inj₁ a) n → at nf a n ; (inj₂ b) n → at ng b n }

  now-terminal : ∀ {A g} → NowT g tt (M.terminal {A})
  now-terminal = nowT λ x n → tt , ≈-refl , tt

  now-initial : ∀ {A g} → NowT tt g (M.initial {A})
  now-initial = nowT λ ()

  -- ★ a closure: at a pure arrow its application is its body's, at once on related inputs; at an effectful
  -- one nothing is asked of the body
  now-curryᵖ : ∀ {A X Y ga gx gy π} {t : M.IR (A I.* X) Y} → PureOnly π (NowT (ga , gx) gy t) → NowT ga (gx , gy) (M.curry {π = π} t)
  now-curryᵖ {π = G.pure} {t = t} nt = nowT λ a na → (λ b → evalᴰ fmt ρ t (a , b)) , ≈-refl , λ b nb → at nt (a , b) (na , nb)
  now-curryᵖ {π = G.act}  {t = t} nt = nowT λ a na → (λ b → evalᴰ fmt ρ t (a , b)) , ≈-refl , tt
  now-curryᵖ {π = G.eff}  {t = t} nt = nowT λ a na → (λ b → evalᴰ fmt ρ t (a , b)) , ≈-refl , tt

  now-curry : ∀ {A X Y ga gx gy π} {t : M.IR (A I.* X) Y} → NowT (ga , gx) gy t → NowT ga (gx , gy) (M.curry {π = π} t)
  now-curry {π = π} nt = now-curryᵖ {π = π} (pureOnly π nt)

  -- a pure morphism whose values are related
  now-pure : ∀ {X Y gx gy} {t : M.IR X Y} (v : ⟦ X ⟧ᴰᴵ → ⟦ Y ⟧ᴰᴵ) → (∀ x → evalᴰ fmt ρ t x ≈ return∞ (v x)) → (∀ x → Now X gx x → Now Y gy (v x)) → NowT gx gy t
  now-pure v e n = nowT λ x nx → v x , e x , n x nx

  -- ★ the application of a pure arrow
  now-apply : ∀ {A B ga gb} → NowT ((ga , gb) , ga) gb (M.apply {A} {B} {G.pure})
  now-apply = nowT λ { (f , a) (nf , na) → nf a na }

  now-app : ∀ {Z A B gz ga gb} {F : M.IR Z (A I.⇛[ G.pure ] B)} {X : M.IR Z A} → NowT gz (ga , gb) F → NowT gz ga X → NowT gz gb (M.apply M.∘ M.⟨ F , X ⟩)
  now-app nF nX = now-∘ now-apply (now-pair nF nX)

  -- a morphism cast along an equation of its objects' indices (the elaborator's usage casts, a void-free coercion)
  now-subst : ∀ {I : Set} (P Q : I → IRTy) (gp : ∀ i → Gr (P i)) (gq : ∀ i → Gr (Q i)) {i j} (e : i ≡ j) {t : M.IR (P i) (Q i)}
            → NowT (gp i) (gq i) t → NowT (gp j) (gq j) (subst (λ k → M.IR (P k) (Q k)) e t)
  now-subst P Q gp gq refl nt = nt

  -- a morphism cast at its codomain, the values carried across
  now-cod : ∀ {X Y Y′ gx gy gy′} (e : Y ≡ Y′) {t : M.IR X Y} → (∀ v → Now Y gy v → Now Y′ gy′ (subst ⟦_⟧ᴰᴵ e v))
          → NowT gx gy t → NowT gx gy′ (subst (M.IR X) e t)
  now-cod refl tr nt = nowT λ x n → let r = at nt x n in proj₁ r , proj₁ (proj₂ r) , tr _ (proj₂ (proj₂ r))

  -- … at its domain
  now-dom : ∀ {X X′ Y gx gx′ gy} (e : X ≡ X′) {t : M.IR X Y} → (∀ v → Now X′ gx′ v → Now X gx (subst ⟦_⟧ᴰᴵ (sym e) v))
          → NowT gx gy t → NowT gx′ gy (subst (λ o → M.IR o Y) e t)
  now-dom refl tr nt = nowT λ x n → at nt x (tr x n)

  -- a morphism that returns at once into an object whose every value is related
  now-top : ∀ {X Y gx gy} {t : M.IR X Y} → (∀ y → Now Y gy y) → (∀ x → Σ ⟦ Y ⟧ᴰᴵ λ c → evalᴰ fmt ρ t x ≈ return∞ c) → NowT gx gy t
  now-top ny r = nowT λ x n → proj₁ (r x) , proj₂ (r x) , ny _

  ret-dom : ∀ {X X′ Y} (e : X ≡ X′) {t : M.IR X Y} → (∀ x → Σ ⟦ Y ⟧ᴰᴵ λ c → evalᴰ fmt ρ t x ≈ return∞ c)
          → ∀ x → Σ ⟦ Y ⟧ᴰᴵ λ c → evalᴰ fmt ρ (subst (λ o → M.IR o Y) e t) x ≈ return∞ c
  ret-dom refl r = r

  ------------------------------------------------------------------------
  -- The combinators (`Surface.Elaborate`)
  ------------------------------------------------------------------------

  -- (`Surface.Elaborate.distribIR`) a pure apply of two closures
  now-distrib : ∀ {G A B gg ga gb} (m : M.AllocMode) → NowT (gg , (ga , gb)) ((gg , ga) , (gg , gb)) (distribIR {G} {A} {B} m)
  now-distrib m = now-app (now-∘ (now-case (now-curry (now-∘ now-inl (now-pair now-snd now-fst))) (now-curry (now-∘ now-inr (now-pair now-snd now-fst)))) now-snd) now-fst

  now-comp : ∀ {π A B C ga gb gc} (m : M.AllocMode) → NowT ((gb , gc) , (ga , gb)) (ga , gc) (compIR {π} {π} {π} {A} {B} {C} m)
  now-comp {G.pure} m = now-curry (now-app (now-∘ now-fst now-fst) (now-app (now-∘ now-snd now-fst) now-snd))
  now-comp {G.act}  m = now-curryᵖ tt
  now-comp {G.eff}  m = now-curryᵖ tt

  now-copair : ∀ {π A B C ga gb gc} (m : M.AllocMode) → NowT ((ga , gc) , (gb , gc)) ((ga , gb) , gc) (copairIR {π} {π} {π} {A} {B} {C} m)
  now-copair {G.pure} m = now-curry (now-∘ (now-case (now-app (now-∘ now-fst now-fst) now-snd) (now-app (now-∘ now-snd now-fst) now-snd)) (now-distrib m))
  now-copair {G.act}  m = now-curryᵖ tt
  now-copair {G.eff}  m = now-curryᵖ tt

  now-fork : ∀ {π A B C ga gb gc} (m : M.AllocMode) → NowT ((ga , gb) , (ga , gc)) (ga , (gb , gc)) (forkIR {π} {π} {π} {A} {B} {C} m)
  now-fork {G.pure} m = now-curry (now-pair (now-app (now-∘ now-fst now-fst) now-snd) (now-app (now-∘ now-snd now-fst) now-snd))
  now-fork {G.act}  m = now-curryᵖ tt
  now-fork {G.eff}  m = now-curryᵖ tt

  -- the inner arrow carries the purity; the outer one only builds the inner closure
  now-curryIR : ∀ {π₀ π A B C ga gb gc} (m : M.AllocMode) → NowT ((ga , gb) , gc) (ga , (gb , gc)) (curryIR {π} {π₀} {π} {A} {B} {C} m)
  now-curryIR {π₀} {G.pure} m = now-curry {π = π₀} (now-curry (now-app (now-∘ now-fst now-fst) (now-pair (now-∘ now-snd now-fst) now-snd)))
  now-curryIR {π₀} {G.act}  m = now-curry {π = π₀} (now-curryᵖ tt)
  now-curryIR {π₀} {G.eff}  m = now-curry {π = π₀} (now-curryᵖ tt)

  -- a loop is an effectful arrow: the runner's
  now-loopM : ∀ {m} {A B : Ty m} {π₁ ga gb} (am : M.AllocMode) → NowT ga gb (loopM {π₁} {G.eff} {A = A} {B = B} am)
  now-loopM am = now-curryᵖ tt
