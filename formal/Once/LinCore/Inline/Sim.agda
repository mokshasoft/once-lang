-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.Inline.Sim — plan 0.159, D753 (amended): TWO IR TERMS RUN
-- IN TWO CALL ENVIRONMENTS, related step for step.
--
--   * `eval-rel-at`: the evaluator's fundamental lemma (`EvalRel.eval-rel`)
--     with the environments related only AT THE TERM'S CALLS (its leaves,
--     `Program.Leaves`). A term's meaning does not change when the table
--     grows by entries it never calls (`Inline.Table`).
--   * `Sim`: the IR formers that wrap a sub-term, closed under a semantic
--     leaf (`s-sem`: the two leaves' runs are related). Two elaborations
--     that differ only where a reference became the body it names are `Sim`
--     (`Inline.Step`), and `Sim` terms run related (`eval-sim`).
--
-- Over any two environments whose FFI halves agree. The leaves that read no
-- environment reuse `eval-rel` at two empty tables with those FFI halves.
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)
open import Once.Denotation.DenotTrace using (CallEnv; module CallEnv)
open import Relation.Binary.PropositionalEquality using (_≡_)

module Once.LinCore.Inline.Sim (fmt : TargetNum) (ρ₁ ρ₂ : CallEnv) (ffi : CallEnv.ffiE ρ₁ ≡ CallEnv.ffiE ρ₂) where

open import Data.Unit using (⊤; tt)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (refl; sym; subst)

open import Once.Spec.Name using (CanonicalName)
open import Once.IR
open import Once.IRTy using (IRTy; ⌈_⌉; ⌈_⌉F; ⌈⟧TI-commute)
import Once.IRTy as II
open import Once.IRTy.WF using (wf-⌈⌉)
open import Once.IR.Semantics.Trace using (unlinkedT; rel-halt)
open import Once.IR.Semantics.Iterative using (T∞; embed)
open import Once.Denotation.DenotTrace using (evalᴰ; cata-ev-algᴰ; callEnv)
open CallEnv using (callsE; ffiE)
open import Once.Denotation.ValueDomain using (⟦_⟧ᴰᴵ)
open import Once.Denotation.Program using (Leaves)
open import Once.Denotation.EvalRel using (RelEnv; eval-rel)
open import Once.Denotation.TraceMonadInfLaws using (RelS; relS-ret; RelS-bind; RelS-embed; RelS-iter∞)
open import Once.Denotation.ValueRel
  using (RelD; FRel; RelD-subst; cfD⁻¹-rel; cfD-rel; seqF∞-rel; sem-cata-rel; RelS-fmap; cμin-rel; anaᴵ-rel)

private
  E₁ : ∀ {A B} → IR A B → ⟦ A ⟧ᴰᴵ → T∞ ⟦ B ⟧ᴰᴵ
  E₁ = evalᴰ fmt ρ₁
  E₂ : ∀ {A B} → IR A B → ⟦ A ⟧ᴰᴵ → T∞ ⟦ B ⟧ᴰᴵ
  E₂ = evalᴰ fmt ρ₂

  -- two empty tables over the two FFI halves: what the leaves that read no table run in
  d₁ d₂ : CallEnv
  d₁ = callEnv (λ f A B a → embed unlinkedT) (ffiE ρ₁)
  d₂ = callEnv (λ f A B a → embed unlinkedT) (ffiE ρ₂)

  dre : RelEnv fmt d₁ d₂
  dre = (λ f A B r → RelS-embed rel-halt) , ffi

------------------------------------------------------------------------
-- 1. ★ THE EVALUATOR, the environments related at the term's calls only.
------------------------------------------------------------------------

-- the two environments' calls of `f : A → B` are related
RelAt : CanonicalName → IRTy → IRTy → Set
RelAt f A B = ∀ {a a′} → RelD ⌈ A ⌉ a a′ → RelS (RelD ⌈ B ⌉) (callsE ρ₁ f A B a) (callsE ρ₂ f A B a′)

-- …at every call of a term
CallsOK : ∀ {A B} → IR A B → Set
CallsOK = Leaves {I = ⊤} (λ _ f A B → RelAt f A B) tt (λ _ → ⊤)

eval-rel-at : ∀ {A B} (ir : IR A B) → CallsOK ir → ∀ {a a′} → RelD ⌈ A ⌉ a a′ → RelS (RelD ⌈ B ⌉) (E₁ ir a) (E₂ ir a′)
eval-rel-at ir@id       _         r = eval-rel fmt dre ir r
eval-rel-at (g ∘ f)     (lg , lf) r = RelS-bind (eval-rel-at f lf r) (λ r′ → eval-rel-at g lg r′)
eval-rel-at ir@fst      _         r = eval-rel fmt dre ir r
eval-rel-at ir@snd      _         r = eval-rel fmt dre ir r
eval-rel-at ⟨ f , g ⟩   (lf , lg) r =
  RelS-bind (eval-rel-at f lf r) (λ rb → RelS-bind (eval-rel-at g lg r) (λ rc → relS-ret (rb , rc)))
eval-rel-at ir@inl      _         r = eval-rel fmt dre ir r
eval-rel-at ir@inr      _         r = eval-rel fmt dre ir r
eval-rel-at (case f g)  (lf , lg) {inj₁ a} {inj₁ a′} r = eval-rel-at f lf r
eval-rel-at (case f g)  (lf , lg) {inj₂ b} {inj₂ b′} r = eval-rel-at g lg r
eval-rel-at (case f g)  _         {inj₁ _} {inj₂ _} ()
eval-rel-at (case f g)  _         {inj₂ _} {inj₁ _} ()
eval-rel-at ir@terminal _         r = eval-rel fmt dre ir r
eval-rel-at initial     _ {()}
eval-rel-at (curry f)   lf        r = relS-ret (λ r′ → eval-rel-at f lf (r , r′))
eval-rel-at ir@apply    _         r = eval-rel fmt dre ir r
eval-rel-at (In w)      _         r = eval-rel fmt dre (In w) r
eval-rel-at (out-μ w)   _         r = eval-rel fmt dre (out-μ w) r
eval-rel-at (Cata {F} w {E₀} {C} alg) la {e , x} {e′ , x′} (re′ , refl) =
  sem-cata-rel (wf-⌈⌉ w) (λ fr → alg-step fr) x
  where
    alg-step : ∀ {l₁ l₂} → FRel (RelS (RelD ⌈ C ⌉)) ⌈ F ⌉F l₁ l₂
             → RelS (RelD ⌈ C ⌉) (cata-ev-algᴰ fmt ρ₁ w alg e l₁) (cata-ev-algᴰ fmt ρ₂ w alg e′ l₂)
    alg-step fr =
      RelS-bind (seqF∞-rel ⌈ F ⌉F fr)
        (λ fl → eval-rel-at alg la (re′ , RelD-subst (sym (⌈⟧TI-commute F C)) (cfD⁻¹-rel (wf-⌈⌉ w) ⌈ C ⌉ fl)))
eval-rel-at (Out w)     _         r = eval-rel fmt dre (Out w) r
eval-rel-at (in-ν w)    _         r = eval-rel fmt dre (in-ν w) r
eval-rel-at (Ana {F} w {E₀} {A₀} c) lc {e , s} {e′ , s′} (re′ , rs) =
  relS-ret (anaᴵ-rel (λ r → RelS-fmap (RelS-fmap (eval-rel-at c lc (re′ , r))
                                        (λ q → cfD-rel (wf-⌈⌉ w) ⌈ A₀ ⌉ (RelD-subst (⌈⟧TI-commute F A₀) q)))
                                      (cμin-rel ⌈ F ⌉F))
                     rs)
eval-rel-at (Iter {E₀} {A₀} {B₀} b) lb {e , s} {e′ , s′} (re′ , rs) =
  RelS-iter∞ {RB = RelD ⌈ B₀ ⌉} {S = RelD ⌈ B₀ II.+ A₀ ⌉}
             {f = λ a → E₁ b (e , a)} {f′ = λ a → E₂ b (e′ , a)}
             (λ r → r) (λ r → eval-rel-at b lb (re′ , r)) (λ ()) (λ ()) rs
eval-rel-at (const II.fits-int v)   _ r = eval-rel fmt dre (const II.fits-int v) r
eval-rel-at (const II.fits-float v) _ r = eval-rel fmt dre (const II.fits-float v) r
eval-rel-at (SigOp si)  _         r = eval-rel fmt dre (SigOp si) r
eval-rel-at (Call f)    c         r = c r

-- with the environments related at every call, every term's calls are
leaves-all : (∀ f A B → RelAt f A B) → ∀ {A B} (ir : IR A B) → CallsOK ir
leaves-all h (g ∘ f)          = leaves-all h g , leaves-all h f
leaves-all h ⟨ f , g ⟩        = leaves-all h f , leaves-all h g
leaves-all h (case f g)       = leaves-all h f , leaves-all h g
leaves-all h (curry f)        = leaves-all h f
leaves-all h (Cata _ alg)     = leaves-all h alg
leaves-all h (Ana _ coalg)    = leaves-all h coalg
leaves-all h (Iter body)      = leaves-all h body
leaves-all h (Call {A} {B} f) = h f A B
leaves-all h id               = tt
leaves-all h fst              = tt
leaves-all h snd              = tt
leaves-all h inl              = tt
leaves-all h inr              = tt
leaves-all h terminal         = tt
leaves-all h initial          = tt
leaves-all h apply            = tt
leaves-all h (In _)           = tt
leaves-all h (out-μ _)        = tt
leaves-all h (Out _)          = tt
leaves-all h (in-ν _)         = tt
leaves-all h (SigOp si)       = tt
leaves-all h (const _ _)      = tt

------------------------------------------------------------------------
-- 2. ★ THE SYNTACTIC RELATION: the formers that wrap a sub-term, and a
-- semantic leaf.
------------------------------------------------------------------------

data Sim : ∀ {A B} → IR A B → IR A B → Set where
  s-sem   : ∀ {A B} {l r : IR A B} → (∀ {a a′} → RelD ⌈ A ⌉ a a′ → RelS (RelD ⌈ B ⌉) (E₁ l a) (E₂ r a′)) → Sim l r
  s-∘     : ∀ {A B C} {g g′ : IR B C} {f f′ : IR A B} → Sim g g′ → Sim f f′ → Sim (g ∘ f) (g′ ∘ f′)
  s-pair  : ∀ {A B C} {f f′ : IR A B} {g g′ : IR A C} → Sim f f′ → Sim g g′ → Sim ⟨ f , g ⟩ ⟨ f′ , g′ ⟩
  s-case  : ∀ {A B C} {f f′ : IR A C} {g g′ : IR B C} → Sim f f′ → Sim g g′ → Sim (case f g) (case f′ g′)
  s-curry : ∀ {A B C π} {f f′ : IR (A II.* B) C} → Sim f f′ → Sim (curry {π = π} f) (curry f′)

-- ★ related terms run related
eval-sim : ∀ {A B} {l r : IR A B} → Sim l r → ∀ {a a′} → RelD ⌈ A ⌉ a a′ → RelS (RelD ⌈ B ⌉) (E₁ l a) (E₂ r a′)
eval-sim (s-sem h)      x = h x
eval-sim (s-∘ sg sf)    x = RelS-bind (eval-sim sf x) (λ x′ → eval-sim sg x′)
eval-sim (s-pair sf sg) x =
  RelS-bind (eval-sim sf x) (λ rb → RelS-bind (eval-sim sg x) (λ rc → relS-ret (rb , rc)))
eval-sim (s-case sf sg) {inj₁ a} {inj₁ a′} x = eval-sim sf x
eval-sim (s-case sf sg) {inj₂ b} {inj₂ b′} x = eval-sim sg x
eval-sim (s-case sf sg) {inj₁ _} {inj₂ _} ()
eval-sim (s-case sf sg) {inj₂ _} {inj₁ _} ()
eval-sim (s-curry sf)   x = relS-ret (λ x′ → eval-sim sf (x , x′))

-- a term related to itself, its calls related
sim-at : ∀ {A B} (ir : IR A B) → CallsOK ir → Sim ir ir
sim-at ir c = s-sem (eval-rel-at ir c)

-- …and so every term, the environments related at every call
sim-refl : RelEnv fmt ρ₁ ρ₂ → ∀ {A B} (ir : IR A B) → Sim ir ir
sim-refl re ir = sim-at ir (leaves-all (λ f A B r → proj₁ re f A B r) ir)

-- a transport of both terms' objects
sim-subst : ∀ {I : Set} (F G : I → IRTy) {i j} (eq : i ≡ j) {l r : IR (F i) (G i)}
          → Sim l r → Sim (subst (λ o → IR (F o) (G o)) eq l) (subst (λ o → IR (F o) (G o)) eq r)
sim-subst F G refl s = s
