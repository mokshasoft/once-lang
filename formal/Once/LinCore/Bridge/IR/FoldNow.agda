{-# OPTIONS --guardedness #-}
------------------------------------------------------------------------
-- Once.LinCore.Bridge.IR.FoldNow (was `FoldNow`, T4b):
-- ★ D522 (A1): AN IR FOLD WHOSE ALGEBRA RETURNS AT ONCE RETURNS AT ONCE, up to
-- bisimilarity (`OptimizeQuiet.quiet-now` proves it at a definitional return
-- for an effect-free algebra; here the algebra is a closure's application,
-- known only to return at once up to `≈`). By the fold's induction
-- (`sem-cata-rel`): a layer whose children return at once is sequenced at once.
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)

module Once.LinCore.Bridge.IR.FoldNow (fmt : TargetNum) (ans : FFIAnswers) where

open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; subst)

import Once.Spec.Type as ST
import Once.IR as M
import Once.IRTy as I
open import Once.IRTy using (IRTy; ⌈_⌉F)
open import Once.IRTy.WF using (wf-⌈⌉)
open import Once.Denotation.ValueDomain using (⟦_⟧ᴰᴵ)
open import Once.Denotation.DenotTrace using (evalᴰ; CallEnv; cata-ev-algᴰ)
open import Once.Denotation.ValueRel using (FRel; fr-K; fr-Id; fr-inl; fr-inr; fr-pair; sem-cata-rel)
open import Once.IR.Semantics.Iterative using (T∞; return∞; seqF∞)
open import Once.LinCore.Events.Bisimilarity fmt ans using (_≈_; ≈-refl; ≈-trans; >>=-cong; ret-bind)

module _ (ρ : CallEnv) where

  -- returns at once, up to bisimilarity
  NowE : ∀ {X : Set} → T∞ X → Set
  NowE {X} m = Σ X (λ c → m ≈ return∞ c)

  seqE : ∀ {m} (G : ST.Fun m) {X : Set} {l l′} → FRel {X = T∞ X} {Y = T∞ X} (λ a _ → NowE a) G l l′ → NowE (seqF∞ G l)
  seqE (ST.K _)   fr-K          = _ , ≈-refl
  seqE ST.Id      (fr-Id n)     = n
  seqE (G ST.⊕ H) (fr-inl r)    = inj₁ (fst (seqE G r)) , ≈-trans (>>=-cong (snd (seqE G r)) (λ _ → ≈-refl)) ret-bind
  seqE (G ST.⊕ H) (fr-inr r)    = inj₂ (fst (seqE H r)) , ≈-trans (>>=-cong (snd (seqE H r)) (λ _ → ≈-refl)) ret-bind
  seqE (G ST.⊗ H) (fr-pair r q) =
    (fst (seqE G r) , fst (seqE H q))
    , ≈-trans (>>=-cong (snd (seqE G r)) (λ _ → ≈-refl))
        (≈-trans ret-bind (≈-trans (>>=-cong (snd (seqE H q)) (λ _ → ≈-refl)) ret-bind))

  cataE : ∀ {F} (w : I.WellFormedFI F) {E C : IRTy} (alg : M.IR (E I.* I.⟦ F ⟧TI C) C) (e : ⟦ E ⟧ᴰᴵ)
        → (∀ v → NowE (evalᴰ fmt ρ alg (e , v))) → ∀ x → NowE (evalᴰ fmt ρ (M.Cata w alg) (e , x))
  cataE {F} w {E} {C} alg e h x = sem-cata-rel (wf-⌈⌉ w) {R = λ m _ → NowE m} {alg₁ = A₁} {alg₂ = A₁} step x
    where
      A₁ = cata-ev-algᴰ fmt ρ {F} {E} {C} w alg e
      step : ∀ {l l′} → FRel (λ m _ → NowE m) ⌈ F ⌉F l l′ → NowE (A₁ l)
      step {l} fr = fst (h _) , ≈-trans (>>=-cong (snd (seqE ⌈ F ⌉F fr)) (λ _ → ≈-refl)) (≈-trans ret-bind (snd (h _)))

  -- the fold's algebra as `cataM` builds it: the algebra's closure applied, along the layer's equation
  algNow : ∀ {P Q C : IRTy} {π} (eq : P ≡ Q) (e : ⟦ P I.⇛[ π ] C ⟧ᴰᴵ) → (∀ b → NowE (e b))
         → ∀ v → NowE (evalᴰ fmt ρ (subst (λ o → M.IR ((P I.⇛[ π ] C) I.* o) C) eq (M.apply M.∘ M.⟨ M.fst , M.snd ⟩)) (e , v))
  algNow refl e h v = fst (h v) , ≈-trans (>>=-cong (≈-trans ret-bind ret-bind) (λ _ → ≈-refl)) (≈-trans ret-bind (snd (h v)))
