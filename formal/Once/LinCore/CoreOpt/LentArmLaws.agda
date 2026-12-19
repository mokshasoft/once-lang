-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.CoreOpt.LentArmLaws — plan 0.159 T3b S6b (D768; docs/design/t3b/design.md §3.3):
-- `CoreOpt.LentArm`'s rewrite runs the same, in `kt-sound`'s form (plain bisimilarity, one meaning
-- of the labels `ρ`):
--
--   * `bcata-cong`: the lent fold respects bisimilar algebras (`Laws.cata-cong`'s twin over
--     `bcataC`, D520: every layer lent the same environment);
--   * `step-sound`: a candidate's step runs as the candidate: the producer computes the closures
--     of `k` (`Laws.known-sound`) and the algebra, at `k⊗ kid k`, runs as its substitution
--     (`Laws.sub-sound`): the layer itself is not substituted (`kid`);
--   * `lentAt-sound`: the rewrite at a composite, gated or not, runs as the composite.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)

module Once.LinCore.CoreOpt.LentArmLaws (fmt : TargetNum) (ans : FFIAnswers) where

open import Data.Nat using (ℕ; zero; suc)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
import Data.Bool
open import Once.SourcePath using (SrcPath)
open import Once.IR.Semantics.Iterative using (T∞)
open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.Core.Meaning fmt ans
open Sem using (Lᶜ; bcataC; travS)
open import Once.LinCore.Events.Bisimilarity fmt ans
  using (_≈_; ≈-refl; ≈-trans; ≈-sym; >>=-cong; _≈[_]_; ret≈R; >>=-congR; fmap-congR; ≈→≈R; ≈R→≈)
open import Once.LinCore.CoreOpt.Rewrite fmt using (KEnv; kid; k⊗; sub)
open import Once.LinCore.CoreOpt.Lifted fmt using (Known; known?)
open import Once.LinCore.CoreOpt.MaybeLaws fmt using (OkM)
open import Once.LinCore.CoreOpt.Laws fmt ans using (KT; SubQ; sub-sound; KnownS; known-sound)
open import Once.LinCore.CoreOpt.Recognise.Verdict fmt using (Verdict; forward-monoid; general; store-map)
open import Once.LinCore.CoreOpt.LentArm fmt
  using (LAlg; lentC; Cand; cand; stepS; stepK; step; steps; again; candC; pickL; candVerdict; lentAt)
open import Once.LinCore.CoreOpt.Normalise fmt using (cap)

module _ {Γ : Cx} (ρ : Env Γ) where

  ----------------------------------------------------------------------
  -- the lent fold respects bisimilar algebras
  ----------------------------------------------------------------------

  mutual
    bcata-cong : ∀ F {X : Set} {alg alg′ : FS F (Mu F) → FS (shapeF F) X → T∞ X}
               → (∀ w y → alg w y ≈ alg′ w y) → ∀ x → bcataC ρ F alg x ≈ bcataC ρ F alg′ x
    bcata-cong F aa (inμ w) = >>=-cong (travS-cong F F aa w) (aa w)

    travS-cong : ∀ F G {X : Set} {alg alg′ : FS F (Mu F) → FS (shapeF F) X → T∞ X}
               → (∀ w y → alg w y ≈ alg′ w y) → ∀ w → travS ρ F G alg w ≈ travS ρ F G alg′ w
    travS-cong F Idf      aa y        = bcata-cong F aa y
    travS-cong F Kone     aa y        = ≈-refl
    travS-cong F Kzero    aa ()
    travS-cong F (Kb _)   aa y        = ≈-refl
    travS-cong F (Kμ _)   aa y        = ≈-refl
    travS-cong F (G ⊕f H) aa (inj₁ y) = >>=-cong (travS-cong F G aa y) (λ _ → ≈-refl)
    travS-cong F (G ⊕f H) aa (inj₂ z) = >>=-cong (travS-cong F H aa z) (λ _ → ≈-refl)
    travS-cong F (G ⊗f H) aa (y , z)  = >>=-cong (travS-cong F G aa y) (λ u → >>=-cong (travS-cong F H aa z) (λ _ → ≈-refl))

  ----------------------------------------------------------------------
  -- ★ ONE STEP: known closures, the algebra substituted
  ----------------------------------------------------------------------

  -- two composites at one path run the same
  SameC : ∀ {F S R} (a : SrcPath) (p : lentOn ≡ Data.Bool.true) → Tm Γ (μt F) S (One ⊗t R) → Tm Γ (μt F) S (One ⊗t R) → Set
  SameC {F} {S} a p t t′ = ∀ (e : ⟦ μt F ⟧) (s : ⟦ S ⟧) → Lᶜ ρ t e s ≈ Lᶜ ρ t′ e s

  -- the producer's closures (`k` over `p′`), the algebra at `k⊗ kid k`: the composite runs the same
  comp-sound : ∀ {F S X X′ R} (a : SrcPath) (p : lentOn ≡ Data.Bool.true) (alg : LAlg Γ F X R) (q : Tm Γ One S X)
               (k : KEnv {Γ} X X′) (alg′ : LAlg Γ F X′ R) (p′ : Tm Γ One S X′)
             → (∀ (u : ⟦ One ⟧) (x : ⟦ S ⟧) → Lᶜ ρ q u x ≈[ KT ρ k ] Lᶜ ρ p′ u x)
             → SubQ ρ (k⊗ kid k) alg alg′
             → ∀ e s → Lᶜ ρ (lentC a p alg q) e s ≈ Lᶜ ρ (lentC a p alg′ p′) e s
  comp-sound {F} a p alg q k alg′ p′ kn sq e s =
    ≈R→≈ (λ eq → eq)
      (>>=-congR {R = λ u v → proj₂ u ≡ proj₂ v}
        (>>=-congR {R = λ u v → KT ρ k (proj₁ u) (proj₁ v)}
          (>>=-congR {R = KT ρ k} (kn tt s) (λ kt → ret≈R kt))
          (λ kt → fmap-congR {R = _≡_}
                    (≈→≈R (λ _ → refl) (bcata-cong F (λ w y → sq (refl , kt) _) e))
                    (λ eq → eq)))
        (λ { refl → >>=-congR {R = _≡_} (ret≈R refl) (λ { refl → fmap-congR {R = _≡_} (ret≈R refl) (λ { refl → refl }) }) }))

  -- the substitution's outcome
  stepS-ok : ∀ {F S X X′ R} (a : SrcPath) (p : lentOn ≡ Data.Bool.true) (alg : LAlg Γ F X R) (q : Tm Γ One S X)
             (k : KEnv {Γ} X X′) (p′ : Tm Γ One S X′)
           → (∀ (u : ⟦ One ⟧) (x : ⟦ S ⟧) → Lᶜ ρ q u x ≈[ KT ρ k ] Lᶜ ρ p′ u x)
           → (n : Maybe (LAlg Γ F X′ R)) → OkM (SubQ ρ (k⊗ kid k) alg) n
           → OkM (λ c′ → SameC a p (lentC a p alg q) (candC a p c′)) (stepS p′ n)
  stepS-ok a p alg q k p′ kn (just alg′) sq = comp-sound a p alg q k alg′ p′ kn sq
  stepS-ok a p alg q k p′ kn nothing    sq = tt

  -- what `known?` read of the producer
  stepK-ok : ∀ {F S X R} (a : SrcPath) (p : lentOn ≡ Data.Bool.true) (alg : LAlg Γ F X R) (q : Tm Γ One S X)
           → (m : Maybe (Known Γ One S X)) → KnownS ρ q m
           → OkM (λ c′ → SameC a p (lentC a p alg q) (candC a p c′)) (stepK alg m)
  stepK-ok a p alg q (just (X′ , k , p′)) kn = stepS-ok a p alg q k p′ kn (sub (k⊗ kid k) alg) (sub-sound ρ (k⊗ kid k) alg)
  stepK-ok a p alg q nothing              kn = tt

  -- ★ a step runs as the candidate it starts from
  step-sound : ∀ {F S R} (a : SrcPath) (p : lentOn ≡ Data.Bool.true) (c : Cand Γ F S R)
             → OkM (λ c′ → SameC a p (candC a p c) (candC a p c′)) (step c)
  step-sound a p (cand alg q) = stepK-ok a p alg q (known? q) (known-sound ρ q)

  -- ★ the steps repeated
  mutual
    steps-sound : ∀ {F S R} (a : SrcPath) (p : lentOn ≡ Data.Bool.true) (n : ℕ) (c : Cand Γ F S R)
                → SameC a p (candC a p c) (candC a p (steps n c))
    steps-sound a p zero    c = λ e s → ≈-refl
    steps-sound a p (suc n) c = again-sound a p n c (step c) (step-sound a p c)

    again-sound : ∀ {F S R} (a : SrcPath) (p : lentOn ≡ Data.Bool.true) (n : ℕ) (c : Cand Γ F S R)
                → (m : Maybe (Cand Γ F S R)) → OkM (λ c′ → SameC a p (candC a p c) (candC a p c′)) m
                → SameC a p (candC a p c) (candC a p (again n c m))
    again-sound a p n c (just c′) ok = λ e s → ≈-trans (ok e s) (steps-sound a p n c′ e s)
    again-sound a p n c nothing   ok = λ e s → ≈-refl

  -- the gate keeps one of two terms that run the same
  pickL-sound : ∀ {E A B} (v : Verdict) (old new : Tm Γ E A B)
              → (∀ e x → Lᶜ ρ old e x ≈ Lᶜ ρ new e x) → ∀ e x → Lᶜ ρ (pickL v old new) e x ≈ Lᶜ ρ old e x
  pickL-sound (forward-monoid m) old new same e x = ≈-sym (same e x)
  pickL-sound (general r)        old new same e x = ≈-sym (same e x)
  pickL-sound (store-map m)      old new same e x = ≈-sym (same e x)

  -- ★★ THE REWRITE AT ONE COMPOSITE RUNS AS THE COMPOSITE
  lentAt-sound : ∀ {F S X R} (ds : Defs Γ) (a : SrcPath) (p : lentOn ≡ Data.Bool.true) (alg : LAlg Γ F X R) (q : Tm Γ One S X)
               → ∀ e s → Lᶜ ρ (lentAt ds a p alg q) e s ≈ Lᶜ ρ (lentC a p alg q) e s
  lentAt-sound ds a p alg q =
    pickL-sound (candVerdict ds p (steps cap (cand alg q))) (lentC a p alg q) (candC a p (steps cap (cand alg q)))
                (steps-sound a p cap (cand alg q))
