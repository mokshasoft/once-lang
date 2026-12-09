-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.Image.NoHalt (was `NoHalt`, T4b) — plan 0.146 B1.5 (D445, D448): a run that gives a
-- value holds no halt (its trace's i/o is calls only). Split from
-- `AgreeRun` for its build time (each module under 60 s alone).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.All.Properties using (++⁺)
open import Data.Sum.Base using (inj₁)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; sym; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.Image.NoHalt
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt
open import Once.IR.Semantics.Trace using (T)
open import Once.LinCore.Core.Meaning fmt ans
open import Once.LinCore.Events.Semantics fmt ans bw
open import Once.LinCore.Core.Values fmt bw
open import Once.LinCore.Events.FreeMonoid using (Weave)

------------------------------------------------------------------------
-- 1. A run that gives a value holds no halt
------------------------------------------------------------------------

IsCall : Io → Set
IsCall (io-call _ _ _) = ⊤
IsCall (io-halt _ _)   = ⊥

NoHalt : Trace → Set
NoHalt t = All IsCall (ios t)

private
  nh-++ : ∀ t₁ t₂ → NoHalt t₁ → NoHalt t₂ → NoHalt (t₁ ++ t₂)
  nh-++ t₁ t₂ a b = subst (All IsCall) (sym (ios-++ t₁ t₂)) (++⁺ a b)

  -- D508: a fold's free, whenever it is, shows nothing
  nh-cata : ∀ {B} w i (o : Outcome B) t₁ t₂ → NoHalt (t₁ ++ t₂) → NoHalt (cataTrace w i o t₁ t₂)
  nh-cata w i o t₁ t₂ = subst (All IsCall) (sym (ios-cata w i o t₁ t₂))

  nh-[] : ∀ t → ios t ≡ [] → NoHalt t
  nh-[] t q = subst (All IsCall) (sym q) []

  path-nh : ∀ {X : Set} {b : T X} {t x} → OpPath b t (inj₁ x) → NoHalt t
  path-nh p-ret      = []
  path-nh (p-call p) = tt ∷ path-nh p

mutual
  gives-nh : ∀ {Γ} {ds : Defs Γ} {E A B} {f : Tm Γ E A B} {e v n w n′ t} → Run ds f e v n (gives w n′) t → NoHalt t
  gives-nh (r-move _) = []
  gives-nh (r-∘ {t₁ = t₁} {t₂} rg (go-on rf)) = nh-++ t₁ t₂ (gives-nh′ rg) (gives-nh rf)
  gives-nh (r-⊗ {t₁ = t₁} {t₂} rf (go-on (fm-gives rg))) = nh-++ t₁ t₂ (gives-nh′ rf) (gives-nh rg)
  gives-nh {t = t} (r-leaf l) = nh-[] t (leaf-ios l)
  gives-nh (r-view {t = t} vw r) = subst (All IsCall) (sym (view-ios vw t)) (gives-nh r)
  gives-nh (r-call {t = t} c r) = subst (All IsCall) (sym (call-ios c t)) (gives-nh r)
  gives-nh (r-cata {i = i} {o = o} {t₁ = t₁} {t₂} w rm (go-on ra)) = nh-cata w i o t₁ t₂ (nh-++ t₁ t₂ (gives-nhM′ rm) (gives-nh ra))
  gives-nh (r-cata-reuse {t₁ = t₁} {t₂} rm (go-on (fm-gives rg))) = nh-++ t₁ t₂ (gives-nhM′ rm) (gives-nh rg)
  gives-nh (r-bcata {t₁ = t₁} {t₂} rm (go-on ra)) = nh-++ t₁ t₂ (gives-nhB′ rm) (gives-nh ra)
  gives-nh (r-lend (fm-gives r)) = gives-nh r
  gives-nh (r-op p) = path-nh p
  gives-nh (r-iter {t₁ = t₁} r (go-on done)) = nh-++ t₁ [] (gives-nh r) []
  gives-nh (r-iter {t₁ = t₁} {t₂} r (go-on (again rn))) = nh-++ t₁ t₂ (gives-nh r) (gives-nh rn)
  gives-nh (r-tmp r wv p) = subst (All IsCall) (sym (ios-weave wv)) (gives-nh r)

  -- a sub-run that gave (any outcome type)
  gives-nh′ : ∀ {Γ} {ds : Defs Γ} {E A B} {f : Tm Γ E A B} {e v n w n′ t} → Run ds f e v n (gives w n′) t → NoHalt t
  gives-nh′ = gives-nh

  gives-nhM′ : ∀ {Γ} {ds : Defs Γ} {E A F} {alg : Tm Γ E (LF∙ F A) A} {e : MV E} {G x n w n′ t}
             → RunMap ds F alg e G x n (gives w n′) t → NoHalt t
  gives-nhM′ (m-id r) = gives-nh r
  gives-nhM′ m-one = []
  gives-nhM′ m-b = []
  gives-nhM′ m-μ = []
  gives-nhM′ (m-inl (fm-gives r)) = gives-nhM′ r
  gives-nhM′ (m-inr (fm-gives r)) = gives-nhM′ r
  gives-nhM′ (m-pair {t₁ = t₁} {t₂} r (go-on (fm-gives r′))) = nh-++ t₁ t₂ (gives-nhM′ r) (gives-nhM′ r′)

  gives-nhB′ : ∀ {Γ} {ds : Defs Γ} {E A F p} {alg : Tm Γ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A} {e : MV E} {G x n w n′ t}
             → RunMapB ds F p alg e G x n (gives w n′) t → NoHalt t
  gives-nhB′ (b-id r) = gives-nh r
  gives-nhB′ b-one = []
  gives-nhB′ b-b = []
  gives-nhB′ b-μ = []
  gives-nhB′ (b-inl (fm-gives r)) = gives-nhB′ r
  gives-nhB′ (b-inr (fm-gives r)) = gives-nhB′ r
  gives-nhB′ (b-pair {t₁ = t₁} {t₂} r (go-on (fm-gives r′))) = nh-++ t₁ t₂ (gives-nhB′ r) (gives-nhB′ r′)

------------------------------------------------------------------------
-- 2. An op's giving run: its contract path, under temporaries woven in.
-- Split once here (a small module), not at each use: matching a run at
-- `lop s` rules out every other constructor by index unification.
------------------------------------------------------------------------

op-elim : ∀ {Γ} {ds : Defs Γ} {E} {s : Sig} {e : MV E} {x : MV ⌜ sdom s ⌝}
          (P : MV ⌜ scod s ⌝ → ℕ → ℕ → Trace → Set)
        → (∀ {y₀ n t} → OpPath (opF s (toF (sdom s) (er x))) t (inj₁ y₀) → P (mvF (scod s) y₀) n n t)
        → (∀ {y n n′ t ts t′} → Run ds (lop s) e x n (gives y n′) t → P y n n′ t
             → Weave tmp t ts t′ → TPost (gives y n′) (tmps ts) → P y n n′ t′)
        → ∀ {y n n′ t} → Run ds (lop s) e x n (gives y n′) t → P y n n′ t
op-elim P po pt (r-op p)        = po p
op-elim P po pt (r-tmp r wv tp) = pt r (op-elim P po pt r) wv tp
