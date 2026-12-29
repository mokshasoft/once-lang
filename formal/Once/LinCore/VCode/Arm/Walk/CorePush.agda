-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Walk.CorePush — plan 0.159 arm 4 (rev) B1/B2: ★ THE PUSH STEP'S CORE RUN. The step that
-- builds a cell of the node's head and the accumulator (`push`: `in (inr (v 0 , v 2))`, the build `[v 0, v 2]` of
-- `CoreOpt.Recognise.Accumulate.stepOf`; rev's) stands for that cell (`push-mt`: `NormaliseSound.Mt` up to cells' names,
-- so over the erasure); a walk of it (`Arm.Walk.CoreRun.WalkR`) leaves the list's heads reversed onto the
-- accumulator's (`walk-push`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.List.Relation.Unary.AllPairs using ([]; _∷_)
open import Data.List.Membership.Propositional using (_∈_)

open import Relation.Nullary.Negation.Core using (¬_)
open import Data.Nat.Base using (_+_)
import Data.Nat.Properties
import Data.List
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b)

module Once.LinCore.VCode.Arm.Walk.CorePush
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (μt; Mu; inμ; Bt; LF∙)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; sv-pair; sv-inr; sv-var; sv-in)
open import Once.LinCore.CoreOpt.Recognise.MonoidInversion fmt using (LIST)
open import Once.LinCore.CoreOpt.NormaliseSound fmt ans bw using (Mt; m-in; m-inr; m-pair; m-var)
open import Once.LinCore.Core.Values fmt bw using (MV; mone; mpair; minl; minr; mbase; mmu)
open import Once.LinCore.Events.Semantics fmt ans bw using (er)
open import Once.LinCore.VCode.Arm.Monoid.ImageRun fmt ans bw using (elems)
open import Once.LinCore.VCode.Arm.Walk.CoreRun fmt ans bw using (WalkR; WalkS; wr-nil; wr-cons; σA; σA₀; nodeSyms; acc)

-- ★ the push step: a cell of the node's head and the accumulator
push : SV
push = sv-in (sv-inr (sv-pair (sv-var 0) (sv-var 2)))

-- a list's heads, over its erasure
elemsE : ∀ {b} → Mu (LIST b) → List ⟦ b ⟧b
elemsE (inμ (inj₁ _))       = []
elemsE (inμ (inj₂ (h , t))) = h ∷ elemsE t

-- …the machine value's
elems-er : ∀ {b} (u : MV (μt (LIST b))) → elems u ≡ elemsE (er u)
elems-er (mmu i (minl mone))                = refl
elems-er (mmu i (minr (mpair (mbase h) t))) = cong (h ∷_) (elems-er t)

-- the heads reversed onto a list
revOnto : ∀ {A : Set} → List A → List A → List A
revOnto []       ys = ys
revOnto (x ∷ xs) ys = revOnto xs (x ∷ ys)

revOnto-map : ∀ {A B : Set} (f : A → B) xs ys → map f (revOnto xs ys) ≡ revOnto (map f xs) (map f ys)
revOnto-map f []       ys = refl
revOnto-map f (x ∷ xs) ys = revOnto-map f xs (x ∷ ys)

revOnto-length : ∀ {A : Set} (xs ys : List A) → Data.List.length (revOnto xs ys) ≡ Data.List.length xs + Data.List.length ys
revOnto-length []       ys = refl
revOnto-length (x ∷ xs) ys = trans (revOnto-length xs (x ∷ ys)) (Data.Nat.Properties.+-suc (Data.List.length xs) (Data.List.length ys))

-- an element of the reversed-onto list: of the one or the other
∈-revOnto : ∀ {A : Set} {z : A} xs ys → z ∈ revOnto xs ys → z ∈ xs ⊎ z ∈ ys
∈-revOnto []       ys m = inj₂ m
∈-revOnto (x ∷ xs) ys m = by (∈-revOnto xs (x ∷ ys) m)
  where
    by : _ ⊎ _ → _ ⊎ _
    by (inj₁ m′)         = inj₁ (there m′)
    by (inj₂ (here e))   = inj₁ (here e)
    by (inj₂ (there m′)) = inj₂ m′

all-revOnto : ∀ {A : Set} {P : A → Set} {xs ys} → All P xs → All P ys → All P (revOnto xs ys)
all-revOnto []       qs = qs
all-revOnto (p ∷ ps) qs = all-revOnto ps (p ∷ qs)

-- ★ two distinct lists apart, reversed one onto the other: distinct
uniq-revOnto : ∀ {A : Set} {xs ys : List A} → Unique xs → Unique ys → All (λ x → All (λ y → ¬ x ≡ y) ys) xs → Unique (revOnto xs ys)
uniq-revOnto {xs = []}     []       uy []       = uy
uniq-revOnto {xs = x ∷ xs} (nx ∷ ux) uy (d ∷ ds) = uniq-revOnto ux (d ∷ uy) (zipA nx ds)
  where
    zipA : ∀ {zs} → All (λ z → ¬ x ≡ z) zs → All (λ z → All (λ y → ¬ z ≡ y) _) zs → All (λ z → All (λ y → ¬ z ≡ y) (x ∷ _)) zs
    zipA []       []       = []
    zipA (n ∷ ns) (e ∷ es) = ((λ q → n (sym q)) ∷ e) ∷ zipA ns es

-- ★ the push step stands for the cell of the node's head and the accumulator
push-mt : ∀ {b} {x : ⟦ b ⟧b} {a₀ : Mu (LIST b)} {v′ : MV (μt (LIST b))}
        → Mt (σA (nodeSyms x) (μt (LIST b)) a₀) push (μt (LIST b)) v′ → elemsE (er v′) ≡ x ∷ elemsE a₀
push-mt {b} {x} {a₀} (m-in (m-inr (m-pair (m-var p0) (m-var p2)))) = cong₂ _∷_ (hd p0) (tl p2)
  where
    hd : ∀ {d} → σA₀ (nodeSyms x) (μt (LIST b)) a₀ 0 (Bt b) d → d ≡ x
    hd (inj₁ (_ , _ , here refl , refl)) = refl
    hd (inj₁ (_ , _ , there () , _))
    hd (inj₂ (() , _))
    tl : ∀ {d} → σA₀ (nodeSyms x) (μt (LIST b)) a₀ 2 (μt (LIST b)) d → elemsE d ≡ elemsE a₀
    tl (inj₁ (_ , _ , here () , _))
    tl (inj₁ (_ , _ , there () , _))
    tl (inj₂ (refl , acc)) = refl

-- ★★ a chain of a step that is a cons: the words reversed onto the accumulator's (a list's push, `walk-push`; a tree's,
-- `Arm.Walk.CoreRunT.walk-pushT`)
walk-cons : ∀ {b} {St : ⟦ b ⟧b → Mu (LIST b) → MV (μt (LIST b)) → Set}
          → (∀ {x a₀ v′} → St x a₀ v′ → elemsE (er v′) ≡ x ∷ elemsE a₀)
          → ∀ {xs a₀ w} → WalkS St xs a₀ w → elemsE w ≡ revOnto xs (elemsE a₀)
walk-cons c wr-nil = refl
walk-cons c {xs = x ∷ xs} (wr-cons s r) = trans (walk-cons c r) (cong (revOnto xs) (c s))

-- ★★ a walk of the push step: the heads reversed onto the accumulator's
walk-push : ∀ {b} {xs : List ⟦ b ⟧b} {a₀ w : Mu (LIST b)}
          → WalkR push {b} {μt (LIST b)} xs a₀ w → elemsE w ≡ revOnto xs (elemsE a₀)
walk-push = walk-cons push-mt
