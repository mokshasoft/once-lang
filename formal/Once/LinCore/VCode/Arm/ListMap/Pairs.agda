-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.ListMap.Pairs — plan 0.159 arm 5 (list-map) B2(c): ★ WHAT A COVERED MAP'S FOLD COMPUTES, PER
-- ELEMENT. Where the cover read the map (`Arm.ListMap.Cover.MapRead`: nil a nil, cons one cell of `h` before the folded
-- tail, `h` of the element's word alone), the fold's value (`Arm.ListMap.CoreRun.MapR`) is a list whose elements are
-- `h`'s, one an element of the list folded: the pairs of an element and its image (`mapR-pairs`), each `h`'s at the
-- element's symbol alone (`mt-own0`: what reads symbol 0 alone stands for the same where symbol 0 does) — the loop's
-- `Ok` (`Arm.ListMap.StepRun.MS.Word`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All
open import Data.Bool.Base using (true; false; _∧_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b)

module Once.LinCore.VCode.Arm.ListMap.Pairs
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (LTy; ⟦_⟧; μt; Bt)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; sv-inl; sv-inr; sv-pair; sv-var; sv-in)
open import Once.LinCore.CoreOpt.Recognise.MonoidInversion fmt using (LIST)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (own)
open import Once.LinCore.CoreOpt.NormaliseSound fmt ans bw using (Asg; module Asg; Mt; m-unit; m-pair; m-var; m-lit; m-op; m-in; m-inl; m-inr;
  m-hidden; m-lam1; m-lamω; m-lamωᶜ; m-ct; m-condˡ; m-condʳ; m-app)
open import Once.LinCore.Core.Values fmt bw using (MV; mbase; mmu; minl; minr; mpair)
open import Once.LinCore.Events.Semantics fmt ans bw using (er)
open import Once.LinCore.VCode.Arm.Monoid.ImageRun fmt ans bw using (elems)
open import Once.LinCore.VCode.Arm.Walk.CorePush fmt ans bw using (elemsE; elems-er)
open import Once.LinCore.VCode.Arm.Walk.CoreRun fmt ans bw using (AccE; acc)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (σS)
open import Once.LinCore.VCode.Arm.ListMap.CoreRun fmt ans bw using (σM; nodeSyms; MapR; mr-nil; mr-cons)

private
  ∧-l : ∀ {a b} → a ∧ b ≡ true → a ≡ true
  ∧-l {true} _ = refl
  ∧-r : ∀ {a b} → a ∧ b ≡ true → b ≡ true
  ∧-r {true} e = e

  accE : ∀ {B a d} → AccE B a B d → a ≡ d
  accE acc = refl

-- ★ what reads symbol 0 alone stands for the same where symbol 0 stands for the same
mt-own0 : ∀ {σ σ′ : Asg} {h B y} → own [] 1 h ≡ true → (∀ {A d} → Asg.at σ 0 A d → Asg.at σ′ 0 A d) → Mt σ h B y → Mt σ′ h B y
mt-own0 o f m-unit             = m-unit
mt-own0 o f (m-pair ma mb)     = m-pair (mt-own0 (∧-l o) f ma) (mt-own0 (∧-r o) f mb)
mt-own0 o f (m-var {zero} q)   = m-var (f q)
mt-own0 () f (m-var {suc k} q)
mt-own0 o f m-lit              = m-lit
mt-own0 o f (m-op eB mx ey q)  = m-op eB (mt-own0 (∧-r o) f mx) ey q
mt-own0 () f (m-inl _)
mt-own0 () f (m-inr _)
mt-own0 () f m-hidden
mt-own0 () f (m-lam1 _)
mt-own0 () f (m-lamω _)
mt-own0 () f (m-lamωᶜ _)
mt-own0 () f (m-ct _)
mt-own0 () f (m-in _)
mt-own0 () f (m-condˡ _ _)
mt-own0 () f (m-condʳ _ _)
mt-own0 () f (m-app _ _ _)

-- symbol 0 of a node's step is the node's word
m0 : ∀ {b₁} {x : ⟦ b₁ ⟧b} {B a A d} → Asg.at (σM (nodeSyms x) B a) 0 A d → Asg.at (σS (nodeSyms x)) 0 A d
m0 (inj₁ q)       = q
m0 (inj₂ (() , _))

-- ★ the pairs of an element and its image: the folded list's elements, the answer's, each `h`'s at its element
MapPairs : ∀ {b₁ b₂} (h : SV) → List ⟦ b₁ ⟧b → MV (μt (LIST b₂)) → Set
MapPairs {b₁} {b₂} h xs w =
  Σ (List (⟦ b₁ ⟧b × ⟦ b₂ ⟧b)) λ ps → map proj₁ ps ≡ xs × elems w ≡ map proj₂ ps
    × All (λ p → Mt (σS (nodeSyms (proj₁ p))) h (Bt b₂) (mbase (proj₂ p))) ps

mapR-pairs : ∀ {b₁ b₂} {zv h : SV} {xs : List ⟦ b₁ ⟧b} {w : MV (μt (LIST b₂))} → own [] 1 h ≡ true
           → MapR (sv-in (sv-inl zv)) (sv-in (sv-inr (sv-pair h (sv-var 1)))) (μt (LIST b₂)) xs w → MapPairs h xs w
mapR-pairs o (mr-nil (m-in (m-inl _))) = [] , refl , refl , Data.List.Relation.Unary.All.[]
mapR-pairs o (mr-cons {x = x} {w = wt} r (m-in {i = i} (m-inr (m-pair {y = t} (mh {- at mbase y -}) (m-var q))))) = by mh q
  where
    IH = mapR-pairs o r
    by : ∀ {u} → Mt _ _ (Bt _) u → _ → MapPairs _ (x ∷ _) (mmu i (minr (mpair u t)))
    by {mbase y} mh′ (inj₂ (_ , e)) =
        (x , y) ∷ proj₁ IH
      , cong (x ∷_) (proj₁ (proj₂ IH))
      , cong (y ∷_) (trans (elems-er t) (trans (cong elemsE (sym (accE e))) (trans (sym (elems-er wt)) (proj₁ (proj₂ (proj₂ IH))))))
      , mt-own0 o (λ {A} {d} q′ → m0 {x = x} {B = μt (LIST _)} {a = er wt} {A = A} {d = d} q′) mh′ Data.List.Relation.Unary.All.∷ proj₂ (proj₂ (proj₂ IH))
    by {mbase y} mh′ (inj₁ (_ , _ , _ , ()))
