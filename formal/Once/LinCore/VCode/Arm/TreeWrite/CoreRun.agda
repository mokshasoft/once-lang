-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.CoreRun — plan 0.159, the other tree walks, map B2: ★★ A TREE WRITTEN NODE BY NODE
-- RUNS IN THE CORE, on any tree (`Recursion.CoreRun.InductionA` at the walk reader's node input `layIn G 0`). Its
-- children's answers are trees, so a layer's symbols are typed values (`TSyms`), each field's: the node's words, and
-- each child's answer up to its cells' names (`er`). The value at a node: what the node's normal form `c` stands for at
-- the layer of the children's answers (`map-node-mt`), as `TreeWalk.CoreRun.walk-node-mt` for the sum.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; _<ᵇ_)
open import Data.Unit.Base using (tt)
open import Data.Bool.Base using (true)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Relation.Unary.Any using (here)
open import Data.Maybe.Base using (just)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.VCode.Arm.TreeWrite.CoreRun (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LTy; ⟦_⟧; Bt; LF; LF∙; μt; Kone; _⊕f_; owns)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; sv-unit; sv-inl; sv-inr; envOf; normal)
open import Once.LinCore.CoreOpt.NormaliseSound fmt ans bw using (Asg₀; erAsg; Asg; NoFn; Mt; m-unit; m-pair; m-inr; m-var;
  module Out; normal-sound)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mone; mpair; minr; mbase; mmu)
open import Once.LinCore.Events.Semantics fmt ans bw using (er)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (layIn; kidsOf)
open import Once.LinCore.VCode.Arm.Monoid.ImageRun fmt ans bw using (env-mt)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat; f-id; f-one; f-b; f-pair; module InductionA)
open import Once.LinCore.VCode.Arm.Recursion.Step fmt ans bw using (RecOutW; module RecOutW)
open import Once.LinCore.VCode.Arm.Walk.CoreRun fmt ans bw using (NotFn)

------------------------------------------------------------------------
-- 1. Typed symbols: a field's number and its value
------------------------------------------------------------------------

TSyms : Set
TSyms = List (ℕ × Σ LTy ⟦_⟧)

σT₀ : TSyms → Asg₀
σT₀ ts k A d = NotFn A × (k , (A , d)) ∈ ts

σT : TSyms → Asg
σT ts = erAsg (σT₀ ts)

noT : ∀ ts → NoFn (σT ts)
noT ts k (() , _)

-- a layer's fields from `i`: each word its own value, each child its answer
layInT : ∀ {A G} → Flat G → ℕ → MV (LF∙ G A) → TSyms
layInT {A} f-id i y = (i , (A , er y)) ∷ []
layInT f-one i y = []
layInT (f-b {b}) i (mbase h) = (i , (Bt b , h)) ∷ []
layInT {A} (f-pair {G} fg fh) i (mpair x y) = layInT fg i x ++ layInT fh (proj₂ (layIn G i)) y

-- ★ a layer's symbols stand for its fields' values
mt-layInT : ∀ {A G} → NotFn A → (fG : Flat G) (i : ℕ) (y : MV (LF∙ G A)) (ts : TSyms) → (∀ {e} → e ∈ layInT fG i y → e ∈ ts)
          → Mt (σT ts) (proj₁ (layIn G i)) (LF∙ G A) y
mt-layInT nA f-id i y ts s = m-var (nA , s (here refl))
mt-layInT nA f-one i mone ts s = m-unit
mt-layInT nA (f-b {b}) i (mbase h) ts s = m-var (tt , s (here refl))
mt-layInT nA (f-pair {G} fg fh) i (mpair x y) ts s =
  m-pair (mt-layInT nA fg i x ts (λ m → s (∈-++⁺ˡ m))) (mt-layInT nA fh (proj₂ (layIn G i)) y ts (λ m → s (∈-++⁺ʳ (layInT fg i x) m)))

------------------------------------------------------------------------
-- 2. ★★ The run, on any tree, and its value at a node
------------------------------------------------------------------------

module MapRun {Γ} (ds : Defs Γ) {E G A} (pa : SrcPath) (alg : Tm Γ E (LF∙ (Kone ⊕f G) A) A) (nA : NotFn A)
              (fG : Flat G) (kids : (1 <ᵇ length (kidsOf G 0)) ≡ true) {z c : SV}
              (nilS : normal ds alg (envOf E) (sv-inl sv-unit) ≡ just z)
              (nodeT : normal ds alg (envOf E) (sv-inr (proj₁ (layIn G 0))) ≡ just c) (e : MV E) where

  module I = InductionA ds pa alg fG kids nilS (proj₁ (layIn G 0)) (λ y → σT (layInT fG 0 y)) (λ y → noT (layInT fG 0 y))
                        (λ y → mt-layInT nA fG 0 y (layInT fG 0 y) (λ m → m)) nodeT e

  map-run : ∀ v n → RecOutW ds pa owns alg e v n
  map-run = I.fold

  -- ★ a node's normal form stands for the run's value at it, at the layer of its children's answers
  map-node-mt : ∀ (i : Id) p n → Mt (σT (layInT fG 0 (I.MapOut.y (I.mapL fG p n)))) c A (RecOutW.w (map-run (mmu i (minr p)) n))
  map-node-mt i p n =
    let mo = I.mapL fG p n
        ts = layInT fG 0 (I.MapOut.y mo)
    in Out.mt (normal-sound {σT ts} (noT ts) alg (I.MapOut.n′ mo) nodeT (env-mt e) (m-inr (mt-layInT nA fG 0 (I.MapOut.y mo) ts (λ m → m))))
