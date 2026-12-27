-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWalk.SumSem — plan 0.159, the other tree walks W6: ★ WHAT THE TREE SUM'S LOOP READS OF A
-- WALK'S MEANING. The owned walk (`CoreRun.walk-run`) and the lent one (`walk-runB`) run one code (`Lowering.
-- TreeSumCode`, owned or lent); the loop's proof reads of their meaning only this: a tree's answer's word (`ansW`), a
-- node's children with their counters (`kidsN`) and its layer's symbols (`syms`); a node's answer the sum of its terms
-- (at those symbols) and its children's (`node-sum`), nil's 0 (`nil-zero`), every answer a word in range
-- (`ans-normed`); a symbol not a child's a word field's value (`sym-field`), the `c`th child field the `c`th child
-- (`kid-slot`, `kids-len`), a node's nodes below its children's (`sz-kids`). Each walk gives one (`SumOwned`, `SumLent`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_)
open import Data.List using (List; []; _∷_; length; map; foldr)
open import Data.Maybe.Base using (just)
import Data.Bool.Base
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_)
import Data.List.Relation.Binary.Permutation.Propositional
import Data.Nat.Properties
open import Once.Spec.Numerics using (TargetNum; module TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; int)

module Once.LinCore.VCode.Arm.TreeWalk.SumSem (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Data.List.Membership.Propositional using (_∈_)
open import Once.LinCore.Core.Syntax fmt using (LF; LF∙; μt; Kone; _⊕f_)
open import Once.LinCore.Core.Values fmt bw using (MV; mmu; minl; minr; mone; mpair)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (kidsOf; has)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat; f-id; f-one; f-b; f-pair; σS; Syms)
open import Once.LinCore.VCode.Arm.Recursion.Slots fmt ans bw using (nth; module SlotsOf)
open import Once.LinCore.VCode.Arm.TreeWalk.Value fmt ans bw using (sumW; Vals)
open import Once.Spec.Word using (module Width)
open import Once.LinCore.VCode.Arm.TreeWrite.Walked using (PW; pw[]; pw∷)
open Width (TargetNum.int-bits fmt) using (Word; _⊕_; norm)

module SM {G : LF} (fG : Flat G) where
  open SlotsOf {G} using (T; Slot; sb; sk; slots)

  -- a tree's nodes
  sz : MV T → ℕ
  szL : ∀ {H} → Flat H → MV (LF∙ H T) → ℕ
  sz (mmu i (minl _)) = 0
  sz (mmu i (minr pv)) = suc (szL fG pv)
  szL f-id v = sz v
  szL f-one _ = 0
  szL f-b _ = 0
  szL (f-pair fa fb) (mpair u w) = szL fa u + szL fb w

  szs : List (MV T × ℕ) → ℕ
  szs = foldr (λ vn k → sz (proj₁ vn) + k) 0

  -- (the children permuted: their nodes as many)
  szs-↭ : ∀ {as bs} → as ↭ bs → szs as ≡ szs bs
  szs-↭ Data.List.Relation.Binary.Permutation.Propositional.refl = refl
  szs-↭ (Data.List.Relation.Binary.Permutation.Propositional.prep a p) = cong (sz (proj₁ a) +_) (szs-↭ p)
  szs-↭ (Data.List.Relation.Binary.Permutation.Propositional.swap {as} {bs} a b p) =
    trans (cong (λ z → sz (proj₁ a) + (sz (proj₁ b) + z)) (szs-↭ p))
          (trans (sym (Data.Nat.Properties.+-assoc (sz (proj₁ a)) (sz (proj₁ b)) (szs bs)))
                 (trans (cong (_+ szs bs) (Data.Nat.Properties.+-comm (sz (proj₁ a)) (sz (proj₁ b)))) (Data.Nat.Properties.+-assoc (sz (proj₁ b)) (sz (proj₁ a)) (szs bs))))
  szs-↭ (Data.List.Relation.Binary.Permutation.Propositional.trans p q) = trans (szs-↭ p) (szs-↭ q)

  -- ★ a walk's meaning, as the tree sum's loop reads it (the sum's terms `es`)
  record SumSem (es : List SV) : Set where
    field
      ansW       : MV T × ℕ → Word
      kidsN      : MV (LF∙ G T) → ℕ → List (MV T × ℕ)
      syms       : MV (LF∙ G T) → ℕ → Syms
      node-sum   : ∀ i pv nv → Σ (List Word) λ ws → Vals (σS (syms pv nv)) es ws
                   × norm (ansW (mmu i (minr pv) , nv)) ≡ norm (sumW ws ⊕ sumW (map ansW (kidsN pv nv)))
      nil-zero   : ∀ j nv → ansW (mmu j (minl mone) , nv) ≡ norm 0
      ans-normed : ∀ vn → norm (ansW vn) ≡ ansW vn
      sym-field  : ∀ pv nv {k b h} → (k , (b , h)) ∈ syms pv nv → has (kidsOf G 0) k ≡ Data.Bool.Base.false
                   → Σ ℕ λ j → (k ≡ 0 + j) × (nth (slots fG pv) j ≡ just (sb {b} h))
      kid-slot   : ∀ pv nv {c q v nc} → nth (kidsOf G 0) c ≡ just q → nth (kidsN pv nv) c ≡ just (v , nc)
                   → Σ ℕ λ j → (q ≡ 0 + j) × (nth (slots fG pv) j ≡ just (sk v))
      kids-len   : ∀ pv nv → length (kidsOf G 0) ≡ length (kidsN pv nv)
      sz-kids    : ∀ pv nv → szL fG pv ≡ szs (kidsN pv nv)

  -- ★ (the other tree walks, map B) what a node's block reads of any walk's meaning, the sum's or a written tree's
  -- (`NodeFacts`): the children with their counters, the layer's symbols, the fields they name
  record LayerSem : Set where
    field
      kidsN      : MV (LF∙ G T) → ℕ → List (MV T × ℕ)
      syms       : MV (LF∙ G T) → ℕ → Syms
      sym-field  : ∀ pv nv {k b h} → (k , (b , h)) ∈ syms pv nv → has (kidsOf G 0) k ≡ Data.Bool.Base.false
                   → Σ ℕ λ j → (k ≡ 0 + j) × (nth (slots fG pv) j ≡ just (sb {b} h))
      kid-slot   : ∀ pv nv {c q v nc} → nth (kidsOf G 0) c ≡ just q → nth (kidsN pv nv) c ≡ just (v , nc)
                   → Σ ℕ λ j → (q ≡ 0 + j) × (nth (slots fG pv) j ≡ just (sk v))
      kids-len   : ∀ pv nv → length (kidsOf G 0) ≡ length (kidsN pv nv)
      sz-kids    : ∀ pv nv → szL fG pv ≡ szs (kidsN pv nv)

  layerOf : ∀ {es} → SumSem es → LayerSem
  layerOf SS = record { kidsN = SumSem.kidsN SS ; syms = SumSem.syms SS ; sym-field = SumSem.sym-field SS
                      ; kid-slot = SumSem.kid-slot SS ; kids-len = SumSem.kids-len SS ; sz-kids = SumSem.sz-kids SS }

  -- (a fact at each position of two lists of one length: pointwise)
  pw-nth : ∀ {Y : Set} {P : ℕ → Y → Set} (js : List ℕ) (ks : List Y) → length js ≡ length ks
         → (∀ c {j k} → nth js c ≡ just j → nth ks c ≡ just k → P j k) → PW P js ks
  pw-nth []       []       _ _ = pw[]
  pw-nth (j ∷ js) (k ∷ ks) l f = pw∷ (f 0 refl refl) (pw-nth js ks (Data.Nat.Properties.suc-injective l) (λ c → f (suc c)))

  -- ★ a layer's children: each at its child field
  kids-pw : ∀ (LS : LayerSem) pv nv → PW (λ q kv → nth (slots fG pv) q ≡ just (sk (proj₁ kv))) (kidsOf G 0) (LayerSem.kidsN LS pv nv)
  kids-pw LS pv nv = pw-nth (kidsOf G 0) (LayerSem.kidsN LS pv nv) (LayerSem.kids-len LS pv nv)
    (λ c {j} {k} e e′ → let (j₁ , jq , ns) = LayerSem.kid-slot LS pv nv e e′ in subst (λ z → nth (slots fG pv) z ≡ just (sk (proj₁ k))) (sym jq) ns)
