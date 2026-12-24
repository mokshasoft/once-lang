-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.Relab — plan 0.159, the other tree walks, map B13: ★ A TREE'S ANSWER AT THE
-- WALKED TREE'S NAMES. The core fixes a written node's children only up to their names (`Mt`'s `m-var` at an erased
-- assignment), so the owned map's answer at a subtree is read from its erased value: `relab v d` is `d`'s shape and
-- words at `v`'s names (each node `v`'s node there, each nil `v`'s nil). Its names are `v`'s (`cs-relab`,
-- `cnt-relab`), whatever `d` is.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_)
open import Data.List using (List; []; _∷_; _++_)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Maybe.Base using (just)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; cong₂)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b)

module Once.LinCore.VCode.Arm.TreeWrite.Relab (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (LF; LF∙; LTy; μt; Kone; _⊕f_; Mu; inμ; FS; coh)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mmu; minl; minr; mpair; mbase; mone)
open import Once.LinCore.Events.Semantics fmt ans bw using (cnt; δ; er)
open import Once.LinCore.VCode.Arm.Recursion.Slots fmt ans bw using (nth; module SlotsOf)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat; f-id; f-one; f-b; f-pair)
open import Once.LinCore.VCode.Arm.TreeWalk.Visited fmt ans bw using (module TCs)

module RL {G : LF} (fG : Flat G) where
  T : LTy
  T = μt (Kone ⊕f G)

  -- ★ `d` at `v`'s names: a node `v`'s node, its words `d`'s, its children `d`'s at `v`'s children
  relab  : MV T → Mu (Kone ⊕f G) → MV T
  relabL : ∀ {H} → Flat H → MV (LF∙ H T) → FS H (Mu (Kone ⊕f G)) → MV (LF∙ H T)
  relab (mmu i (minl a)) d                = mmu i (minl a)
  relab (mmu i (minr p)) (inμ (inj₁ _))   = mmu i (minr p)
  relab (mmu i (minr p)) (inμ (inj₂ d))   = mmu i (minr (relabL fG p d))
  relabL f-id v d                         = relab v d
  relabL f-one v d                        = v
  relabL f-b (mbase h) d                  = mbase d
  relabL (f-pair fa fb) (mpair x y) (a , b) = mpair (relabL fa x a) (relabL fb y b)

  -- ★ its cells are the walked tree's
  cs-relab  : ∀ v d → TCs.cs fG (relab v d) ≡ TCs.cs fG v
  csL-relab : ∀ {H} (fH : Flat H) v d → TCs.csL fG fH (relabL fH v d) ≡ TCs.csL fG fH v
  cs-relab (mmu i (minl a)) d              = refl
  cs-relab (mmu i (minr p)) (inμ (inj₁ _)) = refl
  cs-relab (mmu i (minr p)) (inμ (inj₂ d)) = cong (i ∷_) (csL-relab fG p d)
  csL-relab f-id v d                       = cs-relab v d
  csL-relab f-one v d                      = refl
  csL-relab f-b (mbase h) d                = refl
  csL-relab (f-pair fa fb) (mpair x y) (a , b) = cong₂ _++_ (csL-relab fa x a) (csL-relab fb y b)

  -- ★ and so are its names, each as often
  cnt-relab  : ∀ v d j → cnt (relab v d) j ≡ cnt v j
  cntL-relab : ∀ {H} (fH : Flat H) v d j → cnt (relabL fH v d) j ≡ cnt v j
  cnt-relab (mmu i (minl a)) d j              = refl
  cnt-relab (mmu i (minr p)) (inμ (inj₁ _)) j = refl
  cnt-relab (mmu i (minr p)) (inμ (inj₂ d)) j = cong (δ i j +_) (cntL-relab fG p d j)
  cntL-relab f-id v d j                       = cnt-relab v d j
  cntL-relab f-one v d j                      = refl
  cntL-relab f-b (mbase h) d j                = refl
  cntL-relab (f-pair fa fb) (mpair x y) (a , b) j = cong₂ _+_ (cntL-relab fa x a j) (cntL-relab fb y b j)

  open SlotsOf {G} using (Slot; sb; sk; slots)

  -- ★ the slots of a layer at the walked layer's names: each child the child's answer at its names, each word the answer's
  data RS : List Slot → List Slot → List Slot → Set where
    []  : RS [] [] []
    kid : ∀ {a b c v q} → RS a b c → RS (sk v ∷ a) (sk q ∷ b) (sk (relab v (er q)) ∷ c)
    wrd : ∀ {a b c bs} {h d : ⟦ bs ⟧b} → RS a b c → RS (sb {bs} h ∷ a) (sb {bs} d ∷ b) (sb {bs} d ∷ c)

  rs-++ : ∀ {a b c a′ b′ c′} → RS a b c → RS a′ b′ c′ → RS (a ++ a′) (b ++ b′) (c ++ c′)
  rs-++ []      q = q
  rs-++ (kid p) q = kid (rs-++ p q)
  rs-++ (wrd p) q = wrd (rs-++ p q)

  -- ★ a layer at the walked layer's names: its slots so
  relab-slots : ∀ {H} (fH : Flat H) (x p : MV (LF∙ H T)) → RS (slots fH x) (slots fH p) (slots fH (relabL fH x (coh H T (er p))))
  relab-slots f-id x p = kid []
  relab-slots f-one x p = []
  relab-slots f-b (mbase h) (mbase d) = wrd []
  relab-slots (f-pair fa fb) (mpair x y) (mpair p q) = rs-++ (relab-slots fa x p) (relab-slots fb y q)

  -- field `j` of the answer at the names: a child's or a word's
  rs-kid : ∀ {a b c j r} → RS a b c → nth c j ≡ just (sk r)
         → Σ (MV T) λ v → Σ (MV T) λ q → (nth a j ≡ just (sk v)) × (nth b j ≡ just (sk q)) × (r ≡ relab v (er q))
  rs-kid {j = zero}  (kid p) refl = _ , _ , refl , refl , refl
  rs-kid {j = zero}  (wrd p) ()
  rs-kid {j = suc j} (kid p) e    = rs-kid p e
  rs-kid {j = suc j} (wrd p) e    = rs-kid p e

  rs-wrd : ∀ {a b c j bs} {d : ⟦ bs ⟧b} → RS a b c → nth c j ≡ just (sb {bs} d)
         → Σ ⟦ bs ⟧b λ h → (nth a j ≡ just (sb {bs} h)) × (nth b j ≡ just (sb {bs} d))
  rs-wrd {j = zero}  (wrd p) refl = _ , refl , refl
  rs-wrd {j = zero}  (kid p) ()
  rs-wrd {j = suc j} (kid p) e    = rs-wrd p e
  rs-wrd {j = suc j} (wrd p) e    = rs-wrd p e
