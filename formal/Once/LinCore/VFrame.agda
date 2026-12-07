-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VFrame — plan 0.159 R2b (D692, O4): ★ WHAT A FREE LEAVES.
-- A value none of whose cells is among the freed blocks `L` keeps its words
-- relation (`VWords.VV`, D690) when the heap changes only at `L`'s blocks
-- and the allocator only marks them: its words are read where nothing
-- changed, its blocks keep their marks, sizes and the counter.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _≤_; _<_)
open import Data.List using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Maybe using (Maybe)
open import Data.Unit using (tt)
open import Data.Product using (_×_; _,_)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)
open import Data.Nat.Properties using (≤-trans; ≤-reflexive; m≤m+n; m≤n+m)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Flat using (Base; ⟦_⟧b)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AllocState; module AllocState)
open import Once.Memory.HeapAddress using (HeapLocation)
open import Once.CCC.Codegen.AllocExpandRen using (ref-of)

module Once.LinCore.VFrame
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core fmt
open import Once.LinCore.Values fmt bw
open import Once.LinCore.Keys fmt bw using (Univ)
open import Once.LinCore.Events fmt ans bw using (cnt; δ; δ-same)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VWords fmt ans bw using (module VRelW)

module F {FS : FrameSemantics} (U : Univ) (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) where
  open Rel {FS} U wordOf using (W; At)
  open VRelW {FS} U wordOf

  -- the heap and the allocator after `L`'s blocks are freed: the rest as it was
  record Frm (H H′ : HeapLocation → Maybe W) (al al′ : AllocState {FS}) (L : List ℕ) : Set where
    field
      h-miss : ∀ hl → All (λ b → ¬ ref-of {FS} hl ≡ b) L → H′ hl ≡ H hl
      a-size : ∀ x → AllocState.block-size al′ x ≡ AllocState.block-size al x
      a-next : AllocState.next-heap-ref al′ ≡ AllocState.next-heap-ref al
      a-free : ∀ x → All (λ b → ¬ x ≡ b) L → AllocState.freed al′ x ≡ AllocState.freed al x

  -- a value's cells are off `L`
  Off : (Id → ℕ) → ∀ {A} → MV A → List ℕ → Set
  Off θ v L = ∀ i → 1 ≤ cnt v i → All (λ b → ¬ θ i ≡ b) L

  private
    self : ∀ i x → 1 ≤ δ i i Data.Nat.+ x
    self i x = ≤-trans (≤-reflexive (sym (δ-same i))) (m≤m+n (δ i i) x)

    under : ∀ i j x → 1 ≤ x → 1 ≤ δ i j Data.Nat.+ x
    under i j x h = ≤-trans h (m≤n+m x (δ i j))

  module _ {θ : Id → ℕ} {H H′ : HeapLocation → Maybe W} {al al′ : AllocState {FS}} {L : List ℕ} (fm : Frm H H′ al al′ L) where
    open Frm fm

    at-frame : ∀ i o ws → All (λ b → ¬ θ i ≡ b) L → At H (place θ i) o ws → At H′ (place θ i) o ws
    at-frame i o []       nl tt         = tt
    at-frame i o (w ∷ ws) nl (hw , at) = trans (h-miss _ nl) hw , at-frame i (Data.Nat.suc o) ws nl at

    live-frame : ∀ i w → All (λ b → ¬ θ i ≡ b) L → LiveB al (θ i) w → LiveB al′ (θ i) w
    live-frame i w nl (f , s , b) = trans (a-free (θ i) nl) f , trans (a-size (θ i)) s , subst (θ i <_) (sym a-next) b

    -- ★★ a value off the freed blocks keeps its words
    vv-frame : ∀ {A} {v : MV A} {ws} → Off θ v L → VV (θ , H , al) v ws → VV (θ , H′ , al′) v ws
    vv-frame of vone = vone
    vv-frame {v = mpair a b} of (vpair p q) =
      vpair (vv-frame (λ i h → of i (≤-trans h (m≤m+n (cnt a i) (cnt b i)))) p)
            (vv-frame (λ i h → of i (≤-trans h (m≤n+m (cnt b i) (cnt a i)))) q)
    vv-frame of (vinl p e) = vinl (vv-frame of p) e
    vv-frame of (vinr p e) = vinr (vv-frame of p) e
    vv-frame of vbase = vbase
    vv-frame {v = mmu i v} of (vmuC lc p at lb) =
      vmuC lc (vv-frame (λ j h → of j (under i j (cnt v j) h)) p) (at-frame i 0 _ (of i (self i (cnt v i))) at)
           (live-frame i _ (of i (self i (cnt v i))) lb)
    vv-frame of vnil = vnil
    vv-frame {v = mmu i (minr p)} of (vcons q at lb) =
      vcons (vv-frame (λ j h → of j (under i j (cnt p j) h)) q) (at-frame i 0 _ (of i (self i (cnt p i))) at)
            (live-frame i _ (of i (self i (cnt p i))) lb)
    vv-frame of (vct p) = vct (vv-frame of p)
    vv-frame {v = mfn i lam x} of (vfn w1 cc cf co p at lb) =
      vfn w1 cc cf co (vv-frame (λ j h → of j (under i j (cnt x j) h)) p) (at-frame i 0 _ (of i (self i (cnt x i))) at)
          (live-frame i _ (of i (self i (cnt x i))) lb)
    vv-frame {v = mnu i p} of (vnu k₁ k₂ k₃ k₄ q at lb) =
      vnu k₁ k₂ k₃ k₄ (vv-frame (λ j h → of j (under i j (cnt p j) h)) q) (at-frame i 0 _ (of i (self i (cnt p i))) at)
          (live-frame i _ (of i (self i (cnt p i))) lb)
