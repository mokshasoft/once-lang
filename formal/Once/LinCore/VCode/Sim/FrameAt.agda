-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.FrameAt — plan 0.159, the other tree walks, prune B: ★ A VALUE'S WORDS READ AT ITS OWN
-- BLOCKS. The words relation (`VCode.Sim.Words.VV`) of a value reads the heap and the allocator at the blocks of its
-- cells alone: where, at each such block, the heap reads the same and the allocator keeps its mark and size and still
-- counts it, the value keeps its words (`vv-at`). A free's frame (`FreeKeepsWords.F.vv-frame`) is its instance: the
-- freed blocks a list off the value's.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _≤_; _<_)
open import Data.List.Base using (List; []; _∷_)
open import Data.Maybe.Base using (Maybe)
open import Data.Unit.Base using (⊤; tt)
open import Data.Product.Base using (_×_; _,_; proj₂)
open import Data.Bool.Base using (false)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; subst)
open import Data.Nat.Properties using (≤-trans; ≤-reflexive; m≤m+n; m≤n+m)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AllocState; module AllocState)
open import Once.Memory.HeapAddress using (HeapLocation)
open import Once.CCC.Codegen.AllocExpandRen using (ref-of)

module Once.LinCore.VCode.Sim.FrameAt
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.Core.Values fmt bw
open import Once.LinCore.Image.Universe fmt bw using (Univ)
open import Once.LinCore.Events.Semantics fmt ans bw using (cnt; δ; δ-same)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW)

module FA {FS : FrameSemantics} (U : Univ) (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) where
  open Rel {FS} U wordOf using (W; At)
  open VRelW {FS} U wordOf

  -- ★ block `b` as it was: its words, its size, still live if it was, and still counted
  record FrmAt (H H′ : HeapLocation → Maybe W) (al al′ : AllocState {FS}) (b : ℕ) : Set where
    field
      h-at : ∀ hl → ref-of {FS} hl ≡ b → H′ hl ≡ H hl
      s-at : AllocState.block-size al′ b ≡ AllocState.block-size al b
      f-at : AllocState.freed al b ≡ false → AllocState.freed al′ b ≡ false
      n-at : b < AllocState.next-heap-ref al → b < AllocState.next-heap-ref al′

  private
    self : ∀ i x → 1 ≤ δ i i Data.Nat.+ x
    self i x = ≤-trans (≤-reflexive (sym (δ-same i))) (m≤m+n (δ i i) x)

    under : ∀ i j x → 1 ≤ x → 1 ≤ δ i j Data.Nat.+ x
    under i j x h = ≤-trans h (m≤n+m x (δ i j))

  module _ {θ : Id → ℕ} {H H′ : HeapLocation → Maybe W} {al al′ : AllocState {FS}} where
    at-at : ∀ i o ws → FrmAt H H′ al al′ (θ i) → At H (place θ i) o ws → At H′ (place θ i) o ws
    at-at i o []       fa tt        = tt
    at-at i o (w ∷ ws) fa (hw , at) = trans (FrmAt.h-at fa _ refl) hw , at-at i (Data.Nat.suc o) ws fa at

    live-at : ∀ i w → FrmAt H H′ al al′ (θ i) → LiveB al (θ i) w → LiveB al′ (θ i) w
    live-at i w fa (f , s , b , o) = FrmAt.f-at fa f , trans (FrmAt.s-at fa) s , FrmAt.n-at fa b , o

    -- ★★ a value keeps its words where its blocks are as they were
    vv-at : ∀ {A} {v : MV A} {ws} → (∀ i → 1 ≤ cnt v i → 1 ≤ θ i → FrmAt H H′ al al′ (θ i))
          → VV (θ , H , al) v ws → VV (θ , H′ , al′) v ws
    vv-at fa vone = vone
    vv-at {v = mpair a b} fa (vpair p q) =
      vpair (vv-at (λ i h → fa i (≤-trans h (m≤m+n (cnt a i) (cnt b i)))) p)
            (vv-at (λ i h → fa i (≤-trans h (m≤n+m (cnt b i) (cnt a i)))) q)
    vv-at fa (vinl p e) = vinl (vv-at fa p) e
    vv-at fa (vinr p e) = vinr (vv-at fa p) e
    vv-at fa vbase = vbase
    vv-at {v = mmu i v} fa (vmuC lc p at lb) =
      vmuC lc (vv-at (λ j h → fa j (under i j (cnt v j) h)) p) (at-at i 0 _ (fa i (self i (cnt v i)) (proj₂ (proj₂ (proj₂ lb)))) at)
           (live-at i _ (fa i (self i (cnt v i)) (proj₂ (proj₂ (proj₂ lb)))) lb)
    vv-at fa (vnil z) = vnil z
    vv-at {v = mmu i (minr p)} fa (vcons q at lb) =
      vcons (vv-at (λ j h → fa j (under i j (cnt p j) h)) q) (at-at i 0 _ (fa i (self i (cnt p i)) (proj₂ (proj₂ (proj₂ lb)))) at)
            (live-at i _ (fa i (self i (cnt p i)) (proj₂ (proj₂ (proj₂ lb)))) lb)
    vv-at fa (vct p) = vct (vv-at fa p)
    vv-at {v = mfn i lam x} fa (vfn w1 cc cf co p at lb) =
      vfn w1 cc cf co (vv-at (λ j h → fa j (under i j (cnt x j) h)) p) (at-at i 0 _ (fa i (self i (cnt x i)) (proj₂ (proj₂ (proj₂ lb)))) at)
          (live-at i _ (fa i (self i (cnt x i)) (proj₂ (proj₂ (proj₂ lb)))) lb)
    vv-at {v = mnu i p} fa (vnu k₁ k₂ k₃ k₄ q at lb) =
      vnu k₁ k₂ k₃ k₄ (vv-at (λ j h → fa j (under i j (cnt p j) h)) q) (at-at i 0 _ (fa i (self i (cnt p i)) (proj₂ (proj₂ (proj₂ lb)))) at)
          (live-at i _ (fa i (self i (cnt p i)) (proj₂ (proj₂ (proj₂ lb)))) lb)
