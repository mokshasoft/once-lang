-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VGrow — plan 0.159 R2b (D730): ★ AN ALLOCATION KEEPS EVERY
-- VALUE'S WORDS. An allocating step grows the allocator (the counter only
-- up, every block below the old counter as it was) and extends the
-- placement at a fresh id. A value whose ids the new placement puts where
-- the old one did keeps its words relation: its cells are the same blocks,
-- still live (the heap is untouched by the allocation itself).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _≤_; _<_)
open import Data.Product using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)
open import Data.Nat.Properties using (≤-trans; ≤-reflexive; m≤m+n; m≤n+m; <-≤-trans)
open import Data.Maybe using (Maybe)
import Data.List
import Data.Nat
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Flat using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AllocState; module AllocState)
open import Once.Memory.HeapAddress using (HeapLocation)

module Once.LinCore.VGrow
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Values fmt bw
open import Once.LinCore.Keys fmt bw using (Univ)
open import Once.LinCore.Events fmt ans bw using (cnt; δ; δ-same)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VWords fmt ans bw using (module VRelW)

module F {FS : FrameSemantics} (U : Univ) (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) where
  open Rel {FS} U wordOf using (W; At; cellPtr)
  open VRelW {FS} U wordOf

  -- the allocator grown: the counter up, every block below the old counter as it was
  record Grow (al al′ : AllocState {FS}) : Set where
    field
      g-next : AllocState.next-heap-ref al ≤ AllocState.next-heap-ref al′
      g-size : ∀ x → x < AllocState.next-heap-ref al → AllocState.block-size al′ x ≡ AllocState.block-size al x
      g-free : ∀ x → x < AllocState.next-heap-ref al → AllocState.freed al′ x ≡ AllocState.freed al x

  -- the new placement puts the value's ids where the old one did
  Agree : (Id → ℕ) → (Id → ℕ) → ∀ {A} → MV A → Set
  Agree θ θ′ v = ∀ i → 1 ≤ cnt v i → θ′ i ≡ θ i

  private
    self : ∀ i x → 1 ≤ δ i i Data.Nat.+ x
    self i x = ≤-trans (≤-reflexive (sym (δ-same i))) (m≤m+n (δ i i) x)

    under : ∀ i j x → 1 ≤ x → 1 ≤ δ i j Data.Nat.+ x
    under i j x h = ≤-trans h (m≤n+m x (δ i j))

  module _ {θ θ′ : Id → ℕ} {H : HeapLocation → Maybe W} {al al′ : AllocState {FS}} (gr : Grow al al′) where
    open Grow gr

    live-grow : ∀ x w → LiveB al x w → LiveB al′ x w
    live-grow x w (f , s , b , o) = trans (g-free x b) f , trans (g-size x b) s , <-≤-trans b g-next , o

    -- a node's cell at its new place: the same block
    live-at : ∀ i w → θ′ i ≡ θ i → LiveB al (θ i) w → LiveB al′ (θ′ i) w
    live-at i w e lb = subst (λ x → LiveB al′ x w) (sym e) (live-grow (θ i) w lb)

    at-at : ∀ i o ws → θ′ i ≡ θ i → At H (place θ i) o ws → At H (place θ′ i) o ws
    at-at i o ws e at = subst (λ x → At H (0 , x) o ws) (sym e) at

    -- ★★ a value whose ids keep their places keeps its words
    vv-grow : ∀ {A} {v : MV A} {ws} → Agree θ θ′ v → VV (θ , H , al) v ws → VV (θ′ , H , al′) v ws
    vv-grow ag vone = vone
    vv-grow {v = mpair a b} ag (vpair p q) =
      vpair (vv-grow (λ i h → ag i (≤-trans h (m≤m+n (cnt a i) (cnt b i)))) p)
            (vv-grow (λ i h → ag i (≤-trans h (m≤n+m (cnt b i) (cnt a i)))) q)
    vv-grow ag (vinl p e) = vinl (vv-grow ag p) e
    vv-grow ag (vinr p e) = vinr (vv-grow ag p) e
    vv-grow ag vbase = vbase
    vv-grow {v = mmu i v} ag (vmuC lc p at lb) =
      subst (λ x → VV (θ′ , H , al′) (mmu i v) (cellPtr (0 , x) Data.List.∷ Data.List.[])) e
        (vmuC lc (vv-grow (λ j h → ag j (under i j (cnt v j) h)) p) (at-at i 0 _ e at) (live-at i _ e lb))
      where e = ag i (self i (cnt v i))
    vv-grow {v = mmu i _} ag (vnil z) = vnil (trans (ag i (self i 0)) z)
    vv-grow {v = mmu i (minr p)} ag (vcons q at lb) =
      subst (λ x → VV (θ′ , H , al′) (mmu i (minr p)) (cellPtr (0 , x) Data.List.∷ Data.List.[])) e
        (vcons (vv-grow (λ j h → ag j (under i j (cnt p j) h)) q) (at-at i 0 _ e at) (live-at i _ e lb))
      where e = ag i (self i (cnt p i))
    vv-grow ag (vct p) = vct (vv-grow ag p)
    vv-grow {v = mfn i lam x} ag (vfn {wx = wx} {wb} {wc} {wf} {wo} w1 cc cf co p at lb) =
      subst (λ y → VV (θ′ , H , al′) (mfn i lam x) (cellPtr (0 , y) Data.List.∷ Data.List.[])) e
        (vfn w1 cc cf co (vv-grow (λ j h → ag j (under i j (cnt x j) h)) p)
             (subst (λ y → At H (0 , y) 0 (cellPtr (0 , y) Data.List.∷ wb Data.List.∷ wc Data.List.∷ wf Data.List.∷ wo Data.List.∷ wx)) (sym e) at)
             (live-at i _ e lb))
      where e = ag i (self i (cnt x i))
    vv-grow {v = mnu i p} ag (vnu {wp = wp} {wo} {wc} {wf} {wo′} k₁ k₂ k₃ k₄ q at lb) =
      subst (λ y → VV (θ′ , H , al′) (mnu i p) (cellPtr (0 , y) Data.List.∷ Data.List.[])) e
        (vnu k₁ k₂ k₃ k₄ (vv-grow (λ j h → ag j (under i j (cnt p j) h)) q)
             (subst (λ y → At H (0 , y) 0 (cellPtr (0 , y) Data.List.∷ wo Data.List.∷ wc Data.List.∷ wf Data.List.∷ wo′ Data.List.∷ wp)) (sym e) at)
             (live-at i _ e lb))
      where e = ag i (self i (cnt p i))
