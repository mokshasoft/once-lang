-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.FreeKeepsWords (was `VFrame`, T4b) — plan 0.159 R2b (D692, O4): ★ WHAT A FREE LEAVES.
-- A value none of whose cells is among the freed blocks `L` keeps its words
-- relation (`VCode.Sim.Words.VV`, D690) when the heap changes only at `L`'s blocks
-- and the allocator only marks them: its words are read where nothing
-- changed, its blocks keep their marks, sizes and the counter.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _≤_; _<_)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Maybe.Base using (Maybe)
open import Data.Unit.Base using (⊤; tt)
open import Data.Product.Base using (_×_; _,_; proj₂)
open import Relation.Nullary.Negation.Core using (¬_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; sym; trans; subst)
open import Data.Nat.Properties using (≤-trans; ≤-reflexive; m≤m+n; m≤n+m)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AllocState; module AllocState; AbstractInstr)
open import Once.Memory.HeapAddress using (HeapLocation)
open import Once.CCC.Codegen.AllocExpandRen using (ref-of)

module Once.LinCore.VCode.Sim.FreeKeepsWords
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.Core.Values fmt bw
open import Once.LinCore.Image.Universe fmt bw using (Univ)
open import Once.LinCore.Events.Semantics fmt ans bw using (cnt; δ; δ-same)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW)
import Once.LinCore.VCode.Sim.Names
open import Once.LinCore.Image.Configurations fmt bw using (Stk; []ˢ; _∷ˢ_; Slots; []ᵉ; vw; ln; Cfg; module Cfg; _∥_)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (Nm; Nms; _∥ₙ_)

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

  -- a value's cells are off `L` (D727: its ids placed off 0, the cells; a node at 0 has none)
  Off : (Id → ℕ) → ∀ {A} → MV A → List ℕ → Set
  Off θ v L = ∀ i → 1 ≤ cnt v i → 1 ≤ θ i → All (λ b → ¬ θ i ≡ b) L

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
    live-frame i w nl (f , s , b , o) = trans (a-free (θ i) nl) f , trans (a-size (θ i)) s , subst (θ i <_) (sym a-next) b , o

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
      vmuC lc (vv-frame (λ j h → of j (under i j (cnt v j) h)) p) (at-frame i 0 _ (of i (self i (cnt v i)) (proj₂ (proj₂ (proj₂ lb)))) at)
           (live-frame i _ (of i (self i (cnt v i)) (proj₂ (proj₂ (proj₂ lb)))) lb)
    vv-frame of (vnil z) = vnil z
    vv-frame {v = mmu i (minr p)} of (vcons q at lb) =
      vcons (vv-frame (λ j h → of j (under i j (cnt p j) h)) q) (at-frame i 0 _ (of i (self i (cnt p i)) (proj₂ (proj₂ (proj₂ lb)))) at)
            (live-frame i _ (of i (self i (cnt p i)) (proj₂ (proj₂ (proj₂ lb)))) lb)
    vv-frame of (vct p) = vct (vv-frame of p)
    vv-frame {v = mfn i lam x} of (vfn w1 cc cf co p at lb) =
      vfn w1 cc cf co (vv-frame (λ j h → of j (under i j (cnt x j) h)) p) (at-frame i 0 _ (of i (self i (cnt x i)) (proj₂ (proj₂ (proj₂ lb)))) at)
          (live-frame i _ (of i (self i (cnt x i)) (proj₂ (proj₂ (proj₂ lb)))) lb)
    vv-frame {v = mnu i p} of (vnu k₁ k₂ k₃ k₄ q at lb) =
      vnu k₁ k₂ k₃ k₄ (vv-frame (λ j h → of j (under i j (cnt p j) h)) q) (at-frame i 0 _ (of i (self i (cnt p i)) (proj₂ (proj₂ (proj₂ lb)))) at)
          (live-frame i _ (of i (self i (cnt p i)) (proj₂ (proj₂ (proj₂ lb)))) lb)

------------------------------------------------------------------------
-- ★ the frame over names: an environment's, a stack's, a configuration's
-- values, each off the freed blocks, keep their names' words
------------------------------------------------------------------------

module N {FS : FrameSemantics} (U : Univ) (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
         (ldConst : ∀ {b} → Lit b → AbstractInstr) where
  open F {FS} U wordOf
  open Rel {FS} U wordOf using (W)
  open Once.LinCore.VCode.Sim.Names.V fmt ans bw {FS} U wordOf ldConst using (ValN; EnvN; StkN; CfgN)

  -- (D730) every value of the slots, of the stack, satisfies `Q` (a lent slot: its pair)
  AllE : (∀ {A} → MV A → Set) → ∀ {Es} → Slots Es → Set
  AllE Q []ᵉ          = ⊤
  AllE Q (vw v es)    = Q v × AllE Q es
  AllE Q (ln v x es)  = Q (mpair v x) × AllE Q es

  AllS : (∀ {A} → MV A → Set) → ∀ {S} → Stk S → Set
  AllS Q []ˢ        = ⊤
  AllS Q (v ∷ˢ os)  = Q v × AllS Q os

  allE-map : ∀ {P Q : ∀ {A} → MV A → Set} → (∀ {A} (w : MV A) → P w → Q w) → ∀ {Es} (es : Slots Es) → AllE P es → AllE Q es
  allE-map f []ᵉ          _       = tt
  allE-map f (vw v es)    (p , q) = f v p , allE-map f es q
  allE-map f (ln v x es)  (p , q) = f (mpair v x) p , allE-map f es q

  allS-map : ∀ {P Q : ∀ {A} → MV A → Set} → (∀ {A} (w : MV A) → P w → Q w) → ∀ {S} (os : Stk S) → AllS P os → AllS Q os
  allS-map f []ˢ        _       = tt
  allS-map f (v ∷ˢ os)  (p , q) = f v p , allS-map f os q

  -- every value of the slots, of the stack, off `L`
  OffE : (Id → ℕ) → List ℕ → ∀ {Es} → Slots Es → Set
  OffE θ L = AllE (λ w → Off θ w L)

  OffS : (Id → ℕ) → List ℕ → ∀ {S} → Stk S → Set
  OffS θ L = AllS (λ w → Off θ w L)

  module _ {θ : Id → ℕ} {H H′ : HeapLocation → Maybe W} {al al′ : AllocState {FS}} {L : List ℕ} (fm : Frm H H′ al al′ L) where
    valN-frame : ∀ {e A} {v : MV A} ns → Off θ v L → ValN (θ , H , al) e ns v → ValN (θ , H′ , al′) e ns v
    valN-frame ns of (ws , g , p) = ws , g , vv-frame fm of p

    envN-frame : ∀ {e Es} (ns : All (λ _ → Nm) Es) (es : Slots Es) → OffE θ L es → EnvN (θ , H , al) e ns es → EnvN (θ , H′ , al′) e ns es
    envN-frame []       []ᵉ          _        _       = tt
    envN-frame (n ∷ ns) (vw v es)    (o , os) (p , q) = valN-frame n o p , envN-frame ns es os q
    envN-frame (n ∷ ns) (ln v x es)  (o , os) (p , q) = valN-frame n o p , envN-frame ns es os q

    stkN-frame : ∀ {e S} (ns : All (λ _ → Nm) S) (os : Stk S) → OffS θ L os → StkN (θ , H , al) e ns os → StkN (θ , H′ , al′) e ns os
    stkN-frame []       []ˢ        _        _       = tt
    stkN-frame (n ∷ ns) (v ∷ˢ os)  (o , ob) (p , q) = valN-frame n o p , stkN-frame ns os ob q

    cfgN-frame : ∀ {e sh} (nm : Nms sh) (m : Cfg sh) → OffE θ L (Cfg.envs m) × OffS θ L (Cfg.opds m)
               → CfgN (θ , H , al) e nm m → CfgN (θ , H′ , al′) e nm m
    cfgN-frame (en ∥ₙ on) (es ∥ os) (oe , os′) (p , q) = envN-frame en es oe p , stkN-frame on os os′ q
