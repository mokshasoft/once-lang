-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.WordsExt — plan 0.159, the other tree walks, lent prune L6: ★ A VALUE'S WORDS READ ONLY AT
-- ITS IDS. `VV (θ , hp , al) x ws` reads the placement `θ` at the ids `x` counts (each μ node's, each closure's, each
-- ana cell's), so two placements agreeing there relate `x` to the same words (`vv-ext`). The lent prune's end places
-- the copies at the answer's ids only (`CopyListEnd`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; suc; _+_; _≤_; z≤n; s≤s)
import Data.Nat.Properties
open import Data.List.Base using (List; []; _∷_)
open import Data.Maybe.Base using (Maybe)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.Memory.HeapAddress using (HeapLocation)
open import Once.CCC.Machine.SMCore using (StoredValue; AllocState)

module Once.LinCore.VCode.Sim.WordsExt (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Values fmt bw using (Id; MV; mmu; mfn; mnu)
open import Once.LinCore.Image.Universe fmt bw using (Univ)
open import Once.LinCore.Events.Semantics fmt ans bw using (cnt; δ; δ-same)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW)

private
  up-l : ∀ {a} b → 1 ≤ a → 1 ≤ a + b
  up-l {a} b o = Data.Nat.Properties.≤-trans o (Data.Nat.Properties.m≤m+n a b)

  up-r : ∀ a {b} → 1 ≤ b → 1 ≤ a + b
  up-r a {b} o = Data.Nat.Properties.≤-trans o (Data.Nat.Properties.m≤n+m b a)

  self : ∀ j n → 1 ≤ δ j j + n
  self j n = subst (λ z → 1 ≤ z + n) (sym (δ-same j)) (s≤s z≤n)

module VE {FS : FrameSemantics} (U : Univ) (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) where
  open Rel {FS} U wordOf using (W; At; cellPtr)
  open VRelW {FS} U wordOf using (VV; LiveB; vone; vpair; vinl; vinr; vbase; vmuC; vnil; vcons; vct; vfn; vnu)

  -- ★ two placements agreeing at a value's ids: the same words
  vv-ext : ∀ {θ₁ θ₂ : Id → ℕ} {hp : HeapLocation → Maybe W} {al : AllocState {FS}} {A} {x : MV A} {ws}
         → (∀ i → 1 ≤ cnt x i → θ₁ i ≡ θ₂ i) → VV (θ₁ , hp , al) x ws → VV (θ₂ , hp , al) x ws
  vv-ext h vone = vone
  vv-ext h (vpair {a = a} {b} va vb) = vpair (vv-ext (λ i o → h i (up-l (cnt b i) o)) va) (vv-ext (λ i o → h i (up-r (cnt a i) o)) vb)
  vv-ext h (vinl va l) = vinl (vv-ext h va) l
  vv-ext h (vinr vb l) = vinr (vv-ext h vb) l
  vv-ext h vbase = vbase
  vv-ext {θ₂ = θ₂} {hp} {al} h (vmuC {i = i} {v} {wv} m vv at lb) =
    subst (λ y → VV (θ₂ , hp , al) (mmu i v) (cellPtr (0 , y) ∷ [])) (sym e)
      (vmuC m (vv-ext (λ j o → h j (up-r (δ i j) o)) vv) (subst (λ y → At hp (0 , y) 0 wv) e at) (subst (λ y → LiveB al y _) e lb))
    where
      e = h i (self i (cnt v i))
  vv-ext h (vnil {i = i} z) = vnil (trans (sym (h i (self i 0))) z)
  vv-ext {θ₂ = θ₂} {hp} {al} h (vcons {i = i} {p} {wp} vp at lb) =
    subst (λ y → VV (θ₂ , hp , al) (mmu i _) (cellPtr (0 , y) ∷ [])) (sym e)
      (vcons (vv-ext (λ j o → h j (up-r (δ i j) o)) vp) (subst (λ y → At hp (0 , y) 0 _) e at) (subst (λ y → LiveB al y _) e lb))
    where
      e = h i (self i (cnt p i))
  vv-ext h (vct vx) = vct (vv-ext h vx)
  vv-ext {θ₂ = θ₂} {hp} {al} h (vfn {i = i} {lam = lam} {x} {wx} {wb} {wc} {wf} {wo} w1 cc cf co vx at lb) =
    subst (λ y → VV (θ₂ , hp , al) (mfn i lam x) (cellPtr (0 , y) ∷ [])) (sym e)
      (vfn w1 cc cf co (vv-ext (λ j o → h j (up-r (δ i j) o)) vx)
           (subst (λ y → At hp (0 , y) 0 (cellPtr (0 , y) ∷ wb ∷ wc ∷ wf ∷ wo ∷ wx)) e at) (subst (λ y → LiveB al y _) e lb))
    where
      e = h i (self i (cnt x i))
  vv-ext {θ₂ = θ₂} {hp} {al} h (vnu {i = i} {p} {wp} {wo} {wc} {wf} {wo′} c1 c2 c3 c4 vp at lb) =
    subst (λ y → VV (θ₂ , hp , al) (mnu i p) (cellPtr (0 , y) ∷ [])) (sym e)
      (vnu c1 c2 c3 c4 (vv-ext (λ j o → h j (up-r (δ i j) o)) vp)
           (subst (λ y → At hp (0 , y) 0 (cellPtr (0 , y) ∷ wo ∷ wc ∷ wf ∷ wo′ ∷ wp)) e at) (subst (λ y → LiveB al y _) e lb))
    where
      e = h i (self i (cnt p i))
