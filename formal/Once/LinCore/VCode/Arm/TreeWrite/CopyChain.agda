-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.CopyChain — plan 0.159, the other tree walks, map B36a: a copy's node run as three
-- runs one after the other, over any heaps: its block (writes the copy's cell, block `N`), its first child's run (its
-- hole `Lp` in the cell, fresh blocks `R1`), the pushed children's (their holes `Hs` in the cell, fresh blocks `R2`).
-- What the three keep: every block but the run's (`off-all`), the cell's words but the holes (`keep-cell`), the first
-- hole after the first child's run (`keep-p`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ)
open import Data.List using (List; []; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe.Base using (Maybe)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue)
open import Once.CCC.Codegen.AllocExpandRen using (ref-of)
open import Once.Memory.HeapAddress using (HeapLocation)
open import Data.List.Membership.Propositional using (_∈_)

module Once.LinCore.VCode.Arm.TreeWrite.CopyChain {FS : FrameSemantics} {W : Set} where

Heap : Set
Heap = HeapLocation → Maybe W

module Chain {h₀ h₁ h₂ h₃ : Heap} (N : ℕ) (Lp : HeapLocation) (Hs : List HeapLocation) (R1 R2 : List ℕ)
             (F1 : ∀ hl → ¬ ref-of {FS} hl ≡ N → h₁ hl ≡ h₀ hl)
             (F2 : ∀ hl → ¬ hl ∈ (Lp ∷ []) → ¬ ref-of {FS} hl ∈ R1 → h₂ hl ≡ h₁ hl)
             (F3 : ∀ hl → ¬ hl ∈ Hs → ¬ ref-of {FS} hl ∈ R2 → h₃ hl ≡ h₂ hl)
             (pN : ref-of {FS} Lp ≡ N) (HsN : ∀ {l} → l ∈ Hs → ref-of {FS} l ≡ N)
             (N∉1 : ¬ N ∈ R1) (N∉2 : ¬ N ∈ R2) where

  -- ★ every block but the run's kept
  off-all : (R : List ℕ) → N ∈ R → (∀ {b} → b ∈ R1 → b ∈ R) → (∀ {b} → b ∈ R2 → b ∈ R) → ∀ hl → ¬ ref-of {FS} hl ∈ R → h₃ hl ≡ h₀ hl
  off-all R Nin s1 s2 hl nr =
    trans (F3 hl (λ lm → nr (subst (_∈ R) (sym (HsN lm)) Nin)) (λ rm → nr (s2 rm)))
      (trans (F2 hl (λ { (here e) → nr (subst (_∈ R) (sym (trans (cong (ref-of {FS}) e) pN)) Nin) }) (λ rm → nr (s1 rm)))
             (F1 hl (λ e → nr (subst (_∈ R) (sym e) Nin))))

  -- ★ the cell's words, but the holes, as the block left them
  keep-cell : ∀ l → ref-of {FS} l ≡ N → ¬ l ≡ Lp → ¬ l ∈ Hs → h₃ l ≡ h₁ l
  keep-cell l lN np nh =
    trans (F3 l nh (λ rm → N∉2 (subst (_∈ R2) lN rm))) (F2 l (λ { (here e) → np e }) (λ rm → N∉1 (subst (_∈ R1) lN rm)))

  -- ★ the first hole as the first child's run left it
  keep-p : ¬ Lp ∈ Hs → h₃ Lp ≡ h₂ Lp
  keep-p nh = F3 Lp nh (λ rm → N∉2 (subst (_∈ R2) pN rm))
