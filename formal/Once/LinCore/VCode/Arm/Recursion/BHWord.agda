-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Recursion.BHWord — plan 0.159 arm 2 B (R4c): ★ A WORD'S ENTRY IS ITS WORD. A value whose entry
-- is `(b , h)` (`Cut.toBH`) has `wordOf h` as its one word (`vw-bh`). The inversion splits the value's type; it is
-- alone here, so its cost is paid once (D873).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ)
open import Data.List.Base using (List; []; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _,_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Data.List.Membership.Propositional using (_∈_)

module Once.LinCore.VCode.Arm.Recursion.BHWord (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (LTy; Bt)
open import Once.LinCore.Core.Values fmt bw using (MV; mbase)
open import Once.LinCore.Image.Universe fmt bw using (Univ)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Arm.Recursion.Cut fmt ans bw using (toBH)

module BW {FS : FrameSemantics} (U : Univ) (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) where
  open Rel {FS} U wordOf using (W; VW; vbase)

  vw-bh : ∀ {A} {v : MV A} {w b} {h : ⟦ b ⟧b} → toBH A v ≡ just (b , h) → (∀ {rd} → VW rd v (w ∷ [])) → w ≡ wordOf h
  vw-bh {Bt b} {mbase h} {w} refl vw = by (vw {λ _ → nothing})
    where
      by : VW (λ _ → nothing) (mbase h) (w ∷ []) → w ≡ wordOf h
      by vbase = refl
