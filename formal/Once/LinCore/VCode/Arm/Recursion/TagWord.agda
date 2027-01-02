-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Recursion.TagWord — plan 0.159: ★ A TEST'S WORD IS ITS TAG (`inl` 0, `inr` 1), read from the
-- name the test's code leaves it in. Height's pick (`Body2Pick`) and the prune's test (`TreeWrite.PruneTest`) branch on it.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ)
import Data.Nat
open import Data.List using (List; []; _∷_)
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; sym; trans; cong)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; SV-Tag)
open import Data.List.Membership.Propositional using (_∈_)

module Once.LinCore.VCode.Arm.Recursion.TagWord (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Values fmt bw using (MV; minl; minr)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module Step)
open import Once.LinCore.VCode.Arm.Recursion.Expr fmt ans bw using (module EX)

module TG {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (Pv : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; VW; vinl; vinr)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; gets)
  open EX {FS} U ncty wordOf ldConst fr Pv using (gets-inv)

  hd : List W → W → W
  hd []      d = d
  hd (w ∷ _) d = w

  hd-l : ∀ {rd A B} {a : MV A} {ws w} → VW rd (minl {B = B} a) ws → ws ≡ w ∷ [] → w ≡ SV-Tag 0
  hd-l (vinl p e) q = cong (λ ws → hd ws (SV-Tag 0)) (sym q)

  hd-r : ∀ {rd A B} {b : MV B} {ws w} → VW rd (minr {A = A} b) ws → ws ≡ w ∷ [] → w ≡ SV-Tag 1
  hd-r (vinr p e) q = cong (λ ws → hd ws (SV-Tag 1)) (sym q)

  get-hd : ∀ (e : Env) r rs {w} → gets e (r ∷ rs) ≡ just (w ∷ []) → e r ≡ just w
  get-hd e r rs {w} q =
    let (w′ , ws′ , er , _ , eq) = gets-inv e r rs q in
    trans er (cong just (sym (cong (λ l → hd l w′) eq)))
