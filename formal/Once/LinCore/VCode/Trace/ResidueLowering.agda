-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Trace.ResidueLowering (was `VResL`, T4b) — plan 0.159 R4 (D744): `VCode.Trace.Residue`'s straight stretches
-- over the lowering's own sequencing (`VCode.Compile.Lower.Lowering.seqI`): `seqI is K`
-- is `VCode.Trace.Residue.VR.pre is K`, so a landing whose code is `seqI is K` (its
-- `Next.at`) takes `tr-straight` through `tr-seq`.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _+_)
import Data.Nat
open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; trans; cong)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (AbstractInstr)
open import Once.LinCore.Core.FlatTypes using (Base; Lit)

module Once.LinCore.VCode.Trace.ResidueLowering (fmt : TargetNum) (bw : Base → ℕ) where

open import Once.LinCore.VCode.Syntax fmt using (VFun; _⨾_; module Machine)
open import Once.LinCore.Image.Universe fmt bw using (Univ; module Univ; cty)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
import Once.LinCore.VCode.Trace.Residue

module SL {FS : FrameSemantics} (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (P : List (VFun ℕ))
          (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) where
  open Lowering U ncty using (seqI)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (pre; Str; Tr; VResR; tr-straight; tr-straight′)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; module VState; stepsS)

  seqI-pre : ∀ is K → seqI is K ≡ pre is K
  seqI-pre []       K = refl
  seqI-pre (i ∷ is) K = cong (i ⨾_) (seqI-pre is K)

  -- ★ a straight stretch in the lowering's sequencing
  tr-seq : ∀ is K σ → VState.code σ ≡ seqI is K → Str is K → Tr (length is) σ
  tr-seq is K σ e str = tr-straight is K σ (trans e (seqI-pre is K)) str

  tr-seq′ : ∀ is i K σ → VState.code σ ≡ seqI is (i ⨾ K) → Str is (i ⨾ K)
          → VResR (stepsS P (length is) σ) → Tr (length is + 1) σ
  tr-seq′ is i K σ e str r = tr-straight′ is i K σ (trans e (seqI-pre is (i ⨾ K))) str r
