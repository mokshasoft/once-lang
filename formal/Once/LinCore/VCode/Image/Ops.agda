-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Image.Ops — plan 0.159 P1: ★ WHOSE OPS A PROGRAM'S ARE (`OpsIn`). The one fact of it the emission's
-- users read that is not decided (an op holds its functions); the passes add none (`VCode.Passes.Owed.ops-kept`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.LinCore.Core.FlatTypes using (Base)
open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.VCode.Image.Ops (fmt : TargetNum) (bw : Base → ℕ) {FS : FrameSemantics} where

open import Data.List.Base using (List)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All)
open import Data.Product.Base using (Σ; _×_)
open import Data.Unit.Base using (⊤)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
open import Once.LinCore.Core.Syntax fmt using (Sig)
open import Once.LinCore.Image.Universe fmt bw using (Univ; module Univ)
open import Once.LinCore.Lower fmt bw using (cmpOf; opSig)
open import Once.LinCore.VCode.Syntax fmt
open import Once.LinCore.VCode.Image.EveryInstruction fmt {FS} using (AllF)

-- ★ every op one of `U`'s, as the lowering writes it (a comparison as its block)
OpIn : Univ → VIns ℕ → Set
OpIn U (vop s as rs) = Σ Sig λ s′ → s′ ∈ Univ.ops U × s ≡ opSig s′ (cmpOf s′)
{-# CATCHALL #-}
OpIn U _             = ⊤

OpsIn : Univ → VFun ℕ → List (VFun ℕ) → Set
OpsIn U mainF VP = AllF (OpIn U) mainF × All (AllF (OpIn U)) VP
