-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.Moved — plan 0.159, the other tree walks, mirror M6: ★ A COVER'S MOVES. Child
-- slot `q` of a node's answer is the walked child at field `src q` (`Lowering.TreeWrite.src`); the cover's children
-- permute so (the cover's `isP`, `Walked.isPerm-sound`; `permK`): each `src q` a child (`srcIn`), every layer's child moved onto a child (`mvs`). For the owned
-- map's proofs (`MapMeaning`, `MapNode`) and the lent copy's (`CopyCore`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _≡ᵇ_)
open import Data.List using (List; []; _∷_; map)
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (_,_)
open import Data.List.Membership.Propositional using (_∈_)
import Data.List.Membership.Propositional.Properties
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; ↭-reflexive)
import Data.List.Relation.Binary.Permutation.Propositional.Properties
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.VCode.Arm.TreeWrite.Moved (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF; μt; Kone; _⊕f_)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (kidsOf)
open import Once.LinCore.Image.Universe fmt bw using (Univ; module Univ; cty)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.VCode.Arm.Recursion.Slots fmt ans bw using (nth; module SlotsOf)
open import Once.LinCore.VCode.Arm.TreeWalk.CoverSum fmt ans bw using (wCT)
open import Once.LinCore.VCode.Arm.TreeWalk.Own fmt ans bw using (has-∈)
open import Once.LinCore.VCode.Arm.TreeWrite.CoverRead fmt ans bw using (module CR)
open import Once.LinCore.VCode.Arm.TreeWrite.MapFields fmt ans bw using (module MF)
import Once.LinCore.VCode.Arm.TreeWrite.ChildK
import Once.LinCore.VCode.Arm.TreeWrite.Walked
import Once.LinCore.VCode.Arm.TreeWrite.RelabP

module MD (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          {Γ′} {ds′ : Defs Γ′} {E X G} {alg : Tm Γ′ E X (μt (Kone ⊕f G))} {x : ℕ} (C : CR.CovR U ncty ds′ G alg x) where
  open CR.CovR C using (fG; fs; p; qs; kE; isP)
  open SlotsOf {G} using (sk; slots)

  -- the walked child each child slot reads
  src : ℕ → ℕ
  src = Lowering.TreeWrite.src U ncty x (wCT G) p qs fs

  module CKm = Once.LinCore.VCode.Arm.TreeWrite.ChildK.CK fmt bw U ncty x (wCT G) p qs fs
  module RPm = Once.LinCore.VCode.Arm.TreeWrite.RelabP.RP fmt ans bw fG src

  -- ★ the children permute (a map's: each its own)
  perm : map src (p ∷ qs) ↭ p ∷ qs
  perm = Once.LinCore.VCode.Arm.TreeWrite.Walked.isPerm-sound (map src (p ∷ qs)) (p ∷ qs) isP

  permK : map src (kidsOf G 0) ↭ kidsOf G 0
  permK = subst (λ ks → map src ks ↭ ks) kE perm

  srcIn : ∀ {k} → k ∈ p ∷ qs → src k ∈ p ∷ qs
  srcIn m = Data.List.Relation.Binary.Permutation.Propositional.Properties.∈-resp-↭ perm (Data.List.Membership.Propositional.Properties.∈-map⁺ src m)

  -- ★ a layer's child slot: a child field; moved onto a child
  kin : ∀ p′ {n w} → nth (slots fG p′) n ≡ just (sk w) → n ∈ kidsOf G 0
  kin p′ {n} e = has-∈ (kidsOf G 0) n (MF.sk-kid {G} fG 0 p′ e)

  mvs : ∀ p′ → RPm.Moves (slots fG p′)
  mvs = RPm.moves-of (λ m → Data.List.Relation.Binary.Permutation.Propositional.Properties.∈-resp-↭ permK
                              (Data.List.Membership.Propositional.Properties.∈-map⁺ src m)) kin
