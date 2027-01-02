-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.PruneAgreeB — plan 0.159, the other tree walks, lent prune L6: ★ THE LENT PRUNE'S
-- ANSWER HAS THE WALKED TREE'S SHAPE, ITS CHILDREN MOVED, ITS CUT NODES NILS (`run-agP`: `AgreeCore.AGC.Cut.run-agC`
-- at the lent run, `MapRunFactsB.MRFB.core`, the cut `PruneNil.NL.cutP`): a node kept is of the node form
-- (`PruneCore.PCR.SPL`'s kept side), a node cut the core's nil (its other side); a nil's answer a nil
-- (`MapRunFactsB.MRFB.run-nil`). As `MapAgreeB.MAB` for the lent map, every node kept.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ)
open import Data.List using (List)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base)
open import Data.List.Membership.Propositional using (_∈_)
import Data.Bool.Base

module Once.LinCore.VCode.Arm.TreeWrite.PruneAgreeB (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF∙; μt; Kone; _⊕f_; _⊗t_; shapeF; lentOn)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mmu; minl; minr; mone)
open import Once.LinCore.Events.Semantics fmt ans bw using (er)
open import Once.LinCore.VCode.Arm.Walk.CoreRun fmt ans bw using (NotFn)
open import Once.LinCore.VCode.Arm.TreeWrite.MapRunFactsB fmt ans bw using (module MRFB)
open import Once.LinCore.VCode.Arm.TreeWrite.PruneSplit fmt ans bw using (Kept; Cut)
import Once.LinCore.VCode.Arm.TreeWrite.CoverPrune
import Once.LinCore.VCode.Arm.TreeWrite.PruneCore
import Once.LinCore.VCode.Arm.TreeWrite.PruneNil
import Once.LinCore.VCode.Arm.TreeWrite.AgreeCore
import Once.LinCore.VCode.Arm.TreeWrite.RelabP
import Once.LinCore.VCode.Arm.TreeWrite.CopyCore
import Once.LinCore.VCode.Arm.TreeWrite.CoverRead

module PAB (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
           {Γ′} {ds′ : Defs Γ′} {E G} {pa : SrcPath} {p : lentOn ≡ Data.Bool.Base.true}
           {alg : Tm Γ′ (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E) (LF∙ (shapeF (Kone ⊕f G)) (μt (Kone ⊕f G))) (μt (Kone ⊕f G))} {x : ℕ}
           (CP : Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.CP.CovP fmt ans bw U ncty ds′ G alg x Data.Bool.Base.false)
           (nA : NotFn (μt (Kone ⊕f G))) (e : MV E) (ρ : Id → Id) where
  open Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.CP.CovP CP using (fG; nilS; nodeT; nz)
  open Once.LinCore.VCode.Arm.TreeWrite.PruneNil.NL fmt ans bw fG using (cutP)

  -- ★ the lent run at the view's subtrees (at the kept form), the prune at it
  module RB = MRFB ds′ pa {p} alg nA fG nilS nodeT e ρ
  Mk = RB.coreAt (Once.LinCore.VCode.Arm.TreeWrite.CoverRead.CR.CovR.c (Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.CP.ofP fmt ans bw U ncty CP))
  module PCm = Once.LinCore.VCode.Arm.TreeWrite.PruneCore.PCR fmt ans bw U ncty CP Mk nA RB.node-mt using (SPL)
  module AG = Once.LinCore.VCode.Arm.TreeWrite.AgreeCore.AGC fmt ans bw U ncty (Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.CP.ofP fmt ans bw U ncty CP)
                {e = e} Mk nA RB.yOf RB.nOf (λ pv n → refl) (λ z n → refl) (λ {b} h n → h , refl) (λ fa fb a b n → refl)
  open Once.LinCore.VCode.Arm.TreeWrite.RelabP.RP fmt ans bw fG AG.src cutP using (T; AgP; agp-nil)

  -- a nil's answer: a nil
  nil-ag : ∀ i n → AgP (mmu i (minl mone)) (er (RB.run (mmu i (minl mone)) n))
  nil-ag i n = let (i′ , a , q) = RB.run-nil nz i n in subst (λ w → AgP (mmu i (minl mone)) (er w)) (sym q) agp-nil

  -- a node: kept, of the node form; cut, the core's nil, the cut's
  side : ∀ i pv n → Once.LinCore.VCode.Arm.TreeWrite.CopyCore.NodeMt fmt ans bw Mk i pv n ⊎ AG.Cut.ARc.CutF cutP i pv n
  side i pv n = by (PCm.SPL i pv n)
    where
      by : _ → Once.LinCore.VCode.Arm.TreeWrite.CopyCore.NodeMt fmt ans bw Mk i pv n ⊎ AG.Cut.ARc.CutF cutP i pv n
      by (Kept _ m) = inj₁ m
      by (Cut _ q)  = inj₂ (_ , cong er q , refl)

  -- ★★ the lent prune's answer: of the walked tree's shape, its children moved, its cut nodes nils
  run-agP : ∀ (v : MV T) n → AgP v (er (RB.run v n))
  run-agP = AG.Cut.run-agC cutP nil-ag side
