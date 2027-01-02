-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Recursion.Body2Val — plan 0.159 arm 2 B (R4c, assembly A2): ★ THE TWO-CHILD BODY'S VALUES at
-- one node. The node's normal form at the layer's symbols (`NodeVal.node-mt`) is split into the answer's expressions
-- over the held symbols and the held words (`Cut.SP.split-mt`: `H`); the held words are cut at child 0's join
-- (`J₀`: `Cut.CK.cutsK-mt` over the node's symbols from `b₀`), the answer's expressions at child 1's (`J₁`: over the
-- node's symbols with the held ones, from `b₀ + |H|`). Pure: no machine. Every run's `Mts` and the cuts' values
-- (`AVs`, `Body2.held-word`) come from here.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; _+_)
open import Data.Bool.Base using (Bool; true; false)
open import Data.List.Base using (List; []; _∷_; _++_; length; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; int)
open import Once.Spec.Name using (CanonicalName)
open import Data.Nat.Base using (_<ᵇ_)

module Once.LinCore.VCode.Arm.Recursion.Body2Val (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF; LTy; LF∙; μt; Bt; Kone; _⊕f_)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; sv-inl; sv-inr; sv-unit; envOf; normal)
open import Once.LinCore.Core.Values fmt bw using (MV; Id; mmu; minr)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (kidsOf)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.VCode.Arm.Recursion.Step fmt ans bw using (RecOut; module RecOut)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat; Syms; σS; w-bt; nodeIn; module Induction)
open import Once.LinCore.CoreOpt.NormaliseSound fmt ans bw using (Mt)
open import Once.LinCore.VCode.Arm.Recursion.Cut fmt ans bw using (BH; Mts; CV; cv[]; cv∷; toBH; rngL; splitOK; Keyed; module XS; module CK; module SP)
import Once.LinCore.VCode.Arm.Recursion.NodeVal
open import Once.LinCore.VCode.Arm.Recursion.NodeVal fmt ans bw using (FoldI; module FoldI)

-- ★ the cuts' values, each a word's entry (`toBH`)
data AVs : List (Σ LTy MV) → List BH → Set where
  []  : AVs [] []
  _∷_ : ∀ {A} {v : MV A} {bh avs us} → toBH A v ≡ just bh → AVs avs us → AVs ((A , v) ∷ avs) (bh ∷ us)

cv-mts : ∀ {ss cs us} → CV ss cs us → Σ (List (Σ LTy MV)) λ avs → Mts ss cs avs × AVs avs us
cv-mts cv[]          = [] , Mts.[] , []
cv-mts (cv∷ d q cv)  = let (avs , ds , as) = cv-mts cv in _ , d Mts.∷ ds , q ∷ as

-- an expression map keeping each value, over a list
mts-map : ∀ {ss : Syms} (f : SV → SV) → (∀ {e A v} → Mt (σS ss) e A v → Mt (σS ss) (f e) A v)
        → ∀ {cs avs} → Mts ss cs avs → Mts ss (map f cs) avs
mts-map f k Mts.[]       = Mts.[]
mts-map f k (d Mts.∷ ds) = k d Mts.∷ mts-map f k ds

module B2V (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
           {E G} (fG : Flat G) (FI : FoldI fG E) (eE : MV E) (own : Bool)
           (x wC : ℕ) (i l : ℕ) (g : CanonicalName) (nils nodes : List SV) where
  open Lowering U ncty using (module TreeRecCode)
  module TR = TreeRecCode own x wC 1 (i ∷ l ∷ []) g nils nodes
  open FoldI FI using (ansF; cntF; c; node-mtI)
  module NVm = Once.LinCore.VCode.Arm.Recursion.NodeVal.NVG fmt ans bw fG ansF cntF eE

  -- (`rets`: the node's one expression, the answer, at its value)
  avR : Id → MV (LF∙ G (μt (Kone ⊕f G))) → ℕ → List (Σ LTy MV)
  avR i₀ p n = (Bt int , ansF eE (mmu i₀ (minr p)) n) ∷ []

  mtsR : ∀ i₀ p n → nodes ≡ c ∷ [] → Mts (NVm.nodeSyms p n) nodes (avR i₀ p n)
  mtsR i₀ p n eN = subst (λ ns → Mts (NVm.nodeSyms p n) ns (avR i₀ p n)) (sym eN) (node-mtI eE i₀ p n Mts.∷ Mts.[])

  -- ★ the node's values, at one node `(i₀ , p)` with R3's counter `n`, its expressions' values `avN` (`rets`: `mtsR`;
  -- a pick: a, b and c's)
  module At (i₀ : Id) (p : MV (LF∙ G (μt (Kone ⊕f G)))) (n : ℕ)
            {avN : List (Σ LTy MV)} (eN : Mts (NVm.nodeSyms p n) nodes avN) (ky : Keyed (NVm.nodeSyms p n)) (rN : splitOK TR.const TR.early nodes ≡ true)
            (nR : ℕ) (r0 : rngL (proj₂ TR.split) ≡ true) (r1 : rngL (proj₁ TR.split) ≡ true) where
    ss : Syms
    ss = NVm.nodeSyms p n

    mtsN : Mts ss nodes avN
    mtsN = eN

    module SPm = SP U ncty own x wC 1 (i ∷ l ∷ []) g nils nodes ss ky using (split-mt)
    module XH = XS ss TR.b₀

    -- ★ the split: the held words `H`, the answer's expressions over them
    SR : XH.CutsR [] [] TR.split avN
    SR = SPm.split-mt mtsN rN

    H : List BH
    H = XH.CutsR.vs SR

    VH : Σ (List (Σ LTy MV)) λ avs → Mts ss (proj₂ TR.split) avs × AVs avs H
    VH = cv-mts (XH.CutsR.cv SR)

    -- the held words' values
    avsH : List (Σ LTy MV)
    avsH = proj₁ VH

    ------------------------------------------------------------------
    -- ★ J₀: the held words cut at child 0 (over the node's symbols, the cuts from `b₀`)
    ------------------------------------------------------------------
    module CK0 = CK U ncty own x wC 1 (i ∷ l ∷ []) g nils nodes ss false 0 (TR.b₀ + 0) using (cutsK-mt)
    module X0 = XS ss (TR.b₀ + 0) using (CutsR; Ext; module CutsR)

    cut0 : List SV × List SV
    cut0 = TR.cutsK false 0 (TR.b₀ + 0) (proj₂ TR.split) []

    R0 : X0.CutsR [] [] cut0 avsH
    R0 = CK0.cutsK-mt (proj₁ (proj₂ VH)) r0 [] [] cv[]

    -- child 0's cuts' values, and their expressions'
    V0 : List BH
    V0 = X0.CutsR.vs R0

    VC0 : Σ (List (Σ LTy MV)) λ avs → Mts ss (proj₂ cut0) avs × AVs avs V0
    VC0 = cv-mts (X0.CutsR.cv R0)

    avs₀ : List (Σ LTy MV)
    avs₀ = proj₁ VC0

    -- the rest's (into the held names), over the node's symbols and child 0's cuts'
    mts0 : Mts (X0.Ext V0) (proj₁ cut0) avsH
    mts0 = X0.CutsR.mts R0

    ------------------------------------------------------------------
    -- ★ J₁: the answer's expressions cut at child 1 (over the node's symbols with the held ones, the cuts from
    -- `b₀ + nR`, `nR` the held names')
    ------------------------------------------------------------------
    module CK1 = CK U ncty own x wC 1 (i ∷ l ∷ []) g nils nodes (XH.Ext H) true 1 (TR.b₀ + nR) using (cutsK-mt)
    module X1 = XS (XH.Ext H) (TR.b₀ + nR)

    -- (`rets`: the answer's expressions cut, `TreeRecCode.cutsK`)
    cutR1 : List SV × List SV
    cutR1 = TR.cutsK true 1 (TR.b₀ + nR) (proj₁ TR.split) []

    R1r : X1.CutsR [] [] cutR1 avN
    R1r = CK1.cutsK-mt (XH.CutsR.mts SR) r1 [] [] cv[]

    -- ★ the last cuts `cut1`, the rest's values `avL` (`rets`: R1r; a pick: its test's cuts)
    module L1 (cut1 : List SV × List SV) {avL : List (Σ LTy MV)} (R1 : X1.CutsR [] [] cut1 avL) where
      V1 : List BH
      V1 = X1.CutsR.vs R1

      VC1 : Σ (List (Σ LTy MV)) λ avs → Mts (XH.Ext H) (proj₂ cut1) avs × AVs avs V1
      VC1 = cv-mts (X1.CutsR.cv R1)

      avs₁ : List (Σ LTy MV)
      avs₁ = proj₁ VC1

      -- the rest's, over the held symbols and child 1's cuts'
      mts1 : Mts (X1.Ext V1) (proj₁ cut1) avL
      mts1 = X1.CutsR.mts R1

  -- ★ the last cuts' values at every node: what a node function's stages are given (`rets`: R1r)
  R1F : List SV × List SV → ℕ → Set
  R1F cut1 nR = ∀ (i₀ : Id) (p : MV (LF∙ G (μt (Kone ⊕f G)))) (n : ℕ) {avN : List (Σ LTy MV)} (eN : Mts (NVm.nodeSyms p n) nodes avN) (ky : Keyed (NVm.nodeSyms p n))
                  (rN : splitOK TR.const TR.early nodes ≡ true) (r0 : rngL (proj₂ TR.split) ≡ true) (r1 : rngL (proj₁ TR.split) ≡ true)
              → Σ (List (Σ LTy MV)) λ avL → At.X1.CutsR i₀ p n eN ky rN nR r0 r1 [] [] cut1 avL

  R1r : ∀ nR → R1F (TR.cutsK true 1 (TR.b₀ + nR) (proj₁ TR.split) []) nR
  R1r nR i₀ p n {avN} eN ky rN r0 r1 = avN , At.R1r i₀ p n eN ky rN nR r0 r1
