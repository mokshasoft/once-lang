-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWalk.SumOwned — plan 0.159, the other tree walks W6: any fold's meaning as the tree sum's
-- loop reads it, where its normal forms stand for its answers (`SG.sumG`); the owned walk's (`SO.sumO`) (`SumSem.SM.SumSem`): its answers `CoreRun.walk-run`'s, a node's sum `NodeSum.WS.node-sum`, nil's
-- `nil-zero`, every answer in range `ans-normed`, the fields `Fields.FL.sym-own`, `FK.kid-slot`, `FK.kids-len`, the
-- nodes `LoopSum.KS.szL-kids`.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _<ᵇ_)
open import Data.List using (List; []; length)
open import Data.Maybe.Base using (just)
import Data.Bool.Base
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; int)

module Once.LinCore.VCode.Arm.TreeWalk.SumOwned (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF; LTy; LF∙; Bt; Kone; _⊕f_; Sig; μt)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Core.Values fmt bw using (MV; mmu; minl; minr; mone)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; normal; envOf; sv-inl; sv-inr; sv-unit)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (layIn; kidsOf)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat; σS)
open import Once.LinCore.VCode.Arm.TreeWalk.CoreRun fmt ans bw using (layInSyms)
open import Once.LinCore.VCode.Arm.TreeWalk.CoverSum fmt ans bw using (kidIdx; kidAdds)
open import Once.LinCore.VCode.Arm.TreeWalk.NodeSum fmt ans bw using (SumInv; module SumInv; module WS; module WG)
open import Once.LinCore.VCode.Arm.TreeWalk.Fields fmt ans bw using (module FL; module FK)
open import Once.LinCore.VCode.Arm.TreeWalk.SumSem fmt ans bw using (module SM)
open import Once.LinCore.VCode.Arm.TreeWalk.LoopSum fmt ans bw using (module KS)
open import Once.LinCore.VCode.Arm.Recursion.NodeVal fmt ans bw using (module NVG)
open import Once.LinCore.CoreOpt.NormaliseSound fmt ans bw using (Mt)

-- ★ any fold's meaning, where its nil's and nodes' normal forms stand for its answers (`NodeSum.WG`) and they sum
module SG {E : LTy} {G : LF} (fG : Flat G) (ansF : MV E → MV (μt (Kone ⊕f G)) → ℕ → MV (Bt int))
          (cntF : MV E → MV (μt (Kone ⊕f G)) → ℕ → ℕ) (e : MV E) {z c : SV}
          (nil-mtG : ∀ j n → Mt (σS []) z (Bt int) (ansF e (mmu j (minl mone)) n))
          (node-mtG : ∀ i p n → Mt (σS (layInSyms fG 0 (NVG.mapY fG ansF cntF e fG p n))) c (Bt int) (ansF e (mmu i (minr p)) n))
          {s : Sig} {es : List SV} (SI : SumInv (kidsOf G 0) (proj₂ (layIn G 0)) z c s es)
          (kidV : kidIdx (kidAdds (kidsOf G 0) c) ≡ just (kidsOf G 0)) where
  open WG fG ansF cntF e nil-mtG node-mtG using (ansW; node-sum; nil-zero; ans-normed)
  open NVG fG ansF cntF e using (mapY; kidsN)

  sumG : SM.SumSem fG es
  sumG = record
    { ansW       = ansW
    ; kidsN      = kidsN fG
    ; syms       = λ pv nv → layInSyms fG 0 (mapY fG pv nv)
    ; node-sum   = node-sum SI kidV
    ; nil-zero   = nil-zero (SumInv.zero0 SI)
    ; ans-normed = λ vn → ans-normed SI (proj₁ vn) (proj₂ vn)
    ; sym-field  = λ pv nv m hk → FL.sym-own fG 0 (FK.mapped fG ansF cntF e fG pv nv) m hk
    ; kid-slot   = λ pv nv → FK.kid-slot fG ansF cntF e fG 0 pv nv
    ; kids-len   = λ pv nv → FK.kids-len fG ansF cntF e fG 0 pv nv
    ; sz-kids    = λ pv nv → KS.szL-kids fG ansF cntF e fG pv nv }

-- ★ the owned walk's meaning
module SO {Γ} (ds : Defs Γ) {E : LTy} {G : LF} (pa : SrcPath) (alg : Tm Γ E (LF∙ (Kone ⊕f G) (Bt int)) (Bt int)) (fG : Flat G)
          (kids : (1 <ᵇ length (kidsOf G 0)) ≡ Data.Bool.Base.true) {z c : SV}
          (nilS : normal ds alg (envOf E) (sv-inl sv-unit) ≡ just z)
          (nodeT : normal ds alg (envOf E) (sv-inr (proj₁ (layIn G 0))) ≡ just c) (e : MV E)
          {s : Sig} {es : List SV} (SI : SumInv (kidsOf G 0) (proj₂ (layIn G 0)) z c s es)
          (kidV : kidIdx (kidAdds (kidsOf G 0) c) ≡ just (kidsOf G 0)) where
  open WS ds pa alg fG kids nilS nodeT e using (ansF; cntF; nil-mtW; node-mtW)

  sumO : SM.SumSem fG es
  sumO = SG.sumG fG ansF cntF e nil-mtW node-mtW SI kidV
