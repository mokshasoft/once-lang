-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWalk.SumLent — plan 0.159, the other tree walks W6: the lent walk's meaning as the tree
-- sum's loop reads it (`SumOwned.SG.sumG` at `CoreRun.walk-runB`): its lent map's layer symbols the owned layer's at the
-- children's answers (`map-eqS`: a flat layer's shape is its own), so a node's normal form stands for its answer there.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ)
open import Data.List using (List; []; _++_)
open import Data.Maybe.Base using (just)
import Data.Bool.Base
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; cong₂; trans; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; int)

module Once.LinCore.VCode.Arm.TreeWalk.SumLent (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF; LTy; LF∙; Bt; Kone; _⊕f_; _⊗t_; Sig; μt; shapeF; lentOn)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Core.Values fmt bw using (MV; mmu; minl; minr; mone; mpair; mbase)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; normal; envOf; sv-inl; sv-inr; sv-unit)
open import Once.LinCore.CoreOpt.NormaliseSound fmt ans bw using (Mt; m-unit; m-inl; m-inr; Out; module Out; normal-sound)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (layIn; kidsOf)
open import Once.LinCore.VCode.Arm.Monoid.ImageRun fmt ans bw using (env-mt)
open import Once.LinCore.VCode.Arm.Recursion.Step fmt ans bw using (RecOutW; module RecOutW)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat; f-id; f-one; f-b; f-pair; σS; noS; module InductionBG)
open import Once.LinCore.VCode.Arm.Recursion.NodeVal fmt ans bw using (module NVG)
open import Once.LinCore.VCode.Arm.TreeWalk.CoreRun fmt ans bw using (layInSyms; layInSymsS; mt-layInS; walk-runB)
open import Once.LinCore.VCode.Arm.TreeWalk.CoverSum fmt ans bw using (kidIdx; kidAdds)
open import Once.LinCore.VCode.Arm.TreeWalk.NodeSum fmt ans bw using (SumInv)
open import Once.LinCore.VCode.Arm.TreeWalk.SumSem fmt ans bw using (module SM)
open import Once.LinCore.VCode.Arm.TreeWalk.SumOwned fmt ans bw using (module SG)

module SL {Γ} (ds : Defs Γ) {E : LTy} {G : LF} (pa : SrcPath) {p : lentOn ≡ Data.Bool.Base.true}
          (alg : Tm Γ (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E) (LF∙ (shapeF (Kone ⊕f G)) (Bt int)) (Bt int)) (fG : Flat G) {z c : SV}
          (nilS : normal ds alg (envOf (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E)) (sv-inl sv-unit) ≡ just z)
          (nodeT : normal ds alg (envOf (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E)) (sv-inr (proj₁ (layIn G 0))) ≡ just c) (e : MV E) where
  T = μt (Kone ⊕f G)

  -- the lent walk's answer and counter at a tree
  ansF : MV E → MV T → ℕ → MV (Bt int)
  ansF e′ v n = RecOutW.w (walk-runB ds pa {p} alg fG nilS nodeT e′ v n)

  cntF : MV E → MV T → ℕ → ℕ
  cntF e′ v n = RecOutW.n′ (walk-runB ds pa {p} alg fG nilS nodeT e′ v n)

  open NVG fG ansF cntF e using (mapY; mapN)

  module IB = InductionBG ds pa {p} alg fG nilS (proj₁ (layIn G 0)) (layInSymsS fG 0) (λ y → mt-layInS fG 0 y (layInSymsS fG 0 y) (λ m → m)) nodeT e using (foldB; mapLB; module MapOutB)

  private
    id-S : ∀ i (y : MV (Bt int)) → layInSymsS f-id i y ≡ layInSyms f-id i y
    id-S i (mbase h) = refl

  -- ★ the lent map's layer symbols: the owned layer's, at the children's answers
  map-eqS : ∀ {H} (fH : Flat H) i (x : MV (LF∙ H T)) n
          → (layInSymsS fH i (IB.MapOutB.y (IB.mapLB fH x n)) ≡ layInSyms fH i (mapY fH x n)) × (IB.MapOutB.n′ (IB.mapLB fH x n) ≡ mapN fH x n)
  map-eqS f-id i x n = id-S i (RecOutW.w (IB.foldB x n)) , refl
  map-eqS f-one i x n = refl , refl
  map-eqS f-b i (mbase h) n = refl , refl
  map-eqS (f-pair {G₁} fa fb) i (mpair x y) n =
    let ea = map-eqS fa i x n
        j = proj₂ (layIn G₁ i)
        eb = map-eqS fb j y (IB.MapOutB.n′ (IB.mapLB fa x n))
    in cong₂ _++_ (proj₁ ea) (trans (proj₁ eb) (cong (λ m → layInSyms fb j (mapY fb y m)) (proj₂ ea)))
       , trans (proj₂ eb) (cong (mapN fb y) (proj₂ ea))

  nil-mtL : ∀ j n → Mt (σS []) z (Bt int) (ansF e (mmu j (minl mone)) n)
  nil-mtL j n = Out.mt (normal-sound {σS []} (noS []) alg n nilS (env-mt (mpair (minl mone) e)) (m-inl m-unit))

  node-mtL : ∀ i q n → Mt (σS (layInSyms fG 0 (mapY fG q n))) c (Bt int) (ansF e (mmu i (minr q)) n)
  node-mtL i q n =
    let mo = IB.mapLB fG q n
        ss = layInSymsS fG 0 (IB.MapOutB.y mo)
    in subst (λ s′ → Mt (σS s′) c (Bt int) (ansF e (mmu i (minr q)) n)) (proj₁ (map-eqS fG 0 q n))
         (Out.mt (normal-sound {σS ss} (noS ss) alg (IB.MapOutB.n′ mo) nodeT (env-mt (mpair (minr q) e))
                    (m-inr (mt-layInS fG 0 (IB.MapOutB.y mo) ss (λ m → m)))))

  -- ★ the lent walk's meaning
  sumL : ∀ {s : Sig} {es : List SV} → SumInv (kidsOf G 0) (proj₂ (layIn G 0)) z c s es → kidIdx (kidAdds (kidsOf G 0) c) ≡ just (kidsOf G 0)
       → SM.SumSem fG es
  sumL SI kidV = SG.sumG fG ansF cntF e nil-mtL node-mtL SI kidV
