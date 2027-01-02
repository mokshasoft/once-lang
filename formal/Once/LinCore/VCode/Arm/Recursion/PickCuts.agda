-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Recursion.PickCuts — plan 0.159, the other tree walks, height B, H5: ★ A PICK'S LAST CUTS'
-- VALUES at every node. A pick's last child cuts its three results together (`cutsX` over the answer's expressions,
-- the held words cut: `Cut.CX.cutsX-mt` over the node's symbols with them, keyed by `KeyedExt.keyed-ext`); the join
-- block 5 ends reads the test's alone (`PickCode.testOf`), its value the third: `R1X`, the three cut, and `R1T`, the
-- provider `Body2Val.R1F` the stages take, whose cuts are `R1X`'s (`vs`, `cv` the same, so a side's derivation over
-- `R1X`'s symbols is one over the stages').
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; _+_; _<_)
open import Data.Bool.Base using (Bool; true)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base)
open import Once.Spec.Name using (CanonicalName)

module Once.LinCore.VCode.Arm.Recursion.PickCuts (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (LF; LTy; LF∙; μt; Kone; _⊕f_)
open import Once.LinCore.Core.Values fmt bw using (MV; Id)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (layIn; kidsOf)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat; Syms)
open import Once.LinCore.VCode.Arm.Recursion.Cut fmt ans bw using (Mts; rngL; Keyed; cv[]; module XS; module CX)
open import Once.LinCore.VCode.Arm.Recursion.NodeVal fmt ans bw using (FoldI)
open import Once.LinCore.VCode.Arm.Recursion.KeyedExt fmt ans bw using (keyed-ext; node-lt)
open import Once.LinCore.VCode.Arm.Recursion.PickCode fmt bw using (testOf)
import Once.LinCore.VCode.Arm.Recursion.Body2Val

-- ★ the test's derivation, the third of three
mtsT : ∀ {ss es avs} → Mts ss es avs → Σ (List (Σ LTy MV)) λ avL → Mts ss (testOf es) avL
mtsT (_ Mts.∷ (_ Mts.∷ (d Mts.∷ Mts.[]))) = _ , (d Mts.∷ Mts.[])
mtsT Mts.[] = [] , Mts.[]
mtsT (_ Mts.∷ Mts.[]) = [] , Mts.[]
mtsT (_ Mts.∷ (_ Mts.∷ Mts.[])) = [] , Mts.[]
mtsT (_ Mts.∷ (_ Mts.∷ (_ Mts.∷ (_ Mts.∷ _)))) = [] , Mts.[]

-- (the cuts the test's join reads, the same cuts)
module _ (ss : Syms) (bs : ℕ) where
  open XS ss bs using (CutsR; module CutsR)

  restrictT : ∀ {r avs} → CutsR [] [] r avs → Σ (List (Σ LTy MV)) λ avL → CutsR [] [] (testOf (proj₁ r) , proj₂ r) avL
  restrictT R = proj₁ (mtsT (CutsR.mts R)) , record { vs = CutsR.vs R ; cv = CutsR.cv R ; mts = proj₂ (mtsT (CutsR.mts R)) }

module PK (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          {E G} (fG : Flat G) (FI : FoldI fG E) (eE : MV E) (own : Bool)
          (x wC : ℕ) (i l : ℕ) (g : CanonicalName) (nils nodes : List SV)
          (aEq : proj₂ (layIn G 0) ≡ wC) (k2 : kidsOf G 0 ≡ i ∷ l ∷ []) where
  module B2V = Once.LinCore.VCode.Arm.Recursion.Body2Val.B2V fmt ans bw U ncty fG FI eE own x wC i l g nils nodes
  open B2V using (module TR; module NVm; module At; R1F)

  -- (the cuts of the three, child 1's)
  cutX : ℕ → List SV × List SV
  cutX nR = TR.cutsX 1 (TR.b₀ + nR) (proj₁ TR.split) []

  cutT : ℕ → List SV × List SV
  cutT nR = testOf (proj₁ (cutX nR)) , proj₂ (cutX nR)

  -- ★ the node's symbols with the held words', keyed
  kyH : ∀ i₀ p n {avN} eN ky rN nR r0 r1 → Keyed (At.XH.Ext i₀ p n {avN} eN ky rN nR r0 r1 (At.H i₀ p n eN ky rN nR r0 r1))
  kyH i₀ p n eN ky rN nR r0 r1 =
    keyed-ext (NVm.nodeSyms p n) TR.b₀ (At.H i₀ p n eN ky rN nR r0 r1) ky
      (λ {k} m → subst (k <_) (cong₂ _+_ aEq (cong length k2)) (node-lt fG FI eE p n m))

  -- ★★ the three cut, at every node
  R1X : ∀ nR i₀ p n {avN} eN ky rN r0 r1 → At.X1.CutsR i₀ p n {avN} eN ky rN nR r0 r1 [] [] (cutX nR) avN
  R1X nR i₀ p n eN ky rN r0 r1 =
    CX.cutsX-mt U ncty own x wC 1 (i ∷ l ∷ []) g nils nodes (At.XH.Ext i₀ p n eN ky rN nR r0 r1 (At.H i₀ p n eN ky rN nR r0 r1))
      (kyH i₀ p n eN ky rN nR r0 r1) 1 (TR.b₀ + nR)
      (A.XH.CutsR.mts A.SR) r1 [] [] cv[]
    where
      module A = At i₀ p n eN ky rN nR r0 r1 using (SR; module XH)

  -- ★★ the test's: the stages' last cuts
  R1T : ∀ nR → R1F (cutT nR) nR
  R1T nR i₀ p n eN ky rN r0 r1 =
    restrictT (At.XH.Ext i₀ p n eN ky rN nR r0 r1 (At.H i₀ p n eN ky rN nR r0 r1)) (TR.b₀ + nR) (R1X nR i₀ p n eN ky rN r0 r1)
