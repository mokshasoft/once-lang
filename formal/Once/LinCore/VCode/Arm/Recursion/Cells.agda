-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Recursion.Cells — plan 0.159 arm 2 B (R4a): ★ A TREE'S CELLS. A tree of a layer `1 + G`
-- (`G` flat: `Arm.Recursion.CoreRun.Flat`) lies null-nil (`VCode.Compile.Lower.muLay`): a nil is the tag word, a node
-- a cell of its payload's words (`VCode.Sim.Words.vcons`). Its nodes' ids (`tids`, the nils' none) are the cells the
-- fold's call frees: live (`vv-tlive`), each held (`tids-cnt`), and so, the heap holding each at most once, distinct
-- live cells (`tcells-of`), as `Arm.Monoid.Segment.ncells-of` for a counter.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _+_; _≤_; z≤n)
import Data.Nat
open import Data.Nat.Properties using (≤-trans; +-monoʳ-≤; +-mono-≤)
open import Data.List using (List; []; _∷_; _++_; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.All.Properties using (++⁺)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; AllocState)

module Once.LinCore.VCode.Arm.Recursion.Cells (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (LF; LF∙; μt; Kone; _⊕f_)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Values fmt bw using (MV; Id; mmu; minl; minr; mpair; mone; mbase; wsz)
open import Once.LinCore.Events.Semantics fmt ans bw using (cnt; δ)
open import Once.LinCore.VCode.Syntax fmt using (VFun)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (lay-null; cellW)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat; f-id; f-one; f-b; f-pair)
open import Once.LinCore.VCode.Arm.Monoid.Loop fmt ans bw using (module L)
open import Once.LinCore.VCode.Arm.Monoid.Segment fmt ans bw using (module S)

module TC {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (P : List (VFun ℕ))
          {G : LF} (fG : Flat G) where
  open VRelW {FS} U wordOf using (VV; LiveB; place; vone; vpair; vbase; vmuC; vnil; vcons)
  open L {FS} U ncty wordOf ldConst fr P using (Cells)
  open S {FS} U ncty wordOf ldConst fr P using (occ; occ-in; cells-at)

  F : LF
  F = Kone ⊕f G

  -- a cell's width
  wC : ℕ
  wC = cellW lay-null (wsz (LF∙ F (μt F)))

  -- the nodes' ids, a node first
  mutual
    tids : MV (μt F) → List Id
    tids (mmu i (minl x)) = []
    tids (mmu i (minr p)) = i ∷ tidsL fG p

    tidsL : ∀ {H} → Flat H → MV (LF∙ H (μt F)) → List Id
    tidsL f-id v                    = tids v
    tidsL f-one v                   = []
    tidsL f-b v                     = []
    tidsL (f-pair fa fb) (mpair a b) = tidsL fa a ++ tidsL fb b

  occ-++ : ∀ i (xs ys : List Id) → occ i (xs ++ ys) ≡ occ i xs + occ i ys
  occ-++ i []       ys = refl
  occ-++ i (x ∷ xs) ys = trans (cong (δ x i +_) (occ-++ i xs ys)) (sym (Data.Nat.Properties.+-assoc (δ x i) (occ i xs) (occ i ys)))

  -- ★ each node's id at most as often as the tree holds it
  mutual
    occ-tids : ∀ (v : MV (μt F)) i → occ i (tids v) ≤ cnt v i
    occ-tids (mmu j (minl x)) i = z≤n
    occ-tids (mmu j (minr p)) i = +-monoʳ-≤ (δ j i) (occ-tidsL fG p i)

    occ-tidsL : ∀ {H} (fH : Flat H) (v : MV (LF∙ H (μt F))) i → occ i (tidsL fH v) ≤ cnt v i
    occ-tidsL f-id v i                     = occ-tids v i
    occ-tidsL f-one v i                    = z≤n
    occ-tidsL f-b v i                      = z≤n
    occ-tidsL (f-pair fa fb) (mpair a b) i =
      ≤-trans (Data.Nat.Properties.≤-reflexive (occ-++ i (tidsL fa a) (tidsL fb b))) (+-mono-≤ (occ-tidsL fa a i) (occ-tidsL fb b i))

  tids-cnt : ∀ (v : MV (μt F)) {i} → i ∈ tids v → 1 ≤ cnt v i
  tids-cnt v {i} m = ≤-trans (occ-in (tids v) m) (occ-tids v i)

  -- ★ each node's cell live, of the width
  mutual
    vv-tlive : ∀ {θ rd al} {v : MV (μt F)} {ws} → VV (θ , rd , al) v ws → All (λ i → LiveB al (θ i) wC) (tids v)
    vv-tlive (vmuC () _ _ _)
    vv-tlive (vnil _)        = []
    vv-tlive (vcons pv _ lb) = lb ∷ vv-tliveL fG pv

    vv-tliveL : ∀ {θ rd al H} (fH : Flat H) {v : MV (LF∙ H (μt F))} {ws} → VV (θ , rd , al) v ws → All (λ i → LiveB al (θ i) wC) (tidsL fH v)
    vv-tliveL f-id vv                 = vv-tlive vv
    vv-tliveL f-one vv                = []
    vv-tliveL f-b vv                  = []
    vv-tliveL (f-pair fa fb) (vpair pa pb) = ++⁺ (vv-tliveL fa pa) (vv-tliveL fb pb)

  -- ★★ the tree's cells, as the fold's call takes them
  tcells-of : ∀ {θ rd al} {v : MV (μt F)} {ws} (Lv : Id → ℕ) → (∀ i j → 1 ≤ Lv i → 1 ≤ Lv j → 1 ≤ θ i → θ i ≡ θ j → i ≡ j)
            → (∀ i → cnt v i ≤ Lv i) → (∀ i → Lv i ≤ 1) → VV (θ , rd , al) v ws
            → Cells wC al (map (place θ) (tids v))
  tcells-of {v = v} Lv inj cv l1 vv =
    cells-at wC (Data.Nat.Properties.m≤m⊔n 1 (wsz (LF∙ G (μt F)))) Lv inj (tids v) (vv-tlive vv) (λ i → ≤-trans (occ-tids v i) (cv i)) l1
