-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWalk.FreeOps — plan 0.159, the other tree walks: ★ A TREE'S FREE WRITES NO OP. The owned walk
-- with no terms and nothing carried (`Lowering.TreeRead` at no names beside a waiting child): its blocks push, load, link
-- and free, so each instruction is the universe's trivially (`Image.Ops.OpIn`). At any base label, so for the free's own
-- function (`treeFreeOr`, what `Passes.OpsKept` reads of a tree's free key) and for the prune's in-line free
-- (`TreeWrite.Prune.F`, `TreeWrite.OpsPrune`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ)
open import Data.List using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe.Base using (just)
open import Data.Bool.Base using (true)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; sym; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.VCode.Arm.TreeWalk.FreeOps (fmt : TargetNum) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (LF; LTy; μt)
open import Once.LinCore.Image.Universe fmt bw using (Univ; module Univ; cty; module In)
open import Once.LinCore.Image.Machine fmt bw using (kfree; blockᴵ)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; treeOf)
open import Once.LinCore.VCode.Syntax fmt using (VIns)
import Once.LinCore.VCode.Image.Ops
import Once.LinCore.VCode.Image.EveryInstruction

module FO {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) where
  open Lowering U ncty using (blockFun; recMore; recFns; treeFreeOr; listFreeOr; lowBlock; module TreeRead; noLeaf)
  open In U using (CIn)
  open Once.LinCore.VCode.Image.Ops fmt bw {FS} using (OpIn)
  open Once.LinCore.VCode.Image.EveryInstruction fmt {FS} using (AllC; AllF)

  private
    OI : VIns ℕ → Set
    OI = OpIn U

  -- ★ the walk's next node, from base label `b`: its waiting children pushed in line, then the step down
  lines-ok : ∀ x wC p qs b rs → AllC OI (TreeRead.D′.inLines true x wC p qs [] noLeaf [] b wC rs)
  lines-ok x wC p qs b []       = _
  lines-ok x wC p qs b (r ∷ rs) = _ , lines-ok x wC p qs b rs

  -- ★★ a tree's free holds only the universe's ops
  free-arm : ∀ {F p qs} → treeOf F ≡ just (p , qs) → ∀ j (ev : CIn (blockᴵ (kfree (μt F))))
           → AllF OI (blockFun j (kfree (μt F)) ev) × All (AllF OI) (recMore j (recFns j (kfree (μt F))))
  free-arm {F} {p} {qs} q j ev =
      subst (AllF OI) (sym (cong (λ m → treeFreeOr j F m (listFreeOr j F (lowBlock j (kfree (μt F)) ev))) q))
            (_ , (_ ∷ lines-ok 0 _ p qs 0 qs ∷ _ ∷ _ ∷ _ ∷ []))
    , []
