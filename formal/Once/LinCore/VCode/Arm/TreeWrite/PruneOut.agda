-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.PruneOut — plan 0.159, the other tree walks, prune B P3c: ★ THE PRUNE'S LOOP STATED.
-- CopyLoop's form, at LoopMap's nodes: a subtree waits in a hole (its parent's field; `HoleI`), the word there its own;
-- its run, from the test (or the pop, a nil), reaches the pop block (`Out`) with the hole holding the answer's word
-- (`ansW`: kept, the node's own; cut, null), the answer related at the heap and the marks then (`AnsV`; the marks move
-- where a cut tree's blocks are freed), the heap as it was off the hole and the subtree's blocks, the marks off them.
-- `RT`: a tree's run; `RL`: the pending holes' (`HoleWaits.HW.stkH`). The cases: `PruneBody` (a kept node),
-- `PruneCase` (a cut, a pending hole), the recursion `PruneLoop`.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _+_; _≤_; _<_)
import Data.Nat
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.List using (List; []; _∷_; _++_; map)
open import Data.List.Relation.Unary.All using (All)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.Maybe.Base using (Maybe; just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Relation.Nullary using (¬_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Codegen.AllocExpandRen using (ref-of)
open import Once.Memory.HeapAddress using (HeapLocation)
open import Data.List.Membership.Propositional using (_∈_)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState; AllocState; module AllocState)

module Once.LinCore.VCode.Arm.TreeWrite.PruneOut (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (LTy)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; serial)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; VCode; vpop; brt; _⨾_; module Step; module Machine)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.VCode.Arm.TreeWalk.SumSem fmt ans bw using (module SM)
open import Once.LinCore.VCode.Arm.Recursion.Slots fmt ans bw using (module SlotsOf)
open import Once.LinCore.VCode.Arm.TreeWalk.Visited fmt ans bw using (module TCs)
open import Once.LinCore.VCode.Arm.TreeWrite.LoopSetup fmt ans bw using (module LM)
import Once.LinCore.VCode.Arm.Recursion.Push
import Once.LinCore.VCode.Arm.TreeWalk.Pushes
import Once.LinCore.VCode.Arm.TreeWalk.NodeFacts
import Once.LinCore.VCode.Arm.TreeWalk.Loads
import Once.LinCore.VCode.Arm.TreeWrite.HoleWaits
import Once.LinCore.VCode.Arm.TreeWrite.PruneSetup
import Once.LinCore.VCode.Arm.TreeWrite.PruneMean
import Once.LinCore.VCode.Trace.Residue
import Once.LinCore.VCode.Machine.AddrCell

module PO {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; cellLoc; cellPtr)
  open VRelW {FS} U wordOf using (VV; place)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepsS; Susp)
  open Once.LinCore.VCode.Arm.Recursion.Push.PP fmt ans bw {FS} U ncty wordOf ldConst fr P using (Stk)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr)
  open Once.LinCore.VCode.Machine.AddrCell.AC fmt ans bw {FS} U ncty wordOf ldConst fr P using (addrPtr)
  open Lowering U ncty using (readsF; seqI; module TreeNames; module TreeWrite)
  open LM {FS} U ncty wordOf ldConst fr P using (Code; module Loop)
  open Once.LinCore.VCode.Arm.TreeWrite.PruneSetup.PS fmt ans bw {FS} U ncty wordOf ldConst fr P using (PSetup)
  open Once.LinCore.VCode.Arm.TreeWalk.Loads.LD fmt ans bw {FS} U ncty wordOf ldConst fr P using (ldsC)

  module Run (C : Code) (frm : ℕ) (bl : List (VBlock ℕ)) (st : List Susp) (S : PSetup C frm bl st)
             (θ : Id → ℕ) (hp₀ : HeapLocation → Maybe W) (al₀ : AllocState {FS}) where
    open Code C
    open PSetup S
    open Loop C frm bl st θ hp₀ al₀ using (hpOf; Agr; Nd)
    open SM fG using (sz; szs)
    open SlotsOf {G} using (T)
    open SM.LayerSem LS using (kidsN)
    open TCs fG using (cs; csL; css)
    open TreeNames x using (t; l; r; flds)
    open TreeWrite x wC p qs fs using (h; way)
    open Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (treeW; isNil)
    open Once.LinCore.VCode.Arm.TreeWalk.NodeFacts.NF fmt ans bw {FS} U ncty wordOf ldConst fr P fG LS using (TV)
    open Once.LinCore.VCode.Arm.TreeWrite.HoleWaits.HW fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (Heap; Pend; stkH)

    popC testC : VCode ℕ
    popC  = vpop h ⨾ brt h endL [] takeL []
    testC = ldsC x flds wC (readsF tst []) (seqI ts (way inr g 2 cutL))

    module At (θ′ : Id → ℕ) {B : LTy} (ansOf : MV T × ℕ → MV B) (ansW : MV T × ℕ → W) (Good : MV T × ℕ → Set)
              (Mn : Once.LinCore.VCode.Arm.TreeWrite.PruneMean.PM.Mean.PMeaning fmt ans bw {FS} U ncty wordOf ldConst fr P
                      C frm bl st θ hp₀ al₀ tst inr θ′ ansOf ansW Good)
              (a₀ : AllocState {FS}) (size : ∀ y → AllocState.block-size a₀ y ≡ AllocState.block-size al₀ y)
              (csK : ∀ pv nv → csL fG pv ≡ css (kidsN pv nv)) where

      -- ★ an answer, related at a heap and the marks
      AnsV : Heap → (ℕ → Bool) → MV T × ℕ → Set
      AnsV hp M vn = VV (θ′ , hp , record al₀ { freed = M }) (ansOf vn) (ansW vn ∷ [])

      -- ★ a subtree waiting in its hole: a field of a live cell, holding the subtree's word
      record HoleI (M : ℕ → Bool) (m : Mem) (pd : Pend) : Set where
        field
          hi : Id
          hk : ℕ
          he : proj₂ pd ≡ cellLoc hi hk
          fz : M (serial hi) ≡ false
          lt : hk < AllocState.block-size a₀ (serial hi)
          hc : hpOf m (proj₂ pd) ≡ just (treeW θ (proj₁ (proj₁ pd)))

      -- ★ what a run from a block to the pop gives: the heap as it was off the holes `Hs` and the blocks of the trees `Cs`,
      -- the marks off those blocks, `Q` of the heap and the marks
      record Out (cd : VCode ℕ) (e₀ : Env) (m : Mem) (M : ℕ → Bool) (rs : List W) (Hs : List HeapLocation) (Cs : List Id)
                 (Q : Heap → (ℕ → Bool) → Set) : Set where
        field
          N     : ℕ
          e′    : Env
          m′    : Mem
          run   : stepsS P N (vstate frm bl cd e₀ m st) ≡ vstate frm bl popC e′ m′ st
          keepE : ∀ y → y < flds → ¬ y ≡ t → ¬ y ≡ x → ¬ y ≡ h → ¬ y ≡ l → ¬ y ≡ r → e′ y ≡ e₀ y
          M′    : ℕ → Bool
          mM    : ∀ y → ¬ y ∈ map θ Cs → M′ y ≡ M y
          off   : ∀ hl → ¬ hl ∈ Hs → ¬ ref-of {FS} hl ∈ map θ Cs → hpOf m′ hl ≡ hpOf m hl
          got   : Q (hpOf m′) M′
          stk   : Stk a₀ M′ rs m′
          log   : LocState.ev-log (Mem.loc m′) ≡ LocState.ev-log (Mem.loc m)
          tr    : Tr N (vstate frm bl cd e₀ m st)

      -- ★ a tree's run, from its hole: the test, or the pop at a nil
      RT : ℕ → Set
      RT f = ∀ (vn : MV T × ℕ) → sz (proj₁ vn) ≤ f → TV θ hp₀ al₀ vn → Good vn → ∀ (e₀ : Env) m M rs (pd : Pend) → proj₁ pd ≡ vn
           → Unique (map θ (cs (proj₁ vn))) → All (λ b → ¬ ref-of {FS} (proj₂ pd) ≡ b) (map θ (cs (proj₁ vn)))
           → e₀ x ≡ just (treeW θ (proj₁ vn)) → (H : HoleI M m pd) → e₀ h ≡ just (addrPtr (HoleI.hi H) (HoleI.hk H))
           → Agr (cs (proj₁ vn)) m → All (λ b → M b ≡ false) (map θ (cs (proj₁ vn))) → Stk a₀ M rs m
           → Out (if isNil (proj₁ vn) then popC else testC) e₀ m M rs (proj₂ pd ∷ []) (cs (proj₁ vn))
                 (λ hp M′ → (hp (proj₂ pd) ≡ just (ansW vn)) × AnsV hp M′ vn)

      -- ★ the pending holes' runs, from the pop: each subtree waiting in its own hole, off the others' blocks
      RL : ℕ → List Pend → Set
      RL f L = ∀ rs → szs (map proj₁ L) ≤ f → All (λ pd → TV θ hp₀ al₀ (proj₁ pd)) L → All (λ pd → Good (proj₁ pd)) L
             → All (λ pd → Nd (proj₁ pd)) L → ∀ (e₀ : Env) m M → Unique (map θ (css (map proj₁ L))) → Unique (map proj₂ L)
             → All (HoleI M m) L → All (λ pd → All (λ b → ¬ ref-of {FS} (proj₂ pd) ≡ b) (map θ (css (map proj₁ L)))) L
             → Agr (css (map proj₁ L)) m → All (λ b → M b ≡ false) (map θ (css (map proj₁ L))) → Stk a₀ M (stkH L ++ rs) m
             → Out popC e₀ m M rs (map proj₂ L) (css (map proj₁ L))
                   (λ hp M′ → All (λ pd → (hp (proj₂ pd) ≡ just (ansW (proj₁ pd))) × AnsV hp M′ (proj₁ pd)) L)
