-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.PruneMean — plan 0.159, the other tree walks, prune B P3c: ★ WHAT THE PRUNE'S NODES
-- MEAN (`PMeaning`), as the loop reads it. A node's side, by its test's value at the node's symbols (`m-sd`, `m-tst`:
-- `PruneSplit.AtTag`); kept on the `inr` side: its written cell the answer's node, each child slot holding the answer
-- word of the child it walked (`m-node`, `MapNode`'s general cell `Cell′`); cut on the other: the answer a nil, its
-- word null (`m-cut`); a nil's answer a nil. `ansW` the answer's word: a kept node's its own, a cut node's or a nil's
-- null. The answers' cells among the tree's (`m-cells`). The instance from the core's run: `PruneMeaning`.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _≤_; _<_)
import Data.Nat
import Data.Bool.Base
open import Data.Bool.Base using (Bool)
open import Data.List using (List; []; _∷_; _++_; map)
open import Data.List.Relation.Unary.All using (All)
open import Data.Maybe.Base using (Maybe; just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
open import Relation.Nullary using (¬_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; AllocState; SV-Tag)
open import Once.Memory.HeapAddress using (HeapLocation)
open import Data.List.Membership.Propositional using (_∈_)

module Once.LinCore.VCode.Arm.TreeWrite.PruneMean (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (LTy; LF∙; μt; Kone; _⊕f_)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mmu; minl; minr; mone; wsz)
open import Once.LinCore.Events.Semantics fmt ans bw using (cnt)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; module Machine)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW; ordW)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; cellW; lay-null; nullTag)
open import Once.LinCore.VCode.Arm.TreeWalk.SumSem fmt ans bw using (module SM)
open import Once.LinCore.VCode.Arm.Recursion.Slots fmt ans bw using (module SlotsOf)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (σS)
open import Once.LinCore.VCode.Arm.TreeWalk.Visited fmt ans bw using (module TCs)
open import Once.LinCore.VCode.Arm.TreeWrite.LoopSetup fmt ans bw using (module LM)
open import Once.LinCore.VCode.Arm.TreeWrite.PruneSplit fmt ans bw using (AtTag)
import Once.LinCore.VCode.Arm.TreeWalk.Pushes

module PM {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; At; cellLoc)
  open VRelW {FS} U wordOf using (VV; place; LiveB)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (Susp)
  open Lowering U ncty using (cellOff; module TreeWrite)
  open LM {FS} U ncty wordOf ldConst fr P using (Code; module Loop)

  null : W
  null = SV-Tag nullTag

  -- `tst` the test, kept on the `inr` side; `θ` the walked tree's placement, `θ′` the answer's (its nodes the kept ones,
  -- at their blocks; its nils, a cut node's among them, at 0)
  module Mean (C : Code) (frm : ℕ) (bl : List (VBlock ℕ)) (st : List Susp)
              (θ : Id → ℕ) (hp₀ : HeapLocation → Maybe W) (al₀ : AllocState {FS}) (tst : SV) (inr : Bool) (θ′ : Id → ℕ) where
    open Code C
    open Loop C frm bl st θ hp₀ al₀ using (module NodeAt)
    open SlotsOf {G} using (T)
    open SM.LayerSem LS using (kidsN; syms)
    open TCs fG using (cs)
    open TreeWrite x wC p qs fs using (kid; src)
    open Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (treeW)

    Heap : Set
    Heap = HeapLocation → Maybe W

    record PMeaning {B : LTy} (ansOf : MV T × ℕ → MV B) (ansW : MV T × ℕ → W) (Good : MV T × ℕ → Set) : Set where
      field
        -- a node's side, read by its test at its symbols
        m-sd    : ∀ i pv nv → Good (mmu i (minr pv) , nv) → Bool
        m-tst   : ∀ i pv nv (gd : Good (mmu i (minr pv) , nv)) → AtTag (σS (syms pv nv)) tst (m-sd i pv nv gd)
        -- each written word the core's value, at a kept node (a cut node's words are never written)
        m-ok    : ∀ {i pv wp} (vvp : VV (θ , hp₀ , al₀) pv wp) (at : At hp₀ (place θ i) 0 (ordW wp)) nv (gd : Good (mmu i (minr pv) , nv))
                → m-sd i pv nv gd ≡ inr → NodeAt.WS.WOk vvp at nv ws
        m-bnd   : ∀ {j e} → (j , e) ∈ ws → cellOff wC j < cellW lay-null (wsz (LF∙ (Kone ⊕f G) T))
        m-kB    : ∀ {q} → q ∈ p ∷ qs → cellOff wC q < cellW lay-null (wsz (LF∙ (Kone ⊕f G) T))
        -- the answers' words
        w-nil   : ∀ j nv → ansW (mmu j (minl mone) , nv) ≡ treeW θ (mmu j (minl mone))
        w-kept  : ∀ i pv nv (gd : Good (mmu i (minr pv) , nv)) → m-sd i pv nv gd ≡ inr → ansW (mmu i (minr pv) , nv) ≡ treeW θ (mmu i (minr pv))
        w-cut   : ∀ i pv nv (gd : Good (mmu i (minr pv) , nv)) → ¬ m-sd i pv nv gd ≡ inr → ansW (mmu i (minr pv) , nv) ≡ null
        -- the answers
        m-nil   : ∀ j nv (h : Heap) (a : AllocState {FS}) → Good (mmu j (minl mone) , nv)
                → VV (θ′ , h , a) (ansOf (mmu j (minl mone) , nv)) (ansW (mmu j (minl mone) , nv) ∷ [])
        m-cut   : ∀ i pv nv (gd : Good (mmu i (minr pv) , nv)) → ¬ m-sd i pv nv gd ≡ inr → ∀ (h : Heap) (a : AllocState {FS})
                → VV (θ′ , h , a) (ansOf (mmu i (minr pv) , nv)) (null ∷ [])
        m-node  : ∀ {i pv wp} (vvp : VV (θ , hp₀ , al₀) pv wp) (at : At hp₀ (place θ i) 0 (ordW wp)) nv (gd : Good (mmu i (minr pv) , nv))
                → (sk : m-sd i pv nv gd ≡ inr) → ∀ (h : Heap) (a : AllocState {FS}) → LiveB a (θ i) (cellW lay-null (wsz (LF∙ (Kone ⊕f G) T)))
                → (∀ j → kid j ≡ Data.Bool.Base.false → h (cellLoc (place θ i) (cellOff wC j))
                         ≡ NodeAt.WS.wrH vvp at nv hp₀ (NodeAt.WS.wrs vvp at nv (m-ok vvp at nv gd sk) ++ NodeAt.WS.mvW vvp at nv (NodeAt.WS.mvI vvp at nv)) (cellLoc (place θ i) (cellOff wC j)))
                → (∀ {q kv} → kid q ≡ Data.Bool.Base.true → kv ∈ kidsN pv nv → hp₀ (cellLoc (place θ i) (cellOff wC (src q))) ≡ just (treeW θ (proj₁ kv))
                   → h (cellLoc (place θ i) (cellOff wC q)) ≡ just (ansW kv))
                → All (λ kv → VV (θ′ , h , a) (ansOf kv) (ansW kv ∷ [])) (kidsN pv nv)
                → VV (θ′ , h , a) (ansOf (mmu i (minr pv) , nv)) (treeW θ (mmu i (minr pv)) ∷ [])
        m-kids  : ∀ i pv nv → Good (mmu i (minr pv) , nv) → All Good (kidsN pv nv)
        m-cells : ∀ vn → Good vn → ∀ j → 1 ≤ cnt (ansOf vn) j → 1 ≤ θ′ j → θ′ j ∈ map θ (cs (proj₁ vn))
