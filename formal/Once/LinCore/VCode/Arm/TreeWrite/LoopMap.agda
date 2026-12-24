-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.LoopMap — plan 0.159, the other tree walks, map B10: ★★ THE OWNED MAP'S LOOP, by
-- fuel, as the owned sum's (`TreeWalk.LoopOwn.LO.Loop`): a tree's run from its block to the pop block leaves the heap
-- as it was off the tree's cells and the tree's answer related on them (`run-tree`); the pending trees' runs each
-- theirs (`run-list`). A node's run is its block's (`NodeMap.NM.Node.node-map`: the node's own words written, its
-- children pushed), its first child's, its pushed children's; the cells apart (`Unique` of the blocks), so a run's
-- writes miss the node's cell and the trees met before (`vv-frame`). What a node's writes mean is the loop's
-- parameter (`Meaning`): the node's words (`WOk`), its answer from its cell and its children's answers (`m-node`),
-- the answer's cells the tree's (`m-cells`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _<_; z≤n; s≤s)
import Data.Nat
import Data.Nat.Properties
import Data.Empty
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
import Data.Bool.ListAction
open import Data.List using (List; []; _∷_; _++_; length; map; foldr)
import Data.List.Properties
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
import Data.List.Relation.Unary.All.Properties
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary using (¬_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.Memory.HeapAddress using (HeapLocation; heap-loc; mkHeapRef)
open import Once.CCC.Codegen.AllocExpandRen using (ref-of)
open import Data.List.Membership.Propositional using (_∈_)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState; AllocState; module AllocState)

module Once.LinCore.VCode.Arm.TreeWrite.LoopMap (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (LF; LTy; LF∙; μt; Kone; _⊕f_)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mmu; minl; minr; mone; wsz)
open import Once.LinCore.Events.Semantics fmt ans bw using (cnt)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (layIn; kidsOf)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; vblock; VCode; VIns; vld; vpop; brt; _⨾_; module Step; module Machine)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW; ordW)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; cellW; lay-null)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat; Syms)
open import Once.LinCore.VCode.Arm.TreeWalk.SumSem fmt ans bw using (module SM)
open import Once.LinCore.VCode.Arm.TreeWalk.Visited fmt ans bw using (module TCs; uniq-↭; uniq-l; uniq-hd)
import Once.LinCore.VCode.Arm.Recursion.Expr
import Once.LinCore.VCode.Arm.Recursion.Push
import Once.LinCore.VCode.Arm.TreeWalk.Pushes
import Once.LinCore.VCode.Arm.TreeWalk.NodeLent
import Once.LinCore.VCode.Arm.TreeWalk.NodeOwn
import Once.LinCore.VCode.Arm.TreeWalk.NodeFacts
import Once.LinCore.VCode.Arm.TreeWalk.Loads
import Once.LinCore.VCode.Arm.TreeWalk.TermRun
import Once.LinCore.VCode.Arm.TreeWrite.Writes
import Once.LinCore.VCode.Arm.TreeWrite.Waits
import Once.LinCore.VCode.Arm.TreeWrite.NodeMap
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Sim.FreeKeepsWords
import Once.LinCore.VCode.Trace.Residue

module LM {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; cellPtr; cellLoc; At)
  open VRelW {FS} U wordOf using (VV; place; vv-len; vmuC; vcons; LiveB)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; set; popM)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepsS; Susp; blockAt)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-hit)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (LitOK)
  open Once.LinCore.VCode.Arm.Recursion.Expr.EX fmt ans bw {FS} U ncty wordOf ldConst fr P using (OpC)
  open Once.LinCore.VCode.Arm.Recursion.Push.PP fmt ans bw {FS} U ncty wordOf ldConst fr P using (Stk; module Stk; Same; module Same)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; tr-0; tr-+)
  open Once.LinCore.VCode.Arm.TreeWalk.TermRun.TM fmt ans bw {FS} U ncty wordOf ldConst fr P using (OwnF)
  open Once.LinCore.VCode.Arm.TreeWalk.Loads.LD fmt ans bw {FS} U ncty wordOf ldConst fr P using (ldsC)
  open Once.LinCore.VCode.Arm.TreeWrite.Writes.WR fmt ans bw {FS} U ncty wordOf ldConst fr P using (Heap; module Words)
  open Once.LinCore.VCode.Arm.TreeWalk.NodeOwn.NO fmt ans bw {FS} U ncty wordOf ldConst fr P using (size-enterN)
  open Once.LinCore.VCode.Sim.FreeKeepsWords.F fmt ans bw {FS} U wordOf using (Frm; Off; vv-frame)
  open Lowering U ncty using (cellOff; seqI; module TreeNames; module TreeWrite)

  module Loop (lok : LitOK) (oV : OpC) {G : LF} (fG : Flat G) (LS : SM.LayerSem fG)
              (x wC p : ℕ) (qs : List ℕ) (fs : List SV) (kE : p ∷ qs ≡ kidsOf G 0) (nE : proj₂ (layIn G 0) ≡ wC)
              (wlen : wsz (LF∙ G (μt (Kone ⊕f G))) ≡ wC)
              (frm : ℕ) (bl : List (VBlock ℕ)) (st : List Susp) (popL waitL : ℕ) (nodeC : VCode ℕ)
              (R : List ℕ) (ws : List (ℕ × SV)) (wcode : List (VIns ℕ)) (c₀ c″ : ℕ)
              (goE : TreeWrite.goW x wC p qs fs ws c₀ ≡ just (wcode , c″)) (flc : TreeNames.flds x + proj₂ (layIn G 0) ≤ c₀)
              (nodeE : nodeC ≡ ldsC x (TreeNames.flds x) wC R (seqI wcode (Once.LinCore.VCode.Arm.TreeWrite.Waits.AW.Wait.wts fmt ans bw {FS} U ncty wordOf ldConst fr P {G}
                                  frm bl st x (TreeNames.t x) wC (vld x x (cellOff wC p) ⨾ brt x popL [] 1 []) waitL qs)))
              (ipl : Data.Bool.ListAction.all (λ j → TreeWrite.src x wC p qs fs j Data.Nat.≡ᵇ j) (p ∷ qs) ≡ true)
              (rown : ∀ {k} → k ∈ R → OwnF (kidsOf G 0) (proj₂ (layIn G 0)) k)
              (θ : Id → ℕ) (hp₀ : HeapLocation → Maybe W) (al₀ : AllocState {FS}) where
    open SM fG using (T; sz; szL; szs)
    open SM.LayerSem LS using (kidsN; syms; kids-len; sz-kids)
    open TCs fG using (cs; csL; css)
    open TreeNames x using (t; flds)
    open Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (treeW; isNil; pushK; stkW; KidsAt; ka∷; ka[])
    open Once.LinCore.VCode.Arm.TreeWalk.NodeFacts.NF fmt ans bw {FS} U ncty wordOf ldConst fr P fG LS using (TV; n; ks)
    open Once.LinCore.VCode.Arm.TreeWalk.NodeFacts.NF.At fmt ans bw {FS} U ncty wordOf ldConst fr P fG LS θ hp₀ al₀ wC nE using (module Node)

    -- ★ a node's words, as the writes read them
    module NodeAt {i} {pv : MV (LF∙ G T)} {wp} (vvp : VV (θ , hp₀ , al₀) pv wp) (at : At hp₀ (place θ i) 0 (ordW wp)) (nv : ℕ) where
      module ND = Node vvp at (trans (vv-len vvp) wlen) nv
      module WS = Words lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) frm bl st x wC p qs fs n ks ND.ci ND.H R (syms pv nv) ND.sym-ok rown

    -- ★ what a node's writes mean (`MapMeaning` proves it): the node's words, its answer, the answer's cells
    record Meaning {B : LTy} (θ′ : Id → ℕ) (ansOf : MV T × ℕ → MV B) : Set where
      field
        m-ok    : ∀ {i pv wp} (vvp : VV (θ , hp₀ , al₀) pv wp) (at : At hp₀ (place θ i) 0 (ordW wp)) nv → NodeAt.WS.WOk vvp at nv ws
        m-bnd   : ∀ {j e} → (j , e) ∈ ws → cellOff wC j < cellW lay-null (wsz (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G))))
        m-nil   : ∀ j nv h → VV (θ′ , h , al₀) (ansOf (mmu j (minl mone) , nv)) (treeW θ (mmu j (minl mone)) ∷ [])
        m-node  : ∀ {i pv wp} (vvp : VV (θ , hp₀ , al₀) pv wp) (at : At hp₀ (place θ i) 0 (ordW wp)) nv (h : Heap)
                → (∀ k → h (cellLoc (place θ i) k) ≡ NodeAt.WS.wrH vvp at nv hp₀ (NodeAt.WS.wrs vvp at nv (m-ok vvp at nv)) (cellLoc (place θ i) k))
                → All (λ kv → VV (θ′ , h , al₀) (ansOf kv) (treeW θ (proj₁ kv) ∷ [])) (kidsN pv nv)
                → VV (θ′ , h , al₀) (ansOf (mmu i (minr pv) , nv)) (treeW θ (mmu i (minr pv)) ∷ [])
        m-cells : ∀ vn j → 1 ≤ cnt (ansOf vn) j → 1 ≤ θ′ j → θ′ j ∈ map θ (cs (proj₁ vn))
