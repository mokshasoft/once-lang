-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.CopyOut — plan 0.159, the other tree walks, map B35: ★ WHAT THE LENT COPY'S RUNS
-- GIVE. A run ends at the pop (`popT`) with the heap as it was but at its holes and its fresh blocks (`Out.off`), the
-- allocator bumped once a node (`Out.stk`). A tree's run (`RT`), from the branch on it with its hole in `h`: the hole
-- the tree's copy, the copy the tree's answer; the pending trees' runs (`RL`), from the pop: each hole its tree's copy.
-- The copies' blocks are the run's (`CopySetup.Range.ao-rng`), so an answer is kept by the runs after it (`ans-frame`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _<_)
import Data.Nat
import Data.Nat.Properties
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.List using (List; []; _∷_; _++_; length; map)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
import Data.List.Relation.Unary.All.Properties
import Data.List.Membership.Propositional.Properties
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe.Base using (Maybe; just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Codegen.AllocExpandRen using (ref-of)
open import Once.Memory.HeapAddress using (HeapLocation)
open import Data.List.Membership.Propositional using (_∈_)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState; AllocState; module AllocState)

module Once.LinCore.VCode.Arm.TreeWrite.CopyOut (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (LTy)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; serial)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; VCode; vst; _⨾_; module Step; module Machine)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.VCode.Arm.TreeWalk.SumSem fmt ans bw using (module SM)
open import Once.LinCore.VCode.Arm.Recursion.Slots fmt ans bw using (module SlotsOf)
open import Once.LinCore.VCode.Arm.TreeWalk.Visited fmt ans bw using (module TCs)
open import Once.LinCore.VCode.Arm.TreeWrite.CopyAlloc fmt ans bw using (rng)
open import Once.LinCore.VCode.Arm.TreeWrite.CopySetup fmt ans bw using (module CSU)
import Once.LinCore.VCode.Machine.AddrCell
import Once.LinCore.VCode.Arm.Recursion.Push
import Once.LinCore.VCode.Arm.TreeWalk.Pushes
import Once.LinCore.VCode.Arm.TreeWalk.NodeFacts
import Once.LinCore.VCode.Arm.TreeWrite.PushFacts
import Once.LinCore.VCode.Arm.TreeWrite.CopyAlloc
import Once.LinCore.VCode.Arm.TreeWrite.CopyWaits
import Once.LinCore.VCode.Arm.TreeWrite.HoleWaits
import Once.LinCore.VCode.Arm.TreeWrite.CopySteps
import Once.LinCore.VCode.Arm.TreeWrite.HoleTake
import Once.LinCore.VCode.Sim.FreeKeepsWords
import Once.LinCore.VCode.Trace.Residue

module CO {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; cellLoc)
  open VRelW {FS} U wordOf using (VV; LiveB)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepsS; Susp)
  open Once.LinCore.VCode.Machine.AddrCell.AC fmt ans bw {FS} U ncty wordOf ldConst fr P using (addrPtr)
  open Once.LinCore.VCode.Arm.Recursion.Push.PP fmt ans bw {FS} U ncty wordOf ldConst fr P using (Stk)
  open Once.LinCore.VCode.Arm.TreeWrite.CopyAlloc.CA fmt ans bw {FS} U ncty wordOf ldConst fr P using (bumpN)
  open Once.LinCore.VCode.Sim.FreeKeepsWords.F fmt ans bw {FS} U wordOf using (Frm; Off; vv-frame)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr)
  open CSU {FS} U ncty wordOf ldConst fr P using (CCode; CSetup; stepOf; module Loop)
  open Lowering U ncty using (seqI; module TreeNames)

  module Run {C : CCode} {frm : ℕ} {bl : List (VBlock ℕ)} {st : List Susp} (S : CSetup C frm bl st)
             (θ : Id → ℕ) (hp₀ : HeapLocation → Maybe W) (al₀ : AllocState {FS}) where
    open CCode C
    open CSetup S
    open Loop S θ hp₀ al₀
    open SM fG using (sz; szs)
    open SlotsOf {G} using (T)
    open TCs fG using (cs; csL; css)
    open Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (treeW; isNil)
    open Once.LinCore.VCode.Arm.TreeWalk.NodeFacts.NF fmt ans bw {FS} U ncty wordOf ldConst fr P fG LS using (TV)
    open Once.LinCore.VCode.Arm.TreeWrite.PushFacts.PF fmt ans bw {FS} U ncty wordOf ldConst fr P fG using (Nd)
    open Once.LinCore.VCode.Arm.TreeWrite.HoleWaits.HW fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (Heap; hpOf; Pend; stkH)
    open Once.LinCore.VCode.Arm.TreeWrite.CopyWaits.CW fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (module Wait)
    open TreeNames x using (t; acc; d; flds)
    open Wait frm bl st x acc t wC (stepOf C) src using (wts)

    nodeB : VCode ℕ
    nodeB = seqI is (wts 3 qs)

    d≢acc : ¬ d ≡ acc
    d≢acc q = Data.Nat.Properties.m≢1+n+m (4 + x) {0} (sym q)
    x≢d : ¬ x ≡ d
    x≢d = Data.Nat.Properties.m≢1+n+m x {4}

    open Once.LinCore.VCode.Arm.TreeWrite.CopySteps.CS fmt ans bw {FS} U ncty wordOf ldConst fr P using (module Blocks)
    module BK = Blocks frm bl st x acc d wC endL takeL nodeB d≢acc x≢d
    module TK = Once.LinCore.VCode.Arm.TreeWrite.HoleTake.HT.Take fmt ans bw {FS} U ncty wordOf ldConst fr P frm bl st x d endL takeL BK.headC
    open BK using (headC; popT; Hole)

    popC : VCode ℕ
    popC = vst d 0 x ⨾ popT

    module At {B : LTy} (φ : Id → ℕ) (ansOf : MV T × ℕ → MV B) (Good : MV T × ℕ → Set) (alF : AllocState {FS})
              (Mn : CMeaning φ ansOf Good alF) (csK : ∀ pv nv → csL fG pv ≡ css (SM.LayerSem.kidsN LS pv nv))
              (M : ℕ → Bool) (N₀ NF : ℕ) where
      open CMeaning Mn
      open Range csK φ

      -- the answer at a heap
      AnsV : Heap → MV T × ℕ → Set
      AnsV h vn = VV (φ , h , alF) (ansOf vn) (treeW φ (proj₁ vn) ∷ [])

      -- the walked tree read as the walk began (below the fresh blocks)
      Agr : Mem → Set
      Agr m = ∀ hl → ref-of {FS} hl Data.Nat.< N₀ → hpOf m hl ≡ hp₀ hl

      -- ★ a pending hole: a field of a cell met before, holding its walked tree
      record HoleIt (a : AllocState {FS}) (m : Mem) (pd : Pend) : Set where
        field
          hi  : Id
          hk  : ℕ
          he  : proj₂ pd ≡ cellLoc hi hk
          hl  : Hole a M hi hk
          lo  : N₀ ≤ serial hi
          hc  : hpOf m (proj₂ pd) ≡ just (treeW θ (proj₁ (proj₁ pd)))

      -- ★ what a run from a block to the pop gives: the heap as it was but at the holes `Hs` and the `k` fresh blocks
      record Out (cd : VCode ℕ) (e₀ : Env) (m : Mem) (a : AllocState {FS}) (rs : List W) (Hs : List HeapLocation) (k : ℕ)
                 (Q : Heap → Set) : Set where
        field
          N   : ℕ
          e′  : Env
          m′  : Mem
          run : stepsS P N (vstate frm bl cd e₀ m st) ≡ vstate frm bl popT e′ m′ st
          off : ∀ hl → ¬ hl ∈ Hs → ¬ ref-of {FS} hl ∈ rng (AllocState.next-heap-ref a) k → hpOf m′ hl ≡ hpOf m hl
          got : Q (hpOf m′)
          stk : Stk (bumpN wC k a) M rs m′
          log : LocState.ev-log (Mem.loc m′) ≡ LocState.ev-log (Mem.loc m)
          tr  : Tr N (vstate frm bl cd e₀ m st)

      -- ★ a tree's run, from the branch on it, its hole in `h`
      RT : ℕ → Set
      RT f = ∀ (vn : MV T × ℕ) → sz (proj₁ vn) ≤ f → TV θ hp₀ al₀ vn → Good vn → ∀ (a : AllocState {FS})
           → AOT φ (AllocState.next-heap-ref a) vn → N₀ ≤ AllocState.next-heap-ref a → AllocState.next-heap-ref a + sz (proj₁ vn) ≤ NF
           → ∀ (e₀ : Env) m rs i k → Hole a M i k → N₀ ≤ serial i → e₀ d ≡ just (addrPtr i k) → e₀ x ≡ just (treeW θ (proj₁ vn))
           → Agr m → Stk a M rs m
           → Out (if isNil (proj₁ vn) then popC else headC) e₀ m a rs (cellLoc i k ∷ []) (sz (proj₁ vn))
                 (λ h → (h (cellLoc i k) ≡ just (treeW φ (proj₁ vn))) × AnsV h vn)

      -- ★ the pending trees' runs, from the pop
      RL : ℕ → List Pend → Set
      RL f L = ∀ (a : AllocState {FS}) rs → szs (map proj₁ L) ≤ f → All (λ pd → TV θ hp₀ al₀ (proj₁ pd)) L → All (λ pd → Good (proj₁ pd)) L
             → All (λ pd → Nd (proj₁ pd)) L → AOL φ (AllocState.next-heap-ref a) (map proj₁ L)
             → N₀ ≤ AllocState.next-heap-ref a → AllocState.next-heap-ref a + szs (map proj₁ L) ≤ NF
             → Unique (map proj₂ L) → ∀ (e₀ : Env) m → All (HoleIt a m) L → Agr m → Stk a M (stkH L ++ rs) m
             → Out popT e₀ m a rs (map proj₂ L) (szs (map proj₁ L))
                   (λ h → All (λ pd → (h (proj₂ pd) ≡ just (treeW φ (proj₁ (proj₁ pd))))) L × All (λ pd → AnsV h (proj₁ pd)) L)

      -- (a frame over blocks a run did not write)
      frmF : ∀ {h h′ : Heap} (L : List ℕ) → (∀ hl → ¬ ref-of {FS} hl ∈ L → h′ hl ≡ h hl) → Frm h h′ alF alF L
      frmF L q = record { h-miss = λ hl na → q hl (Data.List.Relation.Unary.All.Properties.All¬⇒¬Any na)
                        ; a-size = λ _ → refl ; a-next = refl ; a-free = λ _ _ → refl }

      -- ★ an answer's cells are its run's blocks, so a run writing none of them keeps it
      ans-frame : ∀ {Nv vn h h′} → AOT φ Nv vn → Good vn → (L : List ℕ) → (∀ {b} → b ∈ rng Nv (sz (proj₁ vn)) → ¬ b ∈ L)
                → (∀ hl → ¬ ref-of {FS} hl ∈ L → h′ hl ≡ h hl) → AnsV h vn → AnsV h′ vn
      ans-frame {Nv} {vn} A gd L dj q av = vv-frame {φ} (frmF L q) of av
        where
          of : Off φ (ansOf vn) L
          of j c1 t1 = Data.List.Relation.Unary.All.tabulate (λ {b} bm eq → dj (inR (mc-cells vn gd j c1 t1)) (subst (_∈ L) (sym eq) bm))
            where
              inR : φ j ∈ map φ (cs (proj₁ vn)) → φ j ∈ rng Nv (sz (proj₁ vn))
              inR m = let (j′ , jm , e) = Data.List.Membership.Propositional.Properties.∈-map⁻ φ m in subst (_∈ rng Nv (sz (proj₁ vn))) (sym e) (ao-rng A jm)
