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
open import Once.LinCore.Core.Syntax fmt using (LTy; LF∙)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mmu; minr; serial)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; VCode; vst; _⨾_; module Step; module Machine)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW; ordW)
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
import Once.LinCore.VCode.Arm.Monoid.Loop

module CO {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; cellLoc; cellPtr; At)
  open VRelW {FS} U wordOf using (VV; LiveB; place)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepsS; Susp)
  open Once.LinCore.VCode.Machine.AddrCell.AC fmt ans bw {FS} U ncty wordOf ldConst fr P using (addrPtr)
  open Once.LinCore.VCode.Arm.Recursion.Push.PP fmt ans bw {FS} U ncty wordOf ldConst fr P using (Stk)
  open Once.LinCore.VCode.Arm.TreeWrite.CopyAlloc.CA fmt ans bw {FS} U ncty wordOf ldConst fr P using (bumpN)
  open Once.LinCore.VCode.Sim.FreeKeepsWords.F fmt ans bw {FS} U wordOf using (Frm; Off; vv-frame)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; tr-0)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (Kept; kept-refl)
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
    nodeB = seqI is (wts waitL qs)

    d≢acc : ¬ d ≡ acc
    d≢acc q = Data.Nat.Properties.m≢1+n+m (4 + x) {0} (sym q)
    x≢d : ¬ x ≡ d
    x≢d = Data.Nat.Properties.m≢1+n+m x {4}

    open Once.LinCore.VCode.Arm.TreeWrite.CopySteps.CS fmt ans bw {FS} U ncty wordOf ldConst fr P using (module Blocks)
    module BK = Blocks frm bl st x acc d wC endL takeL nodeL nodeB d≢acc x≢d
    module TK = Once.LinCore.VCode.Arm.TreeWrite.HoleTake.HT.Take fmt ans bw {FS} U ncty wordOf ldConst fr P frm bl st x d endL takeL visitC
    open BK using (headC; popT; Hole)

    popC : VCode ℕ
    popC = vst d 0 x ⨾ popT

    module At {B : LTy} (φ : Id → ℕ) (ansOf : MV T × ℕ → MV B) (Good : MV T × ℕ → Set) (alF : AllocState {FS})
              (Mn : CMeaning φ ansOf Good alF) (csK : ∀ pv nv → csL fG pv ≡ css (SM.LayerSem.kidsN LS pv nv))
              (M : ℕ → Bool) (N₀ NF : ℕ) where
      open CMeaning Mn
      open Range φ

      -- the answer at a heap
      AnsV : Heap → MV T × ℕ → Set
      AnsV h vn = VV (φ , h , alF) (ansOf vn) (ansW φ vn ∷ [])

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

      -- the walked node's fields already in registers (`have`), its words
      HaveAt : ∀ {i} {pv : MV (LF∙ G T)} {wp} → VV (θ , hp₀ , al₀) pv wp → At hp₀ (place θ i) 0 (ordW wp) → ℕ → Env → Set
      HaveAt {i} vvp at nv e = ∀ {k} → k ∈ have → e (TreeNames.flds x + k) ≡ just (NodeAt.ND.H vvp at nv (place θ i) k)

      -- ★ the visit's run, from block 1's code: a node on to the head (kept) or to the pop, the null in `x` (cut); the
      -- heap, the stack's words and the hole's address as they were, the fields it read in registers (the map's none:
      -- its visit the head)
      record VOutAt {i} {pv : MV (LF∙ G T)} {wp} (vvp : VV (θ , hp₀ , al₀) pv wp) (at : At hp₀ (place θ i) 0 (ordW wp)) (nv : ℕ)
                    (e₀ : Env) (m : Mem) (cd kC cC : VCode ℕ) : Set where
        field
          N    : ℕ
          e′   : Env
          m′   : Mem
          run  : stepsS P N (vstate frm bl cd e₀ m st) ≡ vstate frm bl (if keep i pv nv then kC else cC) e′ m′ st
          dE   : e′ d ≡ e₀ d
          xE   : e′ x ≡ just (ansW θ (mmu i (minr pv) , nv))
          fa   : HaveAt vvp at nv e′
          kept : Kept m m′
          stk  : ∀ f j → LocState.stackMem (Mem.loc m′) f j ≡ LocState.stackMem (Mem.loc m) f j
          tr   : Tr N (vstate frm bl cd e₀ m st)

      VOut : ∀ {i} {pv : MV (LF∙ G T)} {wp} (vvp : VV (θ , hp₀ , al₀) pv wp) (at : At hp₀ (place θ i) 0 (ordW wp)) (nv : ℕ) (e₀ : Env) (m : Mem) → Set
      VOut vvp at nv e₀ m = VOutAt vvp at nv e₀ m visitC headC popC

      -- (a node's run from `cd`, on to `kC` kept, to `cC` cut: a visit's, the root's test's)
      VRunAt : (cd kC cC : VCode ℕ) → Set
      VRunAt cd kC cC = ∀ i (pv : MV (LF∙ G T)) nv {wp} (vvp : VV (θ , hp₀ , al₀) pv wp) (at : At hp₀ (place θ i) 0 (ordW wp))
           → Good (mmu i (minr pv) , nv) → ∀ (e₀ : Env) m
           → e₀ x ≡ just (cellPtr (place θ i)) → (∀ k → hpOf m (cellLoc (place θ i) k) ≡ hp₀ (cellLoc (place θ i) k))
           → LocState.halted (Mem.loc m) ≡ false → VOutAt vvp at nv e₀ m cd kC cC

      VRun : Set
      VRun = VRunAt visitC headC popC

      -- (no field in registers)
      have-0 : ∀ {i} {pv : MV (LF∙ G T)} {wp} (vvp : VV (θ , hp₀ , al₀) pv wp) (at : At hp₀ (place θ i) 0 (ordW wp)) nv e → have ≡ [] → HaveAt vvp at nv e
      have-0 vvp at nv e h0 {k} km = ⊥-elim′ (subst (k ∈_) h0 km)
        where
          ⊥-elim′ : ∀ {A : Set} → k ∈ [] → A
          ⊥-elim′ ()

      -- (every node kept: a run from its kept target none; the visit the head, the lent map's root)
      vrun-0 : (∀ i pv nv → keep i pv nv ≡ true) → ∀ cd cC → have ≡ [] → VRunAt cd cd cC
      vrun-0 aK cd cC h0 i pv nv vvp at gd e₀ m ex ag hm = record
        { N = 0 ; e′ = e₀ ; m′ = m
        ; run = cong (λ c → vstate frm bl c e₀ m st) (cong (λ b → if b then cd else cC) (sym (aK i pv nv)))
        ; dE = refl ; xE = trans ex (cong just (sym (ansW-keep θ (aK i pv nv)))) ; fa = have-0 vvp at nv e₀ h0
        ; kept = kept-refl m hm ; stk = λ _ _ → refl ; tr = tr-0 }

      vrun-head : (∀ i pv nv → keep i pv nv ≡ true) → visitC ≡ headC → have ≡ [] → VRun
      vrun-head aK vh h0 = subst (λ c → VRunAt c headC popC) (sym vh) (vrun-0 aK headC popC h0)

      -- ★ a tree's run, from the branch on it, its hole in `h`
      RT : ℕ → Set
      RT f = ∀ (vn : MV T × ℕ) → sz (proj₁ vn) ≤ f → TV θ hp₀ al₀ vn → Good vn → ∀ (a : AllocState {FS}) K
           → AOT φ (AllocState.next-heap-ref a) vn K → N₀ ≤ AllocState.next-heap-ref a → AllocState.next-heap-ref a + K ≤ NF
           → ∀ (e₀ : Env) m rs i k → Hole a M i k → N₀ ≤ serial i → e₀ d ≡ just (addrPtr i k) → e₀ x ≡ just (treeW θ (proj₁ vn))
           → Agr m → Stk a M rs m
           → Out (if isNil (proj₁ vn) then popC else visitC) e₀ m a rs (cellLoc i k ∷ []) K
                 (λ h → (h (cellLoc i k) ≡ just (ansW φ vn)) × AnsV h vn)

      -- ★ the pending trees' runs, from the pop
      RL : ℕ → List Pend → Set
      RL f L = ∀ (a : AllocState {FS}) rs → szs (map proj₁ L) ≤ f → All (λ pd → TV θ hp₀ al₀ (proj₁ pd)) L → All (λ pd → Good (proj₁ pd)) L
             → All (λ pd → Nd (proj₁ pd)) L → ∀ K → AOL φ (AllocState.next-heap-ref a) (map proj₁ L) K
             → N₀ ≤ AllocState.next-heap-ref a → AllocState.next-heap-ref a + K ≤ NF
             → Unique (map proj₂ L) → ∀ (e₀ : Env) m → All (HoleIt a m) L → Agr m → Stk a M (stkH L ++ rs) m
             → Out popT e₀ m a rs (map proj₂ L) K
                   (λ h → All (λ pd → (h (proj₂ pd) ≡ just (ansW φ (proj₁ pd)))) L × All (λ pd → AnsV h (proj₁ pd)) L)

      -- (a frame over blocks a run did not write)
      frmF : ∀ {h h′ : Heap} (L : List ℕ) → (∀ hl → ¬ ref-of {FS} hl ∈ L → h′ hl ≡ h hl) → Frm h h′ alF alF L
      frmF L q = record { h-miss = λ hl na → q hl (Data.List.Relation.Unary.All.Properties.All¬⇒¬Any na)
                        ; a-size = λ _ → refl ; a-next = refl ; a-free = λ _ _ → refl }

      -- ★ an answer's cells are its run's blocks, so a run writing none of them keeps it
      ans-frame : ∀ {Nv vn K h h′} → AOT φ Nv vn K → Good vn → (L : List ℕ) → (∀ {b} → b ∈ rng Nv K → ¬ b ∈ L)
                → (∀ hl → ¬ ref-of {FS} hl ∈ L → h′ hl ≡ h hl) → AnsV h vn → AnsV h′ vn
      ans-frame {Nv} {vn} A gd L dj q av = vv-frame {φ} (frmF L q) of av
        where
          of : Off φ (ansOf vn) L
          of j c1 t1 = Data.List.Relation.Unary.All.tabulate (λ {b} bm eq → dj (ao-rng A (mc-cells vn gd j c1 t1)) (subst (_∈ L) (sym eq) bm))
