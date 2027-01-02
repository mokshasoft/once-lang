-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.PruneCutCase — plan 0.159, the other tree walks, prune B P3c: ★★ A CUT NODE'S RUN,
-- from its test to the pop. The test on to the cut block (`PruneBody.PB.Run.TK.test-cut`), the cut (`PruneCut.PCt.Cut.
-- cut-run`: a null into the hole), the cut tree freed in line (`PruneFree.PF.At.Run.free-at`, at the heap and the marks
-- the cut finds: the tree's facts carried there by `FrameAt.FA.vv-at`, its cells `cutCells`), the jump to the pop. The
-- hole then holds null, the answer's word (`PMeaning.w-cut`); the answer a nil at any heap (`m-cut`). The heap moves
-- only at the hole and the tree's blocks, the marks only at those blocks (`Freed`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _<_; _⊔_; s≤s; z≤n)
import Data.Nat
import Data.Nat.Properties
import Data.Empty
import Data.Unit.Base
open import Data.Bool.Base using (Bool; true; false; if_then_else_; not)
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
open import Once.Memory.HeapAddress using (HeapLocation; module HeapLocation)
open import Data.List.Membership.Propositional using (_∈_)
open import Once.CCC.Machine.SMCore using (StoredValue; SV-Tag; AbstractInstr; LocState; module LocState; AllocState; module AllocState; module MemOps)

module Once.LinCore.VCode.Arm.TreeWrite.PruneCutCase (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (LTy; LF∙; μt; Kone; _⊕f_)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; serial; mmu; minl; minr; mone; wsz)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; VCode; jmp; module Step; module Machine)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW; ordW)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; cellW; lay-null; nullTag)
open import Once.LinCore.VCode.Arm.TreeWalk.SumSem fmt ans bw using (module SM)
open import Once.LinCore.VCode.Arm.Recursion.Slots fmt ans bw using (module SlotsOf)
open import Once.LinCore.VCode.Arm.TreeWalk.Visited fmt ans bw using (module TCs; module KC)
open import Once.LinCore.VCode.Arm.TreeWrite.CopyStatic fmt ans bw using (kids-in)
open import Once.LinCore.VCode.Arm.TreeWrite.LoopSetup fmt ans bw using (module LM)
open import Once.LinCore.VCode.Arm.TreeWrite.MapSem fmt ans bw using (noAns)
import Once.LinCore.VCode.Arm.Recursion.Push
import Once.LinCore.VCode.Arm.Recursion.Cells
import Once.LinCore.VCode.Arm.Recursion.KidCells
import Once.LinCore.VCode.Arm.TreeWalk.ChainFree
import Once.LinCore.VCode.Arm.TreeWalk.Pushes
import Once.LinCore.VCode.Arm.TreeWalk.NodeFacts
import Once.LinCore.VCode.Arm.TreeWalk.NodeOwn
import Once.LinCore.VCode.Arm.TreeWalk.Steps
import Once.LinCore.VCode.Arm.TreeWalk.PruneFree
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Arm.TreeWrite.HoleWaits
import Once.LinCore.VCode.Arm.TreeWrite.CopyAlloc
import Once.LinCore.VCode.Arm.TreeWrite.PruneSetup
import Once.LinCore.VCode.Arm.TreeWrite.PruneMean
import Once.LinCore.VCode.Arm.TreeWrite.PruneBody
import Once.LinCore.VCode.Arm.TreeWrite.PruneCut
import Once.LinCore.VCode.Machine.AddrCell
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Sim.FrameAt
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Trace.Residue
import Once.LinCore.Events.Semantics

private
  module MP = Data.List.Membership.Propositional.Properties using (∈-map⁺)

  -- (the other side)
  other : ∀ {a b : Bool} → ¬ a ≡ b → a ≡ not b
  other {false} {false} ne = Data.Empty.⊥-elim (ne refl)
  other {false} {true}  ne = refl
  other {true}  {false} ne = refl
  other {true}  {true}  ne = Data.Empty.⊥-elim (ne refl)

module PC {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; cellLoc; cellPtr; At)
  open VRelW {FS} U wordOf using (VV; place; LiveB; vcons)
  open MemOps {FS} using (writeHeapMem)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; set)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepS; stepsS; Susp)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-hit; set-miss)
  open Once.LinCore.VCode.Arm.Recursion.Push.PP fmt ans bw {FS} U ncty wordOf ldConst fr P using (Stk; module Stk; enterN)
  open Once.LinCore.VCode.Arm.TreeWalk.Steps.TS fmt ans bw {FS} U ncty wordOf ldConst fr P using (stk-same)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (Kept; module Kept; Freed; module Freed; Cells; jmp-step; step+; serials)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; tr-step)
  open Once.LinCore.VCode.Machine.AddrCell.AC fmt ans bw {FS} U ncty wordOf ldConst fr P using (addrPtr)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (wh-hit; wh-miss)
  open Once.LinCore.VCode.Arm.TreeWalk.NodeOwn.NO fmt ans bw {FS} U ncty wordOf ldConst fr P using (size-enterN)
  open Once.LinCore.VCode.Arm.TreeWrite.CopyAlloc.CA fmt ans bw {FS} U ncty wordOf ldConst fr P using (next-enterN)
  open Once.LinCore.VCode.Sim.FrameAt.FA fmt ans bw {FS} U wordOf using (FrmAt; vv-at)
  open Lowering U ncty using (readsF; cellOff; module TreeNames; module TreeWrite)
  open LM {FS} U ncty wordOf ldConst fr P using (Code; module Loop)
  open Once.LinCore.VCode.Arm.TreeWrite.PruneSetup.PS fmt ans bw {FS} U ncty wordOf ldConst fr P using (PSetup)

  module Run (C : Code) (frm : ℕ) (bl : List (VBlock ℕ)) (st : List Susp) (S : PSetup C frm bl st)
             (θ : Id → ℕ) (hp₀ : HeapLocation → Maybe W) (al₀ : AllocState {FS}) where
    open Code C
    open PSetup S
    open Loop C frm bl st θ hp₀ al₀ using (hpOf; Agr; module NodeAt)
    open SlotsOf {G} using (T)
    open SM.LayerSem LS using (kidsN; syms)
    open TCs fG using (cs; csL; css)
    open TreeNames x using (t; l; r; flds)
    open TreeWrite x wC p qs fs using (h)
    open Once.LinCore.VCode.Arm.TreeWrite.HoleWaits.HW fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (Heap)
    open Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (treeW)
    open Once.LinCore.VCode.Arm.TreeWalk.NodeFacts.NF fmt ans bw {FS} U ncty wordOf ldConst fr P fG LS using (TV)
    open Once.LinCore.VCode.Arm.TreeWalk.Steps.TS fmt ans bw {FS} U ncty wordOf ldConst fr P using (steps-∘)
    open Once.LinCore.VCode.Arm.Recursion.Cells.TC fmt ans bw {FS} U ncty wordOf ldConst fr P fG using (tids; vv-tlive)
    module BR = Once.LinCore.VCode.Arm.TreeWrite.PruneBody.PB.Run fmt ans bw {FS} U ncty wordOf ldConst fr P C frm bl st S θ hp₀ al₀ using (KT; cutB; tr-∘; xlt; module KT; module OR; module TK)
    open BR using (KT; module KT; module TK; module OR; cutB; tr-∘)
    open OR using (popC; testC)
    module FA′ = Once.LinCore.VCode.Arm.TreeWalk.PruneFree.PF.At fmt ans bw {FS} U ncty wordOf ldConst fr P
                   fG x wC p qs kE nE wlen offP frm bl st freeL popL f0 f1 f2 f3 using (startC; module Run)
    module CC = Once.LinCore.VCode.Arm.TreeWrite.PruneCut.PCt.Cut fmt ans bw {FS} U ncty wordOf ldConst fr P frm bl st t h freeL FA′.startC
                  (λ e → Data.Nat.Properties.<-irrefl (sym e) (Data.Nat.Properties.+-monoˡ-< x (s≤s (s≤s (s≤s (s≤s z≤n)))))) using (COut; cut-run; cutC; module COut)

    null : W
    null = SV-Tag nullTag

    -- (the cut block, as the body names it and as the cut's run does)
    cutE : cutB ≡ CC.cutC
    cutE = refl

    hlt : h < flds
    hlt = s≤s (Data.Nat.Properties.≤-refl {5 + x})

    -- (a cell's width is the code's)
    wC≥1 : 1 ≤ wC
    wC≥1 = Data.Nat.Properties.≤-trans (s≤s z≤n) (subst (p <_) nE (proj₂ (kids-in G 0 (subst (p ∈_) kE (here refl)))))

    cwE : cellW lay-null (wsz (LF∙ (Kone ⊕f G) T)) ≡ wC
    cwE = trans (cong (1 ⊔_) wlen) (Data.Nat.Properties.m≤n⇒m⊔n≡n wC≥1)

    -- ★ A WHOLE TREE FREED IN LINE, from the free's first block to the pop: at a memory where the tree's blocks are as
    -- the walk began and unmarked, its word in `x` (a cut node's, after its null; the root's cut, after `m`'s)
    module FreeAt (a₀ : AllocState {FS}) (size : ∀ y → AllocState.block-size a₀ y ≡ AllocState.block-size al₀ y)
                  (nxt : AllocState.next-heap-ref a₀ ≡ AllocState.next-heap-ref al₀) where
      record FreeIn : Set where
        field
          i   : Id
          pv  : MV (LF∙ G T)
          nv  : ℕ
          wp  : List W
          vvp : VV (θ , hp₀ , al₀) pv wp
          at  : At hp₀ (place θ i) 0 (ordW wp)
          lb  : LiveB al₀ (θ i) (cellW lay-null (wsz (LF∙ (Kone ⊕f G) T)))
          U0  : Unique (map θ (cs (mmu i (minr pv))))
          M   : ℕ → Bool
          mf  : All (λ b → M b ≡ false) (map θ (cs (mmu i (minr pv))))
          rs  : List W
          e₂  : Env
          m₂  : Mem
          al₂ : Mem.alloc m₂ ≡ record (enterN (length rs) a₀) { freed = M }
          h₂-tree : ∀ hl → ref-of {FS} hl ∈ map θ (cs (mmu i (minr pv))) → hpOf m₂ hl ≡ hp₀ hl
          ex₂ : e₂ x ≡ just (treeW θ (mmu i (minr pv)))
          St₂ : Stk a₀ M rs m₂

      module Free (I : FreeIn) where
        open FreeIn I
        v : MV T
        v = mmu i (minr pv)
        tv : TV θ hp₀ al₀ (v , nv)
        tv = vcons vvp at lb
        h₂ : Heap
        h₂ = hpOf m₂
        -- (the tree's placed ids its nodes)
        inCs : ∀ j → 1 ≤ Once.LinCore.Events.Semantics.cnt fmt ans bw v j → 1 ≤ θ j → θ j ∈ map θ (cs v)
        inCs j c1 t1 = MP.∈-map⁺ θ (subst (j ∈_) (sym (Once.LinCore.VCode.Arm.TreeWalk.ChainFree.CF.cs-tids fmt ans bw {FS} U ncty wordOf ldConst fr P fG v))
                                     (Once.LinCore.VCode.Arm.Recursion.KidCells.KC.cnt-tids fmt ans bw {FS} U ncty wordOf ldConst fr P fG tv j c1 t1))
        tidsCs : ∀ {b} → b ∈ map θ (tids v) → b ∈ map θ (cs v)
        tidsCs {b} bm = subst (λ X → b ∈ map θ X) (sym (Once.LinCore.VCode.Arm.TreeWalk.ChainFree.CF.cs-tids fmt ans bw {FS} U ncty wordOf ldConst fr P fG v)) bm
        -- ★ the tree at the heap and the marks the free finds
        alc : AllocState {FS}
        alc = record al₀ { freed = M }
        tvc : TV θ h₂ alc (v , nv)
        tvc = vv-at (λ j c1 t1 → let bm = inCs j c1 t1 in record
                       { h-at = λ hl e → h₂-tree hl (subst (_∈ map θ (cs v)) (sym e) bm)
                       ; s-at = refl
                       ; f-at = λ _ → Data.List.Relation.Unary.All.lookup mf bm
                       ; n-at = λ z → z }) tv
        -- ★ its cells, live there
        live₀ : All (λ j → LiveB al₀ (θ j) (cellW lay-null (wsz (LF∙ (Kone ⊕f G) T)))) (tids v)
        live₀ = vv-tlive tv
        SM′ : serials (map (place θ) (tids v)) ≡ map θ (tids v)
        SM′ = Once.LinCore.VCode.Arm.TreeWalk.ChainFree.CF.ser-map fmt ans bw {FS} U ncty wordOf ldConst fr P θ (tids v)
        NX : AllocState.next-heap-ref (Mem.alloc m₂) ≡ AllocState.next-heap-ref al₀
        NX = trans (cong AllocState.next-heap-ref al₂) (trans (next-enterN (length rs) a₀) nxt)
        BS : ∀ y → AllocState.block-size (Mem.alloc m₂) y ≡ AllocState.block-size al₀ y
        BS y = trans (cong (λ a → AllocState.block-size a y) al₂) (trans (size-enterN {G} (length rs) a₀ y) (size y))
        FZ : ∀ y → AllocState.freed (Mem.alloc m₂) y ≡ M y
        FZ y = cong (λ a → AllocState.freed a y) al₂
        cutCells : Cells wC (Mem.alloc m₂) (map (place θ) (tids v))
        cutCells = record
          { c-live  = subst (All _) (sym SM′) (Data.List.Relation.Unary.All.Properties.map⁺
                        (Data.List.Relation.Unary.All.tabulate (λ {j} jm → let lv = Data.List.Relation.Unary.All.lookup live₀ jm in
                           trans (BS (θ j)) (trans (proj₁ (proj₂ lv)) cwE)
                         , trans (FZ (θ j)) (Data.List.Relation.Unary.All.lookup mf (tidsCs (MP.∈-map⁺ θ jm))))))
          ; c-pos   = wC≥1
          ; c-uniq  = subst Unique (sym SM′) (subst (λ X → Unique (map θ X)) (Once.LinCore.VCode.Arm.TreeWalk.ChainFree.CF.cs-tids fmt ans bw {FS} U ncty wordOf ldConst fr P fG v) U0)
          ; c-below = subst (All _) (sym SM′) (Data.List.Relation.Unary.All.Properties.map⁺
                        (Data.List.Relation.Unary.All.tabulate (λ {j} jm → subst (θ j <_) (sym NX) (proj₁ (proj₂ (proj₂ (Data.List.Relation.Unary.All.lookup live₀ jm)))))))
          }
        -- (a block apart from the tree's, as the free reads it)
        apartT : ∀ (y : ℕ) → ¬ y ∈ map θ (cs v) → All (λ b → ¬ y ≡ b) (serials (map (place θ) (tids v)))
        apartT y ny = subst (All _) (sym SM′) (Data.List.Relation.Unary.All.tabulate (λ {b} bm e → ny (tidsCs (subst (_∈ map θ (tids v)) (sym e) bm))))

        -- ★ the free, in line, then the jump to the pop
        module FR = FA′.Run θ h₂ alc a₀ M (λ y e → e) size (λ pv′ nv′ → KC.csL-kids fG noAns (λ _ _ n → n) mone fG pv′ nv′) e₂ (treeW θ v) using (FOut; free-at; module FOut)
        opaque
          FO : FR.FOut rs m₂ v
          FO = FR.free-at i pv nv tvc m₂ rs ex₂ refl (λ _ → refl) St₂ cutCells
        m₃ : Mem
        m₃ = FR.FOut.m′ FO
        e₃ : Env
        e₃ = FR.FOut.e′ FO
        fd : Freed m₂ m₃ (map (place θ) (tids v))
        fd = FR.FOut.fd FO
        keep₃ : ∀ y → ¬ y ≡ x → ¬ y ≡ l → ¬ y ≡ r → e₃ y ≡ e₂ y
        keep₃ = FR.FOut.keep FO
        stk₃ : Stk a₀ (Freed.f-M fd) rs m₃
        stk₃ = FR.FOut.stk FO
        J : stepS P (vstate frm bl (jmp popL []) e₃ m₃ st) ≡ vstate frm bl popC e₃ m₃ st
        J = jmp-step frm bl st popL [] e₃ m₃ bp refl (Freed.f-hlt fd)
        σ₂ σ₃ σ₄ : VState
        σ₂ = vstate frm bl FA′.startC e₂ m₂ st
        σ₃ = vstate frm bl (jmp popL []) e₃ m₃ st
        σ₄ = vstate frm bl popC e₃ m₃ st
        T1 : Tr 1 σ₃
        T1 = tr-step (λ _ → Data.Unit.Base.tt) (subst (Tr 0) (sym J) (λ _ ()))
        NF : ℕ
        NF = FR.FOut.N FO + 1
        RUNF : stepsS P NF σ₂ ≡ σ₄
        RUNF = steps-∘ (FR.FOut.N FO) 1 σ₂ σ₃ σ₄ (FR.FOut.run FO) (step+ 0 σ₃ σ₄ J refl)
        TRF : Tr NF σ₂
        TRF = tr-∘ (FR.FOut.N FO) 1 σ₂ σ₃ (FR.FOut.run FO) (FR.FOut.tr FO) T1

    module At (θ′ : Id → ℕ) {B : LTy} (ansOf : MV T × ℕ → MV B) (ansW : MV T × ℕ → W) (Good : MV T × ℕ → Set)
              (Mn : Once.LinCore.VCode.Arm.TreeWrite.PruneMean.PM.Mean.PMeaning fmt ans bw {FS} U ncty wordOf ldConst fr P
                      C frm bl st θ hp₀ al₀ tst inr θ′ ansOf ansW Good)
              (a₀ : AllocState {FS}) (size : ∀ y → AllocState.block-size a₀ y ≡ AllocState.block-size al₀ y)
              (csK : ∀ pv nv → csL fG pv ≡ css (kidsN pv nv))
              (nxt : AllocState.next-heap-ref a₀ ≡ AllocState.next-heap-ref al₀) where
      open Once.LinCore.VCode.Arm.TreeWrite.PruneMean.PM.Mean.PMeaning Mn
      module OA = OR.At θ′ ansOf ansW Good Mn a₀ size csK using (AnsV; HoleI; Out; module HoleI)
      open OA using (AnsV; HoleI; module HoleI; Out)
      open FreeAt a₀ size nxt using (module Free)

      -- ★ a cut node at its hole
      record CutIn : Set where
        field
          i   : Id
          pv  : MV (LF∙ G T)
          nv  : ℕ
          wp  : List W
          vvp : VV (θ , hp₀ , al₀) pv wp
          at  : At hp₀ (place θ i) 0 (ordW wp)
          lb  : LiveB al₀ (θ i) (cellW lay-null (wsz (LF∙ (Kone ⊕f G) T)))
          gd  : Good (mmu i (minr pv) , nv)
          sdc : ¬ m-sd i pv nv gd ≡ inr
          e₀  : Env
          m   : Mem
          M   : ℕ → Bool
          rs  : List W
          hl₀ : HeapLocation
          U0  : Unique (map θ (cs (mmu i (minr pv))))
          hoff : All (λ b → ¬ ref-of {FS} hl₀ ≡ b) (map θ (cs (mmu i (minr pv))))
          ex  : e₀ x ≡ just (cellPtr (place θ i))
          Hh  : HoleI M m ((mmu i (minr pv) , nv) , hl₀)
          eh  : e₀ h ≡ just (addrPtr (HoleI.hi Hh) (HoleI.hk Hh))
          ag  : Agr (cs (mmu i (minr pv))) m
          mf  : All (λ b → M b ≡ false) (map θ (cs (mmu i (minr pv))))
          St  : Stk a₀ M rs m

      module Cut (I : CutIn) where
        open CutIn I
        vn : MV T × ℕ
        vn = mmu i (minr pv) , nv
        v : MV T
        v = mmu i (minr pv)
        ci : Id
        ci = place θ i
        module NA = NodeAt vvp at nv using (module ND)
        tv : TV θ hp₀ al₀ vn
        tv = vcons vvp at lb
        holeE : hl₀ ≡ cellLoc (HoleI.hi Hh) (HoleI.hk Hh)
        holeE = HoleI.he Hh
        -- (the hole is in no block of the tree)
        offH : ∀ {hl} → ref-of {FS} hl ∈ map θ (cs v) → ¬ cellLoc (HoleI.hi Hh) (HoleI.hk Hh) ≡ hl
        offH bm e = Data.List.Relation.Unary.All.lookup hoff bm (cong (ref-of {FS}) (trans holeE e))

        -- ★ the test, on to the cut block
        module TKI = TK ci NA.ND.H (syms pv nv) NA.ND.sym-ok using (test-cut)
        opaque
          T₁ : KT cutB e₀ m NA.ND.H
          T₁ = TKI.test-cut (m-tst i pv nv gd) (other sdc) e₀ m ex (λ ow → trans (ag _ (here refl)) (NA.ND.hO ow)) (Stk.hlt St)
        e₁ : Env
        e₁ = KT.e′ T₁
        m₁ : Mem
        m₁ = KT.m′ T₁
        heap₁ : ∀ hl → hpOf m₁ hl ≡ hpOf m hl
        heap₁ = Kept.k-heap (KT.kept T₁)
        St₁ : Stk a₀ M rs m₁
        St₁ = stk-same St (Kept.k-al (KT.kept T₁)) (KT.stk T₁) (Kept.k-hlt (KT.kept T₁))

        -- ★ the cut: a null into the hole
        opaque
          C₂ : CC.COut e₁ m₁ a₀ M rs (HoleI.hi Hh) (HoleI.hk Hh)
          C₂ = CC.cut-run f0 e₁ m₁ St₁ (HoleI.hi Hh) (HoleI.hk Hh) (trans (KT.keepE T₁ h hlt) eh)
                 (trans (cong (λ a → AllocState.freed a (serial (HoleI.hi Hh))) (Stk.al St₁)) (HoleI.fz Hh))
                 (subst (HoleI.hk Hh <_) (sym (trans (cong (λ a → AllocState.block-size a (serial (HoleI.hi Hh))) (Stk.al St₁))
                                                     (size-enterN {G} (length rs) a₀ (serial (HoleI.hi Hh))))) (HoleI.lt Hh))
        m₂ : Mem
        m₂ = CC.COut.m′ C₂
        e₂ : Env
        e₂ = set e₁ t null
        h₂ : Heap
        h₂ = hpOf m₂
        al₂ : Mem.alloc m₂ ≡ record (enterN (length rs) a₀) { freed = M }
        al₂ = trans (CC.COut.al C₂) (Stk.al St₁)
        -- the tree's blocks as the walk began
        h₂-tree : ∀ hl → ref-of {FS} hl ∈ map θ (cs v) → h₂ hl ≡ hp₀ hl
        h₂-tree hl bm = trans (CC.COut.heap C₂ hl) (trans (wh-miss (hpOf m₁) _ null hl (offH bm)) (trans (heap₁ hl) (ag hl bm)))

        -- ★ the tree freed in line
        module FF = Free (record
          { i = i ; pv = pv ; nv = nv ; wp = wp ; vvp = vvp ; at = at ; lb = lb ; U0 = U0 ; M = M ; mf = mf ; rs = rs
          ; e₂ = e₂ ; m₂ = m₂ ; al₂ = al₂ ; h₂-tree = h₂-tree
          ; ex₂ = trans (set-miss e₁ t null x (λ e → Data.Nat.Properties.<-irrefl e (Data.Nat.Properties.m<n+m x (Data.Nat.Properties.0<1+n {2}))))
                        (trans (KT.keepE T₁ x BR.xlt) ex)
          ; St₂ = CC.COut.stk C₂ }) using (FO; FZ; NF; RUNF; SM′; TRF; apartT; e₃; fd; m₃; tidsCs; module FR)
        open FF using (SM′; tidsCs; apartT; FZ; m₃; e₃; fd; NF; RUNF; TRF)

        -- ★ the result
        GOT : hpOf m₃ hl₀ ≡ just (ansW vn)
        GOT = trans (Freed.f-miss fd hl₀ (subst (All _) (sym SM′) (Data.List.Relation.Unary.All.tabulate (λ bm e → Data.List.Relation.Unary.All.lookup hoff (tidsCs bm) e))))
                (trans (CC.COut.heap C₂ hl₀)
                  (trans (subst (λ z → writeHeapMem (hpOf m₁) (cellLoc (HoleI.hi Hh) (HoleI.hk Hh)) null z ≡ just null) (sym holeE)
                                (wh-hit (hpOf m₁) (cellLoc (HoleI.hi Hh) (HoleI.hk Hh)) null))
                         (cong just (sym (w-cut i pv nv gd sdc)))))
        ANS : AnsV (hpOf m₃) (Freed.f-M fd) vn
        ANS = subst (λ w → VV (θ′ , hpOf m₃ , record al₀ { freed = Freed.f-M fd }) (ansOf vn) (w ∷ [])) (sym (w-cut i pv nv gd sdc))
                (m-cut i pv nv gd sdc (hpOf m₃) (record al₀ { freed = Freed.f-M fd }))
        σ₀ σ₁ σ₂ σ₃ σ₄ : VState
        σ₀ = vstate frm bl testC e₀ m st
        σ₁ = vstate frm bl CC.cutC e₁ m₁ st
        σ₂ = vstate frm bl FA′.startC e₂ m₂ st
        σ₃ = vstate frm bl (jmp popL []) e₃ m₃ st
        σ₄ = vstate frm bl popC e₃ m₃ st
        NS : ℕ
        NS = KT.N T₁ + (3 + NF)
        R1 : stepsS P (KT.N T₁) σ₀ ≡ σ₁
        R1 = subst (λ c → stepsS P (KT.N T₁) σ₀ ≡ vstate frm bl c e₁ m₁ st) cutE (KT.run T₁)
        R2 : stepsS P 3 σ₁ ≡ σ₂
        R2 = CC.COut.run C₂
        RUN : stepsS P NS σ₀ ≡ σ₄
        RUN = steps-∘ (KT.N T₁) (3 + NF) σ₀ σ₁ σ₄ R1 (steps-∘ 3 NF σ₁ σ₂ σ₄ R2 RUNF)
        TRR : Tr NS σ₀
        TRR = tr-∘ (KT.N T₁) (3 + NF) σ₀ σ₁ R1 (KT.tr T₁) (tr-∘ 3 NF σ₁ σ₂ R2 (CC.COut.tr C₂) TRF)
        KE : ∀ y → y < flds → ¬ y ≡ t → ¬ y ≡ x → ¬ y ≡ h → ¬ y ≡ l → ¬ y ≡ r → e₃ y ≡ e₀ y
        KE y lt nt nx nh nl nr = trans (FF.FR.FOut.keep FF.FO y nx nl nr) (trans (set-miss e₁ t null y nt) (KT.keepE T₁ y lt))
        OFF : ∀ hl → ¬ hl ∈ (hl₀ ∷ []) → ¬ ref-of {FS} hl ∈ map θ (cs v) → hpOf m₃ hl ≡ hpOf m hl
        OFF hl nh nr = trans (Freed.f-miss fd hl (apartT (ref-of {FS} hl) nr))
                         (trans (CC.COut.heap C₂ hl) (trans (wh-miss (hpOf m₁) _ null hl (λ e → nh (here (sym (trans holeE e))))) (heap₁ hl)))
        LOG : LocState.ev-log (Mem.loc m₃) ≡ LocState.ev-log (Mem.loc m)
        LOG = trans (Freed.f-log fd) (trans (CC.COut.log C₂) (Kept.k-log (KT.kept T₁)))
        res : Out testC e₀ m M rs (hl₀ ∷ []) (cs v) (λ hp M′ → (hp hl₀ ≡ just (ansW vn)) × AnsV hp M′ vn)
        res = record
          { N = NS ; e′ = e₃ ; m′ = m₃ ; run = RUN ; keepE = KE ; M′ = Freed.f-M fd
          ; mM = λ y ny → trans (Freed.f-M-miss fd y (apartT y ny)) (FZ y)
          ; off = OFF ; got = GOT , ANS ; stk = FF.FR.FOut.stk FF.FO ; log = LOG ; tr = TRR }
