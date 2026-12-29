-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson
------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Walk.TreeLoopLent — plan 0.159, FLATTEN B F3(c): ★★ THE LENT TREE ACCUMULATOR WALK'S LOOP
-- ON THE MACHINE (`Lowering.AccWalkCode.fn`'s tree case, borrowed: bench/cata/hand/tree-flatten.s at CHAIN). From the
-- node block with a tree in `x` (the pop block, at nil) the walk reaches the pop block with the stack as it was
-- (`run-tree`): a node's block pushes it and goes down its right child (`Walk.TreeTake.TT.Blocks.down-run`), the
-- right child's walk ends with the node on top, popped (`TreeWalk.Steps.TS.pop-runH`), taken (`take-run`: a fresh cell
-- of its word and the accumulator), then its left child walked. So the induction is on the tree alone. The heap gains
-- the fresh cells in the walk's order (`Walk.LoopLent.pushH` over `wordsT`: the tree's words right to left), the
-- allocator bumped a cell each (`alK`) — the lent rev's end, so `Walk.EndFresh` closes it. Each block's run is a
-- lemma at any memory and each run is met at the spelling of its own start: a run of a literal count is never
-- unfolded to compare two spellings of a state (the machine would be run symbolically).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _<_; _≤_)
import Data.Nat
import Data.Nat.Properties
open import Data.Bool.Base using (Bool)
open import Data.List using (List; []; _∷_; _++_; length)
open import Data.List.Relation.Unary.All using (All; [])
open import Data.Maybe.Base using (Maybe; just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary.Negation.Core using (¬_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit; int)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState; AllocState; module AllocState; module MemOps)
open import Once.Memory.HeapAddress using (HeapLocation)

module Once.LinCore.VCode.Arm.Walk.TreeLoopLent (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Data.List.Membership.Propositional using (_∈_)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (_⊗f_; Kb; Idf)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mmu; minl; minr; mone; mpair; mbase)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; vblock; VCode; vld; vst; vmov; vbumpt; vpush; vpop; brt; _⨾_; module Step; module Machine)
open import Once.CCC.Codegen.AllocExpandRen using (ref-of)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW; ordW)
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Arm.Recursion.Push
import Once.LinCore.VCode.Arm.TreeWalk.Steps
import Once.LinCore.VCode.Arm.TreeWalk.Pushes
import Once.LinCore.VCode.Arm.TreeWrite.CopyAlloc
import Once.LinCore.VCode.Arm.Walk.LoopLent
import Once.LinCore.VCode.Arm.Walk.TreeTake
import Once.LinCore.VCode.Trace.Residue

module TL {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; cellLoc; cellPtr; At)
  open MemOps {FS} using (writeHeapMem)
  open VRelW {FS} U wordOf using (VV; place; vpair; vbase; vnil; vcons; vmuC)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; set; popM)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepsS; blockAt; Susp)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-miss; set-hit)
  open Once.LinCore.VCode.Arm.Recursion.Push.PP fmt ans bw {FS} U ncty wordOf ldConst fr P using (Stk; module Stk; Same; module Same)
  open Once.LinCore.VCode.Arm.TreeWalk.Steps.TS fmt ans bw {FS} U ncty wordOf ldConst fr P using (steps-∘; pop-runH)
  open Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ fmt ans bw {FS} U ncty wordOf ldConst fr P {Idf ⊗f (Kb int ⊗f Idf)} using (treeW; isNil; kid-word; tag-tree)
  open Once.LinCore.VCode.Arm.TreeWrite.CopyAlloc.CA fmt ans bw {FS} U ncty wordOf ldConst fr P using (bump; next-stk)
  open Once.LinCore.VCode.Arm.Walk.LoopLent.LL fmt ans bw {FS} U ncty wordOf ldConst fr P using (hd; pushH; lastF; alK; alK-next; push-miss)
  open Once.LinCore.VCode.Arm.Walk.TreeTake.TT fmt ans bw {FS} U ncty wordOf ldConst fr P
    using (T; Heap; cellLink; wordsT; wh-cong; pushH-cong; pushH-++; lastF-++; alK-++; miss2; tr-∘; C3; C8)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; tr-0)

  module Loop (frm : ℕ) (bl : List (VBlock ℕ)) (st : List Susp) (x t m h acc : ℕ)
              (d-xm : ¬ x ≡ m) (d-mh : ¬ m ≡ h) (d-ah : ¬ acc ≡ h) (d-am : ¬ acc ≡ m) (d-xa : ¬ x ≡ acc) (d-xh : ¬ x ≡ h)
              (d-ax : ¬ acc ≡ x) (d-at : ¬ acc ≡ t)
              (endC : VCode ℕ)
              (b1 : blockAt bl 1 ≡ just (vblock [] (vpush x ⨾ vld x x cellLink ⨾ brt x 2 [] 1 [])))
              (b2 : blockAt bl 2 ≡ just (vblock [] (vpop x ⨾ brt x 4 [] 3 [])))
              (b3 : blockAt bl 3 ≡ just (vblock [] (vbumpt m 2 ⨾ vld h x 2 ⨾ vst m hd h ⨾ vst m cellLink acc ⨾ vmov acc m
                                                    ⨾ vld t x hd ⨾ vmov x t ⨾ brt x 2 [] 1 [])))
              (b4 : blockAt bl 4 ≡ just (vblock [] endC))
              (θ : Id → ℕ) (hp₀ : Heap) (al₀ : AllocState {FS}) where
    open Once.LinCore.VCode.Arm.Walk.TreeTake.TT.Blocks fmt ans bw {FS} U ncty wordOf ldConst fr P frm bl st x t m h acc
           d-xm d-mh d-ah d-am d-xa d-xh d-ax d-at b1 b2 θ
      using (nodeC; popC; takeC; atC; node-at; DOut; module DOut; down-run; TOutG; module TOutG; module Take)
    open Take b3 using (take-run)

    N₀ : ℕ
    N₀ = AllocState.next-heap-ref al₀

    R₀ = (θ , hp₀ , al₀)

    -- ★ what a walk from a block to the pop block gives: the fresh cells of the words `hs` consed onto `y`
    record Out (cd : VCode ℕ) (e₀ : Env) (mm : Mem) (a : AllocState {FS}) (M : ℕ → Bool) (rs : List W) (y : W) (hs : List W) : Set where
      field
        N    : ℕ
        e′   : Env
        m′   : Mem
        run  : stepsS P N (vstate frm bl cd e₀ mm st) ≡ vstate frm bl popC e′ m′ st
        accE : e′ acc ≡ just (lastF (AllocState.next-heap-ref a) y hs)
        heap : ∀ l → LocState.heapMem (Mem.loc m′) l ≡ pushH (LocState.heapMem (Mem.loc mm)) (AllocState.next-heap-ref a) y hs l
        stk  : Stk (alK hs a) M rs m′
        log  : LocState.ev-log (Mem.loc m′) ≡ LocState.ev-log (Mem.loc mm)
        tr   : Tr N (vstate frm bl cd e₀ mm st)

    -- the run of a tree from a code, as a type: the tree read in the walked heap (unwritten below `N₀`), the fresh
    -- blocks free
    RC : VCode ℕ → MV T → List W → Set
    RC cd v hs = ∀ (e₀ : Env) mm a M rs y → e₀ x ≡ just (treeW θ v) → e₀ acc ≡ just y → Stk a M rs mm
               → N₀ ≤ AllocState.next-heap-ref a → (∀ b → AllocState.next-heap-ref a ≤ b → M b ≡ Data.Bool.Base.false)
               → (∀ l → ref-of {FS} l < N₀ → LocState.heapMem (Mem.loc mm) l ≡ hp₀ l)
               → Out cd e₀ mm a M rs y hs

    RT : MV T → Set
    RT v = RC (atC v) v (wordsT v)

    -- ★ a node's walk: pushed, its right child walked, popped, taken, its left child walked
    node-run : ∀ i (l : MV T) (w : ⟦ int ⟧b) (r : MV T) {wl wr} → VV R₀ l wl → VV R₀ r wr
             → At hp₀ (place θ i) 0 (ordW (wl ++ wordOf {int} w ∷ wr)) → θ i < N₀ → RT r → RT l
             → RC nodeC (mmu i (minr (mpair l (mpair (mbase w) r)))) (wordsT r ++ wordOf {int} w ∷ wordsT l)
    node-run i l w r vl vr at lt IHr IHl e₀ mm a M rs y ex ea S n≤ fz rd = record
      { N = C3 + (Out.N O1 + (2 + (C8 + Out.N O2)))
      ; e′ = Out.e′ O2 ; m′ = Out.m′ O2 ; run = RUN ; accE = ACC ; heap = HP ; stk = STK ; log = LOG ; tr = TR }
      where
        NA = node-at {hp₀} {place θ i} {l} {r} {w} (kid-word vl) (kid-word vr) at
        ptr = cellPtr (place θ i)
        ww = wordOf {int} w
        nx = AllocState.next-heap-ref a
        hr = wordsT r
        hl = wordsT l
        Hm = LocState.heapMem (Mem.loc mm)
        -- block 1: the node pushed, its right child
        D = down-run e₀ mm a M rs (place θ i) r ex S (trans (rd _ lt) (proj₁ NA))
        e1 = DOut.e′ D
        m2 = DOut.m′ D
        rd2 : ∀ l′ → ref-of {FS} l′ < N₀ → LocState.heapMem (Mem.loc m2) l′ ≡ hp₀ l′
        rd2 l′ q = trans (DOut.heap D l′) (rd l′ q)
        -- the right child's walk
        O1 : Out (atC r) e1 m2 a M (ptr ∷ rs) y hr
        O1 = IHr e1 m2 a M (ptr ∷ rs) y (DOut.xE D) (trans (DOut.keep D acc d-ax) ea) (DOut.stk D) n≤ fz rd2
        a2 = alK hr a
        yr = lastF nx y hr
        -- block 2: the node popped
        PR = pop-runH frm bl st x 4 3 endC takeC b4 b3 (Out.e′ O1) (Out.m′ O1) (Out.stk O1) (tag-tree θ (mmu i (minr (mpair l (mpair (mbase w) r)))))
        e3 = set (Out.e′ O1) x ptr
        m3 = popM (Out.m′ O1)
        S3 : Stk a2 M rs m3
        S3 = proj₁ (proj₂ PR)
        SP3 = proj₁ (proj₂ (proj₂ PR))
        Hr = pushH Hm nx y hr
        H3E : ∀ l′ → LocState.heapMem (Mem.loc m3) l′ ≡ Hr l′
        H3E l′ = trans (Same.s-heap SP3 l′) (trans (Out.heap O1 l′) (pushH-cong (LocState.heapMem (Mem.loc m2)) Hm nx y hr (DOut.heap D) l′))
        rd3 : ∀ l′ → ref-of {FS} l′ < N₀ → LocState.heapMem (Mem.loc m3) l′ ≡ hp₀ l′
        rd3 l′ q = trans (H3E l′) (trans (push-miss Hm nx y hr l′ (Data.Nat.Properties.<-≤-trans q n≤)) (rd l′ q))
        -- block 3: the node taken
        nm = AllocState.next-heap-ref (Mem.alloc m3)
        nmE : nm ≡ length hr + nx
        nmE = trans (next-stk S3) (alK-next hr a)
        nx≤ : nx ≤ nm
        nx≤ = subst (nx ≤_) (sym nmE) (Data.Nat.Properties.m≤n+m nx (length hr))
        cA = cellPtr (0 , nm)
        ltm : θ i < nm
        ltm = Data.Nat.Properties.<-≤-trans (Data.Nat.Properties.<-≤-trans lt n≤) nx≤
        a5 : e3 acc ≡ just yr
        a5 = trans (set-miss (Out.e′ O1) x ptr acc d-ax) (Out.accE O1)
        TK : TOutG takeC C8 [] e3 m3 a2 M rs yr ww l
        TK = take-run e3 m3 a2 M rs (place θ i) ww l (set-hit (Out.e′ O1) x ptr) a5 S3 (fz nm nx≤) ltm
               (trans (rd3 _ lt) (proj₂ (proj₂ NA))) (trans (rd3 _ lt) (proj₁ (proj₂ NA)))
        e8 = TOutG.e′ TK
        m8 = TOutG.m′ TK
        -- the left child's walk
        nxm : nx ≤ suc (AllocState.next-heap-ref a2)
        nxm = Data.Nat.Properties.≤-trans nx≤ (subst (_≤ suc (AllocState.next-heap-ref a2)) (sym (next-stk S3)) (Data.Nat.Properties.n≤1+n _))
        H5 = LocState.heapMem (Mem.loc m3)
        rd8 : ∀ l′ → ref-of {FS} l′ < N₀ → LocState.heapMem (Mem.loc m8) l′ ≡ hp₀ l′
        rd8 l′ q = trans (TOutG.heap TK l′ []) (trans (miss2 H5 nm ww yr l′ (Data.Nat.Properties.<-≤-trans q (Data.Nat.Properties.≤-trans n≤ nx≤))) (rd3 l′ q))
        O2 : Out (atC l) e8 m8 (bump 2 a2) M rs cA hl
        O2 = IHl e8 m8 (bump 2 a2) M rs cA (TOutG.xE TK) (TOutG.accE TK) (TOutG.stk TK)
               (Data.Nat.Properties.≤-trans n≤ nxm) (λ b q → fz b (Data.Nat.Properties.≤-trans nxm q)) rd8
        -- ★ the whole: each run met at the spelling of its own start
        RUN : stepsS P (C3 + (Out.N O1 + (2 + (C8 + Out.N O2))))
                (vstate frm bl nodeC e₀ mm st) ≡ vstate frm bl popC (Out.e′ O2) (Out.m′ O2) st
        RUN = steps-∘ C3 (Out.N O1 + (2 + (C8 + Out.N O2)))
                (vstate frm bl nodeC e₀ mm st) (vstate frm bl (atC r) e1 m2 st) (vstate frm bl popC (Out.e′ O2) (Out.m′ O2) st) (DOut.run D)
                (steps-∘ (Out.N O1) (2 + (C8 + Out.N O2))
                   (vstate frm bl (atC r) e1 m2 st) (vstate frm bl (vpop x ⨾ brt x 4 [] 3 []) (Out.e′ O1) (Out.m′ O1) st)
                   (vstate frm bl popC (Out.e′ O2) (Out.m′ O2) st) (Out.run O1)
                   (steps-∘ 2 (C8 + Out.N O2)
                      (vstate frm bl (vpop x ⨾ brt x 4 [] 3 []) (Out.e′ O1) (Out.m′ O1) st) (vstate frm bl takeC e3 m3 st)
                      (vstate frm bl popC (Out.e′ O2) (Out.m′ O2) st) (proj₁ PR)
                      (steps-∘ C8 (Out.N O2) (vstate frm bl takeC e3 m3 st)
                         (vstate frm bl (atC l) e8 m8 st) (vstate frm bl popC (Out.e′ O2) (Out.m′ O2) st) (TOutG.run TK) (Out.run O2))))
        TR : Tr (C3 + (Out.N O1 + (2 + (C8 + Out.N O2))))
               (vstate frm bl nodeC e₀ mm st)
        TR = tr-∘ C3 (Out.N O1 + (2 + (C8 + Out.N O2)))
               (vstate frm bl nodeC e₀ mm st) (vstate frm bl (atC r) e1 m2 st) (DOut.run D) (DOut.tr D)
               (tr-∘ (Out.N O1) (2 + (C8 + Out.N O2))
                  (vstate frm bl (atC r) e1 m2 st) (vstate frm bl (vpop x ⨾ brt x 4 [] 3 []) (Out.e′ O1) (Out.m′ O1) st) (Out.run O1) (Out.tr O1)
                  (tr-∘ 2 (C8 + Out.N O2)
                     (vstate frm bl (vpop x ⨾ brt x 4 [] 3 []) (Out.e′ O1) (Out.m′ O1) st) (vstate frm bl takeC e3 m3 st)
                     (proj₁ PR) (proj₂ (proj₂ (proj₂ PR)))
                     (tr-∘ C8 (Out.N O2) (vstate frm bl takeC e3 m3 st)
                        (vstate frm bl (atC l) e8 m8 st) (TOutG.run TK) (TOutG.tr TK) (Out.tr O2))))
        n2E : AllocState.next-heap-ref a2 ≡ length hr + nx
        n2E = alK-next hr a
        ACC : Out.e′ O2 acc ≡ just (lastF nx y (hr ++ ww ∷ hl))
        ACC = trans (Out.accE O2) (cong just (trans (cong₂ (λ p q → lastF (suc p) (cellPtr (0 , q)) hl) n2E nmE) (sym (lastF-++ nx y hr (ww ∷ hl)))))
        G : HeapLocation → ℕ → ℕ → Maybe W
        G l′ p q = pushH (writeHeapMem (writeHeapMem Hr (cellLoc (0 , q) hd) ww) (cellLoc (0 , q) cellLink) yr) (suc p) (cellPtr (0 , q)) hl l′
        H8E : ∀ l′ → LocState.heapMem (Mem.loc m8) l′ ≡ writeHeapMem (writeHeapMem Hr (cellLoc (0 , nm) hd) ww) (cellLoc (0 , nm) cellLink) yr l′
        H8E l′ = trans (TOutG.heap TK l′ []) (wh-cong (writeHeapMem H5 (cellLoc (0 , nm) hd) ww) (writeHeapMem Hr (cellLoc (0 , nm) hd) ww)
                   (cellLoc (0 , nm) cellLink) yr l′ (wh-cong H5 Hr (cellLoc (0 , nm) hd) ww l′ (H3E l′)))
        HP : ∀ l′ → LocState.heapMem (Mem.loc (Out.m′ O2)) l′ ≡ pushH Hm nx y (hr ++ ww ∷ hl) l′
        HP l′ = trans (Out.heap O2 l′)
                  (trans (pushH-cong (LocState.heapMem (Mem.loc m8)) (writeHeapMem (writeHeapMem Hr (cellLoc (0 , nm) hd) ww) (cellLoc (0 , nm) cellLink) yr)
                                     (suc (AllocState.next-heap-ref a2)) cA hl H8E l′)
                    (trans (cong₂ (G l′) n2E nmE) (sym (pushH-++ Hm nx y hr (ww ∷ hl) l′))))
        STK : Stk (alK (hr ++ ww ∷ hl) a) M rs (Out.m′ O2)
        STK = subst (λ a′ → Stk a′ M rs (Out.m′ O2)) (sym (alK-++ hr (ww ∷ hl) a)) (Out.stk O2)
        LOG : LocState.ev-log (Mem.loc (Out.m′ O2)) ≡ LocState.ev-log (Mem.loc mm)
        LOG = trans (Out.log O2) (trans (TOutG.log TK) (trans (Same.s-log SP3) (trans (Out.log O1) (DOut.log D))))

    -- ★★ THE LOOP: by the tree
    run-tree : ∀ v {ws} → VV R₀ v ws → RT v
    run-tree (mmu i (minl mone)) (vnil z) e₀ mm a M rs y ex ea S n≤ fz rd = record
      { N = 0 ; e′ = e₀ ; m′ = mm ; run = refl ; accE = ea ; heap = λ _ → refl ; stk = S ; log = refl ; tr = tr-0 }
    run-tree (mmu i (minl mone)) (vmuC () _ _ _)
    run-tree (mmu i (minr (mpair l (mpair (mbase w) r)))) (vcons (vpair vl (vpair vbase vr)) at lb) =
      node-run i l w r vl vr at (proj₁ (proj₂ (proj₂ lb))) (run-tree r vr) (run-tree l vl)
    run-tree (mmu i (minr _)) (vmuC () _ _ _)
