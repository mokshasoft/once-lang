-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson
------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Walk.TreeTake — plan 0.159, FLATTEN B F3(c): the tree accumulator walk's BLOCKS
-- (`Lowering.AccWalkCode.fn`'s tree case, borrowed: bench/cata/hand/tree-flatten.s at CHAIN). Block 1
-- pushes the node and goes down its right child; block 2 pops the next node (the null marker ends the walk); block 3
-- takes it: a fresh cell (`vbumpt`, D833) of its word and the accumulator, the accumulator the cell, then its left
-- child. From block 1 with a tree in `x` (block 2, at nil) the walk reaches block 2 with the stack as it was
-- (`run-tree`): the node a node pushes is the one popped when its right child's walk ends, so the induction is on the
-- tree alone. The heap gains the fresh cells in the walk's order (`Walk.LoopLent.pushH`: the tree's words right to
-- left, `wordsT`), the allocator bumped a cell each (`alK`) — the lent rev's end, so `Walk.EndFresh` closes it.
-- (F3(d)) The take blocks share a prefix (`pre-run`, at any continuation): the lent take (`Take`) moves the left child
-- into `x`; the owned (`TakeO`) first frees the node (`vfreec x x wC`, `TreeWalk.Free.freeLnk` at an empty chain),
-- both a `TOutG`: the heap and the marks as the lent take leaves them, off the blocks it frees.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _<_; _≤_; z≤n; s≤s)
import Data.Nat
import Data.Nat.Properties
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.List using (List; []; _∷_; _++_; length; map)
import Data.List.Properties
open import Data.Maybe.Base using (Maybe; just)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.AllPairs
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
import Data.Unit.Base
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary.Negation.Core using (¬_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit; int)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState; AllocState; module AllocState; module MemOps; size-with)
open import Once.CCC.Machine.FlatPtrBounds using (size-with-new; size-with-old)
open import Once.Memory.HeapAddress using (HeapLocation)

module Once.LinCore.VCode.Arm.Walk.TreeTake (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Data.List.Membership.Propositional using (_∈_)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (μt; _⊗f_; Kb; Idf)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mmu; minl; minr; mone; mpair; mbase; serial)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; vblock; VCode; vld; vst; vmov; vbumpt; vfreec; vpush; vpop; brt; _⨾_; module Step; module Machine)
import Once.LinCore.VCode.Compile.Lower
open import Once.CCC.Codegen.AllocExpandRen using (ref-of)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW; ordW)
open import Once.LinCore.VCode.Arm.Walk.CoverTree fmt bw using (TREE)
open import Once.LinCore.VCode.Arm.Walk.CoreRunT fmt ans bw using (revIn)
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Arm.Recursion.Push
import Once.LinCore.VCode.Arm.TreeWalk.Steps
import Once.LinCore.VCode.Arm.TreeWalk.Pushes
import Once.LinCore.VCode.Arm.TreeWalk.Free
import Once.LinCore.VCode.Arm.TreeWrite.CopyAlloc
import Once.LinCore.VCode.Arm.Walk.LoopLent
import Once.LinCore.VCode.Trace.Residue

module TT {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; cellLoc; cellPtr; At)
  open MemOps {FS} using (writeHeapMem)
  open VRelW {FS} U wordOf using (VV; place; vpair; vbase; vnil; vcons; vmuC)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; mem; module Mem; set; pushM; popM)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepS; stepsS; blockAt; Susp; jumpS)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-miss; set-hit)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P
    using (ldM; ld-step; st-step; stM; inb; wh-miss; allocM; bumpt-step)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (mov-step; jump-eq; brt-step; step+; Cells; Freed; module Freed)
  open Once.LinCore.VCode.Arm.Recursion.Push.PP fmt ans bw {FS} U ncty wordOf ldConst fr P using (Stk; module Stk; stk-push; stk-mid; Same; module Same)
  open Once.LinCore.VCode.Arm.TreeWalk.Steps.TS fmt ans bw {FS} U ncty wordOf ldConst fr P using (push-step; stk-same; steps-∘; pop-runH)
  open Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ fmt ans bw {FS} U ncty wordOf ldConst fr P {Idf ⊗f (Kb int ⊗f Idf)} using (treeW; isNil; kid-word; tag-tree)
  open Once.LinCore.VCode.Arm.TreeWalk.Free.FR fmt ans bw {FS} U ncty wordOf ldConst fr P using (freeLnk)
  open Once.LinCore.VCode.Arm.TreeWrite.CopyAlloc.CA fmt ans bw {FS} U ncty wordOf ldConst fr P using (bump; stk-alloc; next-stk; freed-stk)
  open Once.LinCore.VCode.Arm.Walk.LoopLent.LL fmt ans bw {FS} U ncty wordOf ldConst fr P using (hd; fresh; pushH; lastF; alK; alK-next; push-miss)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; VResR; ResL; tr-step; tr-+; tr-0)

  T = μt (TREE int)

  -- (the link word's offset, the lowering's: named by path, its module never applied)
  cellLink : ℕ
  cellLink = Once.LinCore.VCode.Compile.Lower.cellLink fmt bw

  Heap : Set
  Heap = HeapLocation → Maybe W

  ------------------------------------------------------------------------
  -- 1. The words the walk conses, and the fresh cells over a split
  ------------------------------------------------------------------------

  -- ★ the tree's words in the walk's order: right to left (`CoreRunT.revIn`'s)
  wordsT : MV T → List W
  wordsT (mmu i (minl mone))                         = []
  wordsT (mmu i (minr (mpair l (mpair (mbase w) r)))) = wordsT r ++ wordOf {int} w ∷ wordsT l

  wordsT-map : ∀ v → wordsT v ≡ map (wordOf {int}) (revIn v)
  wordsT-map (mmu i (minl mone))                         = refl
  wordsT-map (mmu i (minr (mpair l (mpair (mbase w) r)))) =
    trans (cong₂ (λ a b → a ++ wordOf {int} w ∷ b) (wordsT-map r) (wordsT-map l)) (sym (Data.List.Properties.map-++ (wordOf {int}) (revIn r) (w ∷ revIn l)))

  -- a write at a location reads the heap there only
  wh-cong : ∀ (H H′ : Heap) hl y l → H l ≡ H′ l → writeHeapMem H hl y l ≡ writeHeapMem H′ hl y l
  wh-cong H H′ hl y l e = cong (λ z → writeHeapMem (λ _ → z) hl y l) e

  pushH-cong : ∀ (H H′ : Heap) nx y hs → (∀ l → H l ≡ H′ l) → ∀ l → pushH H nx y hs l ≡ pushH H′ nx y hs l
  pushH-cong H H′ nx y []       e l = e l
  pushH-cong H H′ nx y (h ∷ hs) e l =
    pushH-cong (writeHeapMem (writeHeapMem H (cellLoc (fresh nx) hd) h) (cellLoc (fresh nx) cellLink) y)
               (writeHeapMem (writeHeapMem H′ (cellLoc (fresh nx) hd) h) (cellLoc (fresh nx) cellLink) y)
               (suc nx) (cellPtr (fresh nx)) hs
               (λ l′ → wh-cong (writeHeapMem H (cellLoc (fresh nx) hd) h) (writeHeapMem H′ (cellLoc (fresh nx) hd) h)
                                (cellLoc (fresh nx) cellLink) y l′ (wh-cong H H′ (cellLoc (fresh nx) hd) h l′ (e l′))) l

  -- (pushH reads its heap only at the location asked)
  pushH-at : ∀ (H H′ : Heap) nx y hs l → H l ≡ H′ l → pushH H nx y hs l ≡ pushH H′ nx y hs l
  pushH-at H H′ nx y []       l e = e
  pushH-at H H′ nx y (h ∷ hs) l e =
    pushH-at (writeHeapMem (writeHeapMem H (cellLoc (fresh nx) hd) h) (cellLoc (fresh nx) cellLink) y)
             (writeHeapMem (writeHeapMem H′ (cellLoc (fresh nx) hd) h) (cellLoc (fresh nx) cellLink) y)
             (suc nx) (cellPtr (fresh nx)) hs l
             (wh-cong (writeHeapMem H (cellLoc (fresh nx) hd) h) (writeHeapMem H′ (cellLoc (fresh nx) hd) h)
                      (cellLoc (fresh nx) cellLink) y l (wh-cong H H′ (cellLoc (fresh nx) hd) h l e))

  pushH-++ : ∀ (H : Heap) nx y hs₁ hs₂ l → pushH H nx y (hs₁ ++ hs₂) l ≡ pushH (pushH H nx y hs₁) (length hs₁ + nx) (lastF nx y hs₁) hs₂ l
  pushH-++ H nx y []        hs₂ l = refl
  pushH-++ H nx y (h ∷ hs₁) hs₂ l =
    trans (pushH-++ H₁ (suc nx) (cellPtr (fresh nx)) hs₁ hs₂ l)
          (cong (λ k → pushH (pushH H₁ (suc nx) (cellPtr (fresh nx)) hs₁) k (lastF (suc nx) (cellPtr (fresh nx)) hs₁) hs₂ l)
                (Data.Nat.Properties.+-suc (length hs₁) nx))
    where
      H₁ = writeHeapMem (writeHeapMem H (cellLoc (fresh nx) hd) h) (cellLoc (fresh nx) cellLink) y

  lastF-++ : ∀ nx y hs₁ hs₂ → lastF nx y (hs₁ ++ hs₂) ≡ lastF (length hs₁ + nx) (lastF nx y hs₁) hs₂
  lastF-++ nx y []        hs₂ = refl
  lastF-++ nx y (h ∷ hs₁) hs₂ =
    trans (lastF-++ (suc nx) (cellPtr (fresh nx)) hs₁ hs₂)
          (cong (λ k → lastF k (lastF (suc nx) (cellPtr (fresh nx)) hs₁) hs₂) (Data.Nat.Properties.+-suc (length hs₁) nx))

  alK-++ : ∀ hs₁ hs₂ a → alK (hs₁ ++ hs₂) a ≡ alK hs₂ (alK hs₁ a)
  alK-++ []        hs₂ a = refl
  alK-++ (h ∷ hs₁) hs₂ a = alK-++ hs₁ hs₂ (bump 2 a)

  -- a push keeps the heap and the log
  same-push : ∀ w m → Same m (pushM w m)
  same-push w (mem s al) = record { s-heap = λ _ → refl ; s-log = refl }

  -- a fresh cell's two writes miss every block below it
  miss2 : ∀ (H : Heap) nm w₁ w₂ l → ref-of {FS} l < nm
        → writeHeapMem (writeHeapMem H (cellLoc (0 , nm) hd) w₁) (cellLoc (0 , nm) cellLink) w₂ l ≡ H l
  miss2 H nm w₁ w₂ l q =
    trans (wh-miss (writeHeapMem H (cellLoc (0 , nm) hd) w₁) (cellLoc (0 , nm) cellLink) w₂ l (λ e → Data.Nat.Properties.<⇒≢ q (sym (cong (ref-of {FS}) e))))
          (wh-miss H (cellLoc (0 , nm) hd) w₁ l (λ e → Data.Nat.Properties.<⇒≢ q (sym (cong (ref-of {FS}) e))))

  -- (a run of a step, then of more)
  tr-then : ∀ {N σ σ₁} → stepS P σ ≡ σ₁ → VResR σ → Tr N σ₁ → Tr (suc N) σ
  tr-then {N} e r t = tr-step r (subst (Tr N) (sym e) t)

  tr-∘ : ∀ a b (σ τ : VState) → stepsS P a σ ≡ τ → Tr a σ → Tr b τ → Tr (a + b) σ
  tr-∘ a b σ τ q Ta Tb = tr-+ {a} {b} {σ} Ta (subst (Tr b) (sym q) Tb)

  -- the blocks' step counts, opaque: a run met at another module's copy of the machine is never unfolded to compare
  -- (a copy's head differs, so a literal count would run the block symbolically to compare the two)
  opaque
    C3 C6 C8 C9 : ℕ
    C3 = suc (suc (suc zero))
    C6 = suc (suc (suc (suc (suc (suc zero)))))
    C8 = suc (suc (suc (suc (suc (suc (suc (suc zero)))))))
    C9 = suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))

  opaque
    unfolding C3 C6 C8 C9
    C3≡ : C3 ≡ suc (suc (suc zero))
    C3≡ = refl
    C8≡ : C8 ≡ suc (suc (suc (suc (suc (suc (suc (suc zero)))))))
    C8≡ = refl
    C6≡ : C6 ≡ suc (suc (suc (suc (suc (suc zero)))))
    C6≡ = refl
    C8+ : C8 ≡ C6 + 2
    C8+ = refl
    C9+ : C9 ≡ C6 + 3
    C9+ = refl
    C9≡ : C9 ≡ suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))
    C9≡ = refl

  ------------------------------------------------------------------------
  -- 2. ★ The blocks, each at any memory
  ------------------------------------------------------------------------

  module Blocks (frm : ℕ) (bl : List (VBlock ℕ)) (st : List Susp) (x t m h acc : ℕ)
              (d-xm : ¬ x ≡ m) (d-mh : ¬ m ≡ h) (d-ah : ¬ acc ≡ h) (d-am : ¬ acc ≡ m) (d-xa : ¬ x ≡ acc) (d-xh : ¬ x ≡ h)
              (d-ax : ¬ acc ≡ x) (d-at : ¬ acc ≡ t)
              (b1 : blockAt bl 1 ≡ just (vblock [] (vpush x ⨾ vld x x cellLink ⨾ brt x 2 [] 1 [])))
              (b2 : blockAt bl 2 ≡ just (vblock [] (vpop x ⨾ brt x 4 [] 3 [])))
              (θ : Id → ℕ) where
    -- the take blocks' common prefix (a fresh cell of the node's word and the accumulator, the accumulator the cell, the
    -- left child into `t`), before any continuation `k`
    preC : VCode ℕ → VCode ℕ
    preC k = vbumpt m 2 ⨾ vld h x 2 ⨾ vst m hd h ⨾ vst m cellLink acc ⨾ vmov acc m ⨾ vld t x hd ⨾ k

    takeOC : ℕ → VCode ℕ
    nodeC popC takeC : VCode ℕ
    nodeC = vpush x ⨾ vld x x cellLink ⨾ brt x 2 [] 1 []
    popC  = vpop x ⨾ brt x 4 [] 3 []
    takeC = preC (vmov x t ⨾ brt x 2 [] 1 [])
    takeOC wC = preC (vfreec x x wC ⨾ vmov x t ⨾ brt x 2 [] 1 [])

    -- where a tree's walk starts: its node block, at nil the pop block
    atC : MV T → VCode ℕ
    atC v = if isNil v then popC else nodeC

    -- the branch on a tree's word
    brT : ∀ (e : Env) mm v → e x ≡ just (treeW θ v) → LocState.halted (Mem.loc mm) ≡ false
        → stepS P (vstate frm bl (brt x 2 [] 1 []) e mm st) ≡ vstate frm bl (atC v) e mm st
    brT e mm v ex hm = trans (brt-step frm bl st x 2 [] 1 [] e mm ex (tag-tree θ v) hm) (jmp (isNil v))
      where
        σ = vstate frm bl (brt x 2 [] 1 []) e mm st
        jmp : ∀ b → (if b then jumpS σ 2 [] else jumpS σ 1 []) ≡ vstate frm bl (if b then popC else nodeC) e mm st
        jmp true  = jump-eq σ 2 [] b2 refl
        jmp false = jump-eq σ 1 [] b1 refl

    -- a node's cell: its right child at the link, its left child, its word
    node-at : ∀ {hp ci} {l r : MV T} {w : ⟦ int ⟧b} {wl wr} → wl ≡ treeW θ l ∷ [] → wr ≡ treeW θ r ∷ []
            → At hp ci 0 (ordW (wl ++ wordOf {int} w ∷ wr))
            → hp (cellLoc ci cellLink) ≡ just (treeW θ r) × hp (cellLoc ci hd) ≡ just (treeW θ l) × hp (cellLoc ci 2) ≡ just (wordOf {int} w)
    node-at refl refl (a0 , a1 , a2 , _) = a0 , a1 , a2

    -- ★ the node block, at any memory: the node pushed, its right child (`v`) into `x`
    record DOut (e : Env) (mm : Mem) (a : AllocState {FS}) (M : ℕ → Bool) (rs : List W) (ci : Id) (v : MV T) : Set where
      field
        e′   : Env
        m′   : Mem
        run  : stepsS P C3 (vstate frm bl nodeC e mm st) ≡ vstate frm bl (atC v) e′ m′ st
        xE   : e′ x ≡ just (treeW θ v)
        keep : ∀ y → ¬ y ≡ x → e′ y ≡ e y
        heap : ∀ l → LocState.heapMem (Mem.loc m′) l ≡ LocState.heapMem (Mem.loc mm) l
        stk  : Stk a M (cellPtr ci ∷ rs) m′
        log  : LocState.ev-log (Mem.loc m′) ≡ LocState.ev-log (Mem.loc mm)
        tr   : Tr C3 (vstate frm bl nodeC e mm st)

    down-run : ∀ (e : Env) mm a M rs (ci : Id) (v : MV T) → e x ≡ just (cellPtr ci) → Stk a M rs mm
             → LocState.heapMem (Mem.loc mm) (cellLoc ci cellLink) ≡ just (treeW θ v) → DOut e mm a M rs ci v
    down-run e mm a M rs ci v ex S hr = record
      { e′ = set e x (treeW θ v) ; m′ = ldM (pushM (cellPtr ci) mm) (cellPtr ci) (treeW θ v) ; run = subst (λ n → stepsS P n (vstate frm bl nodeC e mm st) ≡ vstate frm bl (atC v) (set e x (treeW θ v)) (ldM (pushM (cellPtr ci) mm) (cellPtr ci) (treeW θ v)) st) (sym C3≡) R ; xE = set-hit e x _
      ; keep = λ y ne → set-miss e x _ y ne ; heap = Same.s-heap (same-push (cellPtr ci) mm) ; stk = S2
      ; log = Same.s-log (same-push (cellPtr ci) mm) ; tr = subst (λ n → Tr n (vstate frm bl nodeC e mm st)) (sym C3≡) TR }
      where
        S1 = stk-push (cellPtr ci) S
        S2 : Stk a M (cellPtr ci ∷ rs) (ldM (pushM (cellPtr ci) mm) (cellPtr ci) (treeW θ v))
        S2 = stk-same S1 refl (λ _ _ → refl) (Stk.hlt S1)
        P1 : stepS P (vstate frm bl nodeC e mm st) ≡ (vstate frm bl (vld x x cellLink ⨾ brt x 2 [] 1 []) e (pushM (cellPtr ci) mm) st)
        P1 = push-step frm bl (vld x x cellLink ⨾ brt x 2 [] 1 []) st x e mm ex (Stk.hlt S)
        L1 : stepS P (vstate frm bl (vld x x cellLink ⨾ brt x 2 [] 1 []) e (pushM (cellPtr ci) mm) st)
             ≡ (vstate frm bl (brt x 2 [] 1 []) (set e x (treeW θ v)) (ldM (pushM (cellPtr ci) mm) (cellPtr ci) (treeW θ v)) st)
        L1 = ld-step frm bl (brt x 2 [] 1 []) st x x cellLink ci e (pushM (cellPtr ci) mm) ex
               (trans (Same.s-heap (same-push (cellPtr ci) mm) _) hr) (Stk.hlt S1)
        B1 : stepS P (vstate frm bl (brt x 2 [] 1 []) (set e x (treeW θ v)) (ldM (pushM (cellPtr ci) mm) (cellPtr ci) (treeW θ v)) st)
             ≡ vstate frm bl (atC v) (set e x (treeW θ v)) (ldM (pushM (cellPtr ci) mm) (cellPtr ci) (treeW θ v)) st
        B1 = brT (set e x (treeW θ v)) (ldM (pushM (cellPtr ci) mm) (cellPtr ci) (treeW θ v)) v (set-hit e x _) (Stk.hlt S2)
        R : stepsS P (suc (suc (suc zero))) (vstate frm bl nodeC e mm st) ≡ vstate frm bl (atC v) (set e x (treeW θ v)) (ldM (pushM (cellPtr ci) mm) (cellPtr ci) (treeW θ v)) st
        R = step+ (suc (suc zero)) (vstate frm bl nodeC e mm st) (vstate frm bl (vld x x cellLink ⨾ brt x 2 [] 1 []) e (pushM (cellPtr ci) mm) st) P1
              (step+ (suc zero) (vstate frm bl (vld x x cellLink ⨾ brt x 2 [] 1 []) e (pushM (cellPtr ci) mm) st)
                 (vstate frm bl (brt x 2 [] 1 []) (set e x (treeW θ v)) (ldM (pushM (cellPtr ci) mm) (cellPtr ci) (treeW θ v)) st) L1
                 (step+ zero (vstate frm bl (brt x 2 [] 1 []) (set e x (treeW θ v)) (ldM (pushM (cellPtr ci) mm) (cellPtr ci) (treeW θ v)) st)
                    (vstate frm bl (atC v) (set e x (treeW θ v)) (ldM (pushM (cellPtr ci) mm) (cellPtr ci) (treeW θ v)) st) B1 refl))
        TR : Tr (suc (suc (suc zero))) (vstate frm bl nodeC e mm st)
        TR = tr-then P1 (λ _ → Data.Unit.Base.tt) (tr-then L1 (λ _ → Data.Unit.Base.tt) (tr-then B1 (λ _ → Data.Unit.Base.tt) (λ _ ())))

    -- ★ a take block's run, at any memory: a fresh cell (the counter's block) of the node's word and the accumulator,
    -- the accumulator the cell, the node's left child (`v`) into `x`; its frees `FN` (lent none, owned the node's block):
    -- the heap and the freed marks as the lent take's off them
    record TOutG (K : VCode ℕ) (C : ℕ) (FN : List ℕ) (e : Env) (mm : Mem) (a : AllocState {FS}) (M : ℕ → Bool) (rs : List W) (y wv : W) (v : MV T) : Set where
      field
        e′   : Env
        m′   : Mem
        run  : stepsS P C (vstate frm bl K e mm st) ≡ vstate frm bl (atC v) e′ m′ st
        xE   : e′ x ≡ just (treeW θ v)
        accE : e′ acc ≡ just (cellPtr (0 , AllocState.next-heap-ref (Mem.alloc mm)))
        heap : ∀ l → All (λ b → ¬ ref-of {FS} l ≡ b) FN → LocState.heapMem (Mem.loc m′) l
                     ≡ writeHeapMem (writeHeapMem (LocState.heapMem (Mem.loc mm)) (cellLoc (0 , AllocState.next-heap-ref (Mem.alloc mm)) hd) wv)
                                    (cellLoc (0 , AllocState.next-heap-ref (Mem.alloc mm)) cellLink) y l
        M′   : ℕ → Bool
        mOff : ∀ b → All (λ b′ → ¬ b ≡ b′) FN → M′ b ≡ M b
        mNo  : FN ≡ [] → M′ ≡ M
        stk  : Stk (bump 2 a) M′ rs m′
        log  : LocState.ev-log (Mem.loc m′) ≡ LocState.ev-log (Mem.loc mm)
        tr   : Tr C (vstate frm bl K e mm st)


    -- ★ the take blocks' prefix, before any continuation `k` (a variable: no step after it is ever unfolded)
    record POut (k : VCode ℕ) (e : Env) (mm : Mem) (a : AllocState {FS}) (M : ℕ → Bool) (rs : List W) (y wv : W) (v : MV T) (ci : Id) : Set where
      field
        e′   : Env
        m′   : Mem
        run  : stepsS P C6 (vstate frm bl (preC k) e mm st) ≡ vstate frm bl k e′ m′ st
        xE   : ¬ x ≡ t → e′ x ≡ just (cellPtr ci)
        tE   : e′ t ≡ just (treeW θ v)
        accE : e′ acc ≡ just (cellPtr (0 , AllocState.next-heap-ref (Mem.alloc mm)))
        heap : ∀ l → LocState.heapMem (Mem.loc m′) l
                     ≡ writeHeapMem (writeHeapMem (LocState.heapMem (Mem.loc mm)) (cellLoc (0 , AllocState.next-heap-ref (Mem.alloc mm)) hd) wv)
                                    (cellLoc (0 , AllocState.next-heap-ref (Mem.alloc mm)) cellLink) y l
        al   : Mem.alloc m′ ≡ Mem.alloc (allocM mm 2)
        stk  : Stk (bump 2 a) M rs m′
        log  : LocState.ev-log (Mem.loc m′) ≡ LocState.ev-log (Mem.loc mm)
        tr   : Tr C6 (vstate frm bl (preC k) e mm st)

    pre-run : ∀ k → (∀ e′ m′ → ResL x hd k e′ m′) → ∀ (e : Env) mm a M rs (ci : Id) (wv : W) (v : MV T) {y} → e x ≡ just (cellPtr ci) → e acc ≡ just y → Stk a M rs mm
            → M (AllocState.next-heap-ref (Mem.alloc mm)) ≡ false → serial ci < AllocState.next-heap-ref (Mem.alloc mm)
            → LocState.heapMem (Mem.loc mm) (cellLoc ci 2) ≡ just wv → LocState.heapMem (Mem.loc mm) (cellLoc ci hd) ≡ just (treeW θ v)
            → POut k e mm a M rs y wv v ci
    pre-run k rk e mm a M rs ci wv v {y} ex ea S fzm lt hw hl = record
      { e′ = e7 ; m′ = m8 ; run = subst (λ n → stepsS P n (vstate frm bl (preC k) e mm st) ≡ vstate frm bl k e7 m8 st) (sym C6≡) R
      ; xE = λ d-xt → trans (set-miss e6 t _ x d-xt) x6 ; tE = set-hit e6 t _
      ; accE = trans (set-miss e6 t _ acc d-at) (set-hit e5 acc cA)
      ; heap = λ _ → refl ; al = refl ; stk = stk-same S4 refl (λ _ _ → refl) (Stk.hlt S4) ; log = refl
      ; tr = subst (λ n → Tr n (vstate frm bl (preC k) e mm st)) (sym C6≡) TR }
      where
        ptr = cellPtr ci
        nm = AllocState.next-heap-ref (Mem.alloc mm)
        cA = cellPtr (0 , nm)
        K2 = vld h x 2 ⨾ vst m hd h ⨾ vst m cellLink acc ⨾ vmov acc m ⨾ vld t x hd ⨾ k
        e4 = set e m cA
        m4 = allocM mm 2
        S4 : Stk (bump 2 a) M rs m4
        S4 = stk-alloc 2 S
        x4 : e4 x ≡ just ptr
        x4 = trans (set-miss e m cA x d-xm) ex
        K3 = vst m hd h ⨾ vst m cellLink acc ⨾ vmov acc m ⨾ vld t x hd ⨾ k
        e5 = set e4 h wv
        m5 = ldM m4 ptr wv
        c5 : e5 m ≡ just cA
        c5 = trans (set-miss e4 h wv m d-mh) (set-hit e m cA)
        fz4 : AllocState.freed (Mem.alloc mm) nm ≡ false
        fz4 = trans (freed-stk S nm) fzm
        sz4 : AllocState.block-size (Mem.alloc m4) nm ≡ 2
        sz4 = size-with-new FS 2 nm (AllocState.block-size (Mem.alloc mm))
        K4 = vst m cellLink acc ⨾ vmov acc m ⨾ vld t x hd ⨾ k
        H5 = LocState.heapMem (Mem.loc mm)
        m6 = stM m5 cA wv (cellLoc (0 , nm) hd)
        a5 : e5 acc ≡ just y
        a5 = trans (set-miss e4 h wv acc d-ah) (trans (set-miss e m cA acc d-am) ea)
        K5 = vmov acc m ⨾ vld t x hd ⨾ k
        m7 = stM m6 cA y (cellLoc (0 , nm) cellLink)
        K6 = vld t x hd ⨾ k
        e6 = set e5 acc cA
        x6 : e6 x ≡ just ptr
        x6 = trans (set-miss e5 acc cA x d-xa) (trans (set-miss e4 h wv x d-xh) x4)
        e7 = set e6 t (treeW θ v)
        m8 = ldM m7 ptr (treeW θ v)
        A1 : stepS P (vstate frm bl (preC k) e mm st) ≡ (vstate frm bl K2 e4 m4 st)
        A1 = bumpt-step frm bl K2 st m 2 e mm (Stk.hlt S)
        L2 : stepS P (vstate frm bl K2 e4 m4 st) ≡ (vstate frm bl K3 e5 m5 st)
        L2 = ld-step frm bl K3 st h x 2 ci e4 m4 x4 hw (Stk.hlt S4)
        S5 : stepS P (vstate frm bl K3 e5 m5 st) ≡ (vstate frm bl K4 e5 m6 st)
        S5 = st-step frm bl K4 st m hd h (0 , nm) e5 m5 c5 (set-hit e4 h wv)
               (inb (Mem.alloc m4) (0 , nm) hd fz4 (subst (hd <_) (sym sz4) (s≤s (s≤s z≤n)))) (Stk.hlt S4)
        S6 : stepS P (vstate frm bl K4 e5 m6 st) ≡ (vstate frm bl K5 e5 m7 st)
        S6 = st-step frm bl K5 st m cellLink acc (0 , nm) e5 m6 c5 a5
               (inb (Mem.alloc m4) (0 , nm) cellLink fz4 (subst (cellLink <_) (sym sz4) (s≤s z≤n))) (Stk.hlt S4)
        M1 : stepS P (vstate frm bl K5 e5 m7 st) ≡ (vstate frm bl K6 e6 m7 st)
        M1 = mov-step frm bl K6 st acc m e5 m7 c5 (Stk.hlt S4)
        L3 : stepS P (vstate frm bl K6 e6 m7 st) ≡ (vstate frm bl k e7 m8 st)
        L3 = ld-step frm bl k st t x hd ci e6 m7 x6 (trans (miss2 H5 nm wv y (cellLoc ci hd) lt) hl) (Stk.hlt S4)
        R : stepsS P (suc (suc (suc (suc (suc (suc zero)))))) (vstate frm bl (preC k) e mm st) ≡ vstate frm bl k e7 m8 st
        R = step+ (suc (suc (suc (suc (suc (zero)))))) (vstate frm bl (preC k) e mm st) (vstate frm bl (K2) e4 m4 st) A1 (step+ (suc (suc (suc (suc (zero))))) (vstate frm bl (K2) e4 m4 st) (vstate frm bl (K3) e5 m5 st) L2 (step+ (suc (suc (suc (zero)))) (vstate frm bl (K3) e5 m5 st) (vstate frm bl (K4) e5 m6 st) S5 (step+ (suc (suc (zero))) (vstate frm bl (K4) e5 m6 st) (vstate frm bl (K5) e5 m7 st) S6 (step+ (suc (zero)) (vstate frm bl (K5) e5 m7 st) (vstate frm bl (K6) e6 m7 st) M1 (step+ (zero) (vstate frm bl (K6) e6 m7 st) (vstate frm bl (k) e7 m8 st) L3 refl)))))
        TR : Tr (suc (suc (suc (suc (suc (suc zero)))))) (vstate frm bl (preC k) e mm st)
        TR = tr-then A1 (λ _ → Data.Unit.Base.tt) (tr-then L2 (λ _ → Data.Unit.Base.tt) (tr-then S5 (λ _ → Data.Unit.Base.tt)
               (tr-then S6 (λ _ → Data.Unit.Base.tt) (tr-then M1 (λ _ → Data.Unit.Base.tt) (tr-then L3 (λ _ → rk e6 m7) (λ _ ()))))))

    -- ★ the lent take block: the prefix, the left child into `x`, the branch on it
    module Take (b3 : blockAt bl 3 ≡ just (vblock [] takeC)) where
      take-run : ∀ (e : Env) mm a M rs (ci : Id) (wv : W) (v : MV T) {y} → e x ≡ just (cellPtr ci) → e acc ≡ just y → Stk a M rs mm
               → M (AllocState.next-heap-ref (Mem.alloc mm)) ≡ false → serial ci < AllocState.next-heap-ref (Mem.alloc mm)
               → LocState.heapMem (Mem.loc mm) (cellLoc ci 2) ≡ just wv → LocState.heapMem (Mem.loc mm) (cellLoc ci hd) ≡ just (treeW θ v)
               → TOutG takeC C8 [] e mm a M rs y wv v
      take-run e mm a M rs ci wv v {y} ex ea S fzm lt hw hl = record
        { e′ = e8 ; m′ = POut.m′ Q
        ; run = subst (λ n → stepsS P n (vstate frm bl takeC e mm st) ≡ vstate frm bl (atC v) e8 (POut.m′ Q) st) (sym C8+)
                  (steps-∘ C6 2 _ _ _ (POut.run Q) two)
        ; xE = set-hit (POut.e′ Q) x _ ; accE = trans (set-miss (POut.e′ Q) x _ acc d-ax) (POut.accE Q)
        ; heap = λ l _ → POut.heap Q l ; M′ = M ; mOff = λ _ _ → refl ; mNo = λ _ → refl ; stk = POut.stk Q ; log = POut.log Q
        ; tr = subst (λ n → Tr n (vstate frm bl takeC e mm st)) (sym C8+)
                 (tr-∘ C6 2 _ _ (POut.run Q) (POut.tr Q) (tr-then M2 (λ _ → Data.Unit.Base.tt) (tr-then B2 (λ _ → Data.Unit.Base.tt) (λ _ ())))) }
        where
          kL = vmov x t ⨾ brt x 2 [] 1 []
          Q = pre-run kL (λ _ _ → Data.Unit.Base.tt) e mm a M rs ci wv v ex ea S fzm lt hw hl
          e8 = set (POut.e′ Q) x (treeW θ v)
          M2 : stepS P (vstate frm bl kL (POut.e′ Q) (POut.m′ Q) st) ≡ vstate frm bl (brt x 2 [] 1 []) e8 (POut.m′ Q) st
          M2 = mov-step frm bl (brt x 2 [] 1 []) st x t (POut.e′ Q) (POut.m′ Q) (POut.tE Q) (Stk.hlt (POut.stk Q))
          B2 : stepS P (vstate frm bl (brt x 2 [] 1 []) e8 (POut.m′ Q) st) ≡ vstate frm bl (atC v) e8 (POut.m′ Q) st
          B2 = brT e8 (POut.m′ Q) v (set-hit (POut.e′ Q) x _) (Stk.hlt (POut.stk Q))
          two : stepsS P 2 (vstate frm bl kL (POut.e′ Q) (POut.m′ Q) st) ≡ vstate frm bl (atC v) e8 (POut.m′ Q) st
          two = step+ (suc (zero)) (vstate frm bl (kL) (POut.e′ Q) (POut.m′ Q) st) (vstate frm bl (brt x 2 [] 1 []) e8 (POut.m′ Q) st) M2 (step+ (zero) (vstate frm bl (brt x 2 [] 1 []) e8 (POut.m′ Q) st) (vstate frm bl (atC v) e8 (POut.m′ Q) st) B2 refl)

    -- ★ the owned take block: the prefix, the node freed (`vfreec x x`: a chain of one block, `TreeWalk.Free.freeLnk` at
    -- an empty chain; bench/cata/hand/tree-flatten.s's FREE3), the left child into `x`, the branch on it: `TOutG` at the
    -- node's block
    module TakeO (wC : ℕ) (pw : 0 < wC) (d-xt : ¬ x ≡ t) (b3 : blockAt bl 3 ≡ just (vblock [] (takeOC wC))) where
      -- the node freed, at any memory
      opaque
        free1 : ∀ (e : Env) mm k (ci : Id) → e x ≡ just (cellPtr ci) → Cells wC (Mem.alloc mm) (ci ∷ []) → LocState.halted (Mem.loc mm) ≡ false
              → Σ Mem λ m′ → (stepS P (vstate frm bl (vfreec x x wC ⨾ k) e mm st) ≡ vstate frm bl k e m′ st) × Freed mm m′ (ci ∷ [])
                × (∀ g j → LocState.stackMem (Mem.loc m′) g j ≡ LocState.stackMem (Mem.loc mm) g j)
        free1 e mm k ci ex C h = freeLnk frm bl st wC x x k e mm ci [] ci ex ex refl C h

      take-runO : ∀ (e : Env) mm a M rs (ci : Id) (wv : W) (v : MV T) {y} → e x ≡ just (cellPtr ci) → e acc ≡ just y → Stk a M rs mm
                → M (AllocState.next-heap-ref (Mem.alloc mm)) ≡ false → serial ci < AllocState.next-heap-ref (Mem.alloc mm)
                → LocState.heapMem (Mem.loc mm) (cellLoc ci 2) ≡ just wv → LocState.heapMem (Mem.loc mm) (cellLoc ci hd) ≡ just (treeW θ v)
                → AllocState.block-size (Mem.alloc mm) (serial ci) ≡ wC → M (serial ci) ≡ false
                → TOutG (takeOC wC) C9 (serial ci ∷ []) e mm a M rs y wv v
      take-runO e mm a M rs ci wv v {y} ex ea S fzm lt hw hl bz fc = record
        { e′ = e8 ; m′ = m9
        ; run = subst (λ n → stepsS P n (vstate frm bl (takeOC wC) e mm st) ≡ vstate frm bl (atC v) e8 m9 st) (sym C9+)
                  (steps-∘ C6 3 _ _ _ (POut.run Q) three)
        ; xE = set-hit e7 x _ ; accE = trans (set-miss e7 x _ acc d-ax) (POut.accE Q)
        ; heap = λ l a → trans (Freed.f-miss FD l a) (POut.heap Q l) ; M′ = Freed.f-M FD
        ; mOff = λ b a → trans (Freed.f-M-miss FD b a) (freed-stk (POut.stk Q) b) ; mNo = λ ()
        ; stk = stk-mid (Freed.f-M FD) (POut.stk Q) (Freed.f-al FD) (λ g j _ → SK g j) (Freed.f-hlt FD)
        ; log = trans (Freed.f-log FD) (POut.log Q)
        ; tr = subst (λ n → Tr n (vstate frm bl (takeOC wC) e mm st)) (sym C9+)
                 (tr-∘ C6 3 _ _ (POut.run Q) (POut.tr Q)
                   (tr-then F1 (λ _ → Data.Unit.Base.tt) (tr-then M2 (λ _ → Data.Unit.Base.tt) (tr-then B2 (λ _ → Data.Unit.Base.tt) (λ _ ()))))) }
        where
          kL = vmov x t ⨾ brt x 2 [] 1 []
          Q = pre-run (vfreec x x wC ⨾ kL) (λ _ _ → Data.Unit.Base.tt) e mm a M rs ci wv v ex ea S fzm lt hw hl
          e7 = POut.e′ Q
          m8 = POut.m′ Q
          nm = AllocState.next-heap-ref (Mem.alloc mm)
          AL : ∀ {X : Set} (f : AllocState {FS} → X) → f (Mem.alloc m8) ≡ f (Mem.alloc (allocM mm 2))
          AL f = cong f (POut.al Q)
          CL : Cells wC (Mem.alloc m8) (ci ∷ [])
          CL = record
            { c-live = (trans (AL (λ al → AllocState.block-size al (serial ci)))
                              (trans (size-with-old FS 2 nm (AllocState.block-size (Mem.alloc mm)) (serial ci) (Data.Nat.Properties.<⇒≢ lt)) bz)
                       , trans (freed-stk (POut.stk Q) (serial ci)) fc) ∷ []
            ; c-pos = pw ; c-uniq = Data.List.Relation.Unary.AllPairs._∷_ [] Data.List.Relation.Unary.AllPairs.[]
            ; c-below = subst (serial ci <_) (sym (AL AllocState.next-heap-ref)) (Data.Nat.Properties.m<n⇒m<1+n lt) ∷ [] }
          FR = free1 e7 m8 kL ci (POut.xE Q d-xt) CL (Stk.hlt (POut.stk Q))
          m9 = proj₁ FR
          F1 = proj₁ (proj₂ FR)
          FD = proj₁ (proj₂ (proj₂ FR))
          SK = proj₂ (proj₂ (proj₂ FR))
          e8 = set e7 x (treeW θ v)
          M2 : stepS P (vstate frm bl kL e7 m9 st) ≡ vstate frm bl (brt x 2 [] 1 []) e8 m9 st
          M2 = mov-step frm bl (brt x 2 [] 1 []) st x t e7 m9 (POut.tE Q) (Freed.f-hlt FD)
          B2 : stepS P (vstate frm bl (brt x 2 [] 1 []) e8 m9 st) ≡ vstate frm bl (atC v) e8 m9 st
          B2 = brT e8 m9 v (set-hit e7 x _) (Freed.f-hlt FD)
          three : stepsS P 3 (vstate frm bl (vfreec x x wC ⨾ kL) e7 m8 st) ≡ vstate frm bl (atC v) e8 m9 st
          three = step+ (suc (suc (zero))) (vstate frm bl (vfreec x x wC ⨾ kL) e7 m8 st) (vstate frm bl (kL) e7 m9 st) F1 (step+ (suc (zero)) (vstate frm bl (kL) e7 m9 st) (vstate frm bl (brt x 2 [] 1 []) e8 m9 st) M2 (step+ (zero) (vstate frm bl (brt x 2 [] 1 []) e8 m9 st) (vstate frm bl (atC v) e8 m9 st) B2 refl))
