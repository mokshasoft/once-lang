-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.ListMap.LoopFresh — plan 0.159 arm 6 (the lent list-map) B: ★ THE LENT MAP'S LOOP ON THE
-- MACHINE (`Lowering.ListWriteCode.plain`'s `freshF`, blocks 1–3; bench/cata/hand/list-map.s's borrowed loop;
-- `Arm.ListMap.Loop`'s form, the cells `Arm.Walk.LoopLent`'s). Each round: the step's code (any code that, at the
-- walked cell and the fresh cell `m`, writes `m`'s head the step's word of the walked head and changes nothing else
-- but registers other than the node's, the first cell's and `m`: `StepF`), the link loaded into the node, the branch
-- on it; another node: a fresh cell `t`, linked from `m`, `m` the new cell; the end: nil the last link. The walked
-- list is only read; the heap gains the fresh cells written forward (`fwdH`: the k-th's head the k-th word, its link
-- the next cell, the last's nil), the allocator bumped once a cell after the first (`bumps`). The fresh cells are the
-- answer's segment (`fwd-seg`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _<_; _≤_; z≤n; s≤s)
import Data.Nat
import Data.Nat.Properties
open import Data.List using (List; []; _∷_; map)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
open import Data.Maybe.Base using (Maybe; just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary.Negation.Core using (¬_)
open import Data.Unit.Base using (tt)
open import Data.Bool.Base using (false)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState; AllocState; module AllocState; module MemOps; size-with)
open import Once.CCC.Machine.FlatPtrBounds using (size-with-new; size-with-old)
open import Once.Memory.HeapAddress using (HeapLocation; module HeapLocation)

module Once.LinCore.VCode.Arm.ListMap.LoopFresh
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Data.List.Membership.Propositional using (_∈_)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Values fmt bw using (Id; serial)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; vblock; VCode; VIns; vld; vst; vmov; vtag; valloc; brt; ret; jmp; _⨾_; module Step; module Machine)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (cellLink; nullTag; module Lowering)
open import Once.CCC.Codegen.AllocExpandRen using (ref-of)
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Arm.ListMap.Loop
import Once.LinCore.VCode.Arm.Walk.LoopLent
import Once.LinCore.VCode.Trace.Residue

module MF {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; cellLoc; cellPtr)
  open MemOps {FS} using (writeHeapMem)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; set)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepS; stepsS; blockAt; Susp)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-miss; set-hit)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P
    using (ldM; ld-step; st-step; stM; inb; wh-hit; wh-miss; allocM; alloc-step; tag-step; tagM)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr P
    using (LSeg; nilW; mov-step; jump-eq; brt-step; step+; serials; lseg-stable; jmp-step)
  open Once.LinCore.VCode.Arm.ListMap.Loop.ML fmt ans bw {FS} U ncty wordOf ldConst fr P using (AsBut; module AsBut; wh-cong; head≢link)
  open Once.LinCore.VCode.Arm.Walk.LoopLent.LL fmt ans bw {FS} U ncty wordOf ldConst fr P using (fresh; freshs; lseg-wo)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; VResR; tr-step; tr-+; steps-+)
  open Lowering U ncty using (consHead; seqI)

  Heap : Set
  Heap = HeapLocation → Maybe W

  private
    tr-then : ∀ {N σ σ₁} → stepS P σ ≡ σ₁ → VResR σ → Tr N σ₁ → Tr (suc N) σ
    tr-then {N} e r t = tr-step r (subst (Tr N) (sym e) t)

    below-suc : ∀ {b} is → All (λ j → serial j < b) is → All (λ j → serial j < suc b) is
    below-suc is ds = Data.List.Relation.Unary.All.map Data.Nat.Properties.m<n⇒m<1+n ds

    link≢head : ¬ cellLink ≡ consHead
    link≢head ()


  ------------------------------------------------------------------------
  -- 1. The fresh cells, written forward
  ------------------------------------------------------------------------

  -- the link of the cell at block `nx`: the next fresh cell, the last's nil
  nextW : ∀ {X : Set} → ℕ → List X → W
  nextW nx []      = nilW
  nextW nx (_ ∷ _) = cellPtr (fresh (suc nx))

  -- ★ the heap with the fresh cells from block `nx`: the k-th's head the k-th word, its link the next's
  fwdH : Heap → ℕ → List W → Heap
  fwdH H nx []       = H
  fwdH H nx (g ∷ gs) =
    fwdH (writeHeapMem (writeHeapMem H (cellLoc (fresh nx) consHead) g) (cellLoc (fresh nx) cellLink) (nextW nx gs)) (suc nx) gs

  -- …agrees where the heaps agree
  fwdH-cong : ∀ {H H′ : Heap} → (∀ l → H l ≡ H′ l) → ∀ nx gs l → fwdH H nx gs l ≡ fwdH H′ nx gs l
  fwdH-cong e nx []       l = e l
  fwdH-cong e nx (g ∷ gs) l =
    fwdH-cong (wh-cong (wh-cong e (cellLoc (fresh nx) consHead) g) (cellLoc (fresh nx) cellLink) (nextW nx gs)) (suc nx) gs l

  -- …writes at its blocks alone
  fwd-miss : ∀ (H : Heap) nx gs hl → ref-of {FS} hl < nx → fwdH H nx gs hl ≡ H hl
  fwd-miss H nx []       hl lt = refl
  fwd-miss H nx (g ∷ gs) hl lt =
    trans (fwd-miss _ (suc nx) gs hl (Data.Nat.Properties.m<n⇒m<1+n lt))
      (trans (wh-miss (writeHeapMem H (cellLoc (fresh nx) consHead) g) (cellLoc (fresh nx) cellLink) (nextW nx gs) hl
                      (λ e → Data.Nat.Properties.<⇒≢ lt (sym (cong (ref-of {FS}) e))))
             (wh-miss H (cellLoc (fresh nx) consHead) g hl (λ e → Data.Nat.Properties.<⇒≢ lt (sym (cong (ref-of {FS}) e)))))

  -- ★★ the fresh cells are the answer's segment
  fwd-seg : ∀ (H : Heap) nx g gs → LSeg (fwdH H nx (g ∷ gs)) (cellPtr (fresh nx)) (g ∷ gs) (freshs nx (g ∷ gs))
  fwd-seg H nx g gs =
      refl
    , trans (fwd-miss H₂ (suc nx) gs (cellLoc (fresh nx) consHead) (Data.Nat.Properties.n<1+n nx))
            (trans (wh-miss H₁ (cellLoc (fresh nx) cellLink) (nextW nx gs) (cellLoc (fresh nx) consHead) (λ e → link≢head (cong HeapLocation.heap-offset e)))
                   (wh-hit H (cellLoc (fresh nx) consHead) g))
    , nextW nx gs
    , trans (fwd-miss H₂ (suc nx) gs (cellLoc (fresh nx) cellLink) (Data.Nat.Properties.n<1+n nx)) (wh-hit H₁ (cellLoc (fresh nx) cellLink) (nextW nx gs))
    , rest gs
    where
      H₁ = writeHeapMem H (cellLoc (fresh nx) consHead) g
      H₂ = writeHeapMem H₁ (cellLoc (fresh nx) cellLink) (nextW nx gs)
      rest : ∀ gs′ → LSeg (fwdH (writeHeapMem H₁ (cellLoc (fresh nx) cellLink) (nextW nx gs′)) (suc nx) gs′) (nextW nx gs′) gs′ (freshs (suc nx) gs′)
      rest []         = refl
      rest (g′ ∷ gs′) = fwd-seg (writeHeapMem H₁ (cellLoc (fresh nx) cellLink) (nextW nx (g′ ∷ gs′))) (suc nx) g′ gs′

  -- the allocator, bumped once a cell of `wO` words
  bump : ℕ → AllocState {FS} → AllocState {FS}
  bump wO a = record a { next-heap-ref = suc (AllocState.next-heap-ref a)
                       ; block-size = size-with wO (AllocState.next-heap-ref a) (AllocState.block-size a) }

  bumps : ∀ {X : Set} → ℕ → List X → AllocState {FS} → AllocState {FS}
  bumps wO []       a = a
  bumps wO (_ ∷ xs) a = bumps wO xs (bump wO a)

  ------------------------------------------------------------------------
  -- 2. ★★ The loop
  ------------------------------------------------------------------------

  -- `xN` the node, `r` the first fresh cell, `m` the fresh cell, `t` the next (distinct where one is written)
  module Fresh (frm : ℕ) (bl : List (VBlock ℕ)) (st : List Susp) (xN r m t wO : ℕ) (stepC : List (VIns ℕ))
               (d-rx : ¬ r ≡ xN) (d-mx : ¬ m ≡ xN) (d-tx : ¬ t ≡ xN) (d-rm : ¬ r ≡ m) (d-rt : ¬ r ≡ t) (d-mt : ¬ m ≡ t)
               (w2 : 2 ≤ wO)
               {S : Set} (hw gw : S → W) (Ok : S → Set) where

    -- a cell whose head may be written
    Live : AllocState {FS} → ℕ → Set
    Live al s = consHead Data.Nat.< AllocState.block-size al s × AllocState.freed al s ≡ false

    -- ★ the step's run: the fresh cell's head the step's word of the walked head; the node, the first cell and the
    -- fresh cell where they were
    record StepOut (e : Env) (mm : Mem) (k : VCode ℕ) (c : Id) (x : S) : Set where
      field
        N   : ℕ
        e′  : Env
        m′  : Mem
        run : stepsS P N (vstate frm bl (seqI stepC k) e mm st) ≡ vstate frm bl k e′ m′ st
        x-e : e′ xN ≡ e xN
        r-e : e′ r ≡ e r
        m-e : e′ m ≡ e m
        asb : AsBut mm m′ (writeHeapMem (LocState.heapMem (Mem.loc mm)) (cellLoc c consHead) (gw x))
        tr  : Tr N (vstate frm bl (seqI stepC k) e mm st)

    StepF : Set
    StepF = ∀ x → Ok x → ∀ (e : Env) mm i c k → e xN ≡ just (cellPtr i) → e m ≡ just (cellPtr c) → Live (Mem.alloc mm) (serial c)
          → LocState.heapMem (Mem.loc mm) (cellLoc i consHead) ≡ just (hw x)
          → LocState.halted (Mem.loc mm) ≡ false → StepOut e mm k c x

    module Body (stepF : StepF)
                (b1 : blockAt bl 1 ≡ just (vblock [] (valloc t wO ⨾ vst m cellLink t ⨾ vmov m t ⨾ jmp 2 [])))
                (b2 : blockAt bl 2 ≡ just (vblock [] (seqI stepC (vld xN xN cellLink ⨾ brt xN 3 [] 1 []))))
                (b3 : blockAt bl 3 ≡ just (vblock [] (vtag t nullTag ⨾ vst m cellLink t ⨾ ret (r ∷ [])))) where
      brtC cont cbody retC : VCode ℕ
      brtC  = brt xN 3 [] 1 []
      cont  = vld xN xN cellLink ⨾ brtC
      cbody = seqI stepC cont
      retC  = ret (r ∷ [])

      -- ★ the end's three steps, at any names and memory (the branch to nil, nil, the last link)
      endRun : ∀ (e₂ : Env) (m₂ : Mem) c → e₂ xN ≡ just nilW → e₂ m ≡ just (cellPtr c)
             → AllocState.freed (Mem.alloc m₂) (serial c) ≡ false → cellLink < AllocState.block-size (Mem.alloc m₂) (serial c)
             → LocState.halted (Mem.loc m₂) ≡ false
             → stepsS P 3 (vstate frm bl brtC e₂ m₂ st)
               ≡ vstate frm bl retC (set e₂ t nilW) (stM (tagM m₂ nullTag) (cellPtr c) nilW (cellLoc c cellLink)) st
               × Tr 3 (vstate frm bl brtC e₂ m₂ st)
      endRun e₂ m₂ c ex em fz lt hm = step+ 2 σa σb B (step+ 1 σb σc T (step+ 0 σc σd Sv refl)) , tr-then B (λ _ → tt) (tr-then T (λ _ → tt) (tr-then Sv (λ _ → tt) (λ _ ())))
        where
          σa = vstate frm bl brtC e₂ m₂ st
          σb = vstate frm bl (vtag t nullTag ⨾ vst m cellLink t ⨾ retC) e₂ m₂ st
          σc = vstate frm bl (vst m cellLink t ⨾ retC) (set e₂ t nilW) (tagM m₂ nullTag) st
          σd = vstate frm bl retC (set e₂ t nilW) (stM (tagM m₂ nullTag) (cellPtr c) nilW (cellLoc c cellLink)) st
          B : stepS P σa ≡ σb
          B = trans (brt-step frm bl st xN 3 [] 1 [] e₂ m₂ ex refl hm) (jump-eq σa 3 [] b3 refl)
          T : stepS P σb ≡ σc
          T = tag-step frm bl (vst m cellLink t ⨾ retC) st t nullTag e₂ m₂ hm
          Sv : stepS P σc ≡ σd
          Sv = st-step frm bl retC st m cellLink t c (set e₂ t nilW) (tagM m₂ nullTag) (trans (set-miss e₂ t nilW m d-mt) em) (set-hit e₂ t nilW)
                (inb (Mem.alloc m₂) c cellLink fz lt) hm

      -- ★ another node's five steps, at any names and memory (the branch on, a fresh cell, linked, the fresh cell `m`, on)
      linkRun : ∀ (e₂ : Env) (m₂ : Mem) c i′ → e₂ xN ≡ just (cellPtr i′) → e₂ m ≡ just (cellPtr c)
              → AllocState.freed (Mem.alloc m₂) (serial c) ≡ false
              → cellLink < AllocState.block-size (Mem.alloc (allocM m₂ wO)) (serial c)
              → LocState.halted (Mem.loc m₂) ≡ false
              → stepsS P 5 (vstate frm bl brtC e₂ m₂ st)
                ≡ vstate frm bl cbody (set (set e₂ t (cellPtr (0 , AllocState.next-heap-ref (Mem.alloc m₂)))) m (cellPtr (0 , AllocState.next-heap-ref (Mem.alloc m₂))))
                    (stM (allocM m₂ wO) (cellPtr c) (cellPtr (0 , AllocState.next-heap-ref (Mem.alloc m₂))) (cellLoc c cellLink)) st
                × Tr 5 (vstate frm bl brtC e₂ m₂ st)
      linkRun e₂ m₂ c i′ ex em fz lt hm =
          step+ 4 σa σb B (step+ 3 σb σc A (step+ 2 σc σd Sv (step+ 1 σd σf M (step+ 0 σf σg J refl))))
        , tr-then B (λ _ → tt) (tr-then A (λ _ → tt) (tr-then Sv (λ _ → tt) (tr-then M (λ _ → tt) (tr-then J (λ _ → tt) (λ _ ())))))
        where
          c′ = cellPtr (0 , AllocState.next-heap-ref (Mem.alloc m₂))
          e₃ = set e₂ t c′
          m₃ = allocM m₂ wO
          m₄ = stM m₃ (cellPtr c) c′ (cellLoc c cellLink)
          σa = vstate frm bl brtC e₂ m₂ st
          σb = vstate frm bl (valloc t wO ⨾ vst m cellLink t ⨾ vmov m t ⨾ jmp 2 []) e₂ m₂ st
          σc = vstate frm bl (vst m cellLink t ⨾ vmov m t ⨾ jmp 2 []) e₃ m₃ st
          σd = vstate frm bl (vmov m t ⨾ jmp 2 []) e₃ m₄ st
          σf = vstate frm bl (jmp 2 []) (set e₃ m c′) m₄ st
          σg = vstate frm bl cbody (set e₃ m c′) m₄ st
          B : stepS P σa ≡ σb
          B = trans (brt-step frm bl st xN 3 [] 1 [] e₂ m₂ ex refl hm) (jump-eq σa 1 [] b1 refl)
          A : stepS P σb ≡ σc
          A = alloc-step frm bl (vst m cellLink t ⨾ vmov m t ⨾ jmp 2 []) st t wO e₂ m₂ hm
          Sv : stepS P σc ≡ σd
          Sv = st-step frm bl (vmov m t ⨾ jmp 2 []) st m cellLink t c e₃ m₃ (trans (set-miss e₂ t c′ m d-mt) em) (set-hit e₂ t c′)
                (inb (Mem.alloc m₃) c cellLink fz lt) hm
          M : stepS P σd ≡ σf
          M = mov-step frm bl (jmp 2 []) st m t e₃ m₄ (set-hit e₂ t c′) hm
          J : stepS P σf ≡ σg
          J = jmp-step frm bl st 2 [] (set e₃ m c′) m₄ b2 refl hm

      record Out (e : Env) (mm : Mem) (nx : ℕ) (x : S) (xs : List S) : Set where
        field
          N    : ℕ
          e′   : Env
          m′   : Mem
          run  : stepsS P N (vstate frm bl cbody e mm st) ≡ vstate frm bl retC e′ m′ st
          r-e  : e′ r ≡ e r
          heap : ∀ l → LocState.heapMem (Mem.loc m′) l ≡ fwdH (LocState.heapMem (Mem.loc mm)) nx (map gw (x ∷ xs)) l
          al   : Mem.alloc m′ ≡ bumps wO xs (Mem.alloc mm)
          hlt  : LocState.halted (Mem.loc m′) ≡ false
          log  : LocState.ev-log (Mem.loc m′) ≡ LocState.ev-log (Mem.loc mm)
          tr   : Tr N (vstate frm bl cbody e mm st)

      -- ★ THE LOOP: from the fresh cell `fresh nx` at a cell of the walked segment to the `ret`, a fresh cell a node
      loop : ∀ x xs is {i} (e : Env) mm nx → e xN ≡ just (cellPtr i) → e m ≡ just (cellPtr (fresh nx))
           → LSeg (LocState.heapMem (Mem.loc mm)) (cellPtr i) (map hw (x ∷ xs)) (i ∷ is)
           → All (λ j → serial j < nx) (i ∷ is)
           → AllocState.next-heap-ref (Mem.alloc mm) ≡ suc nx
           → AllocState.block-size (Mem.alloc mm) nx ≡ wO
           → (∀ b → nx ≤ b → AllocState.freed (Mem.alloc mm) b ≡ false)
           → All Ok (x ∷ xs) → LocState.halted (Mem.loc mm) ≡ false → Out e mm nx x xs
      loop x xs is {i} e mm nx ex em (_ , hh , n , hn , seg) (bi ∷ bs) nxt sz fz (ok ∷ oks) hm = by xs is seg bs oks
        where
          H₀ = LocState.heapMem (Mem.loc mm)
          c = fresh nx
          lv : Live (Mem.alloc mm) nx
          lv = subst (consHead <_) (sym sz) w2 , fz nx Data.Nat.Properties.≤-refl
          St = stepF x ok e mm i c cont ex em lv hh hm
          e₁ = StepOut.e′ St
          m₁ = StepOut.m′ St
          A₁ = StepOut.asb St
          H₁ = writeHeapMem H₀ (cellLoc c consHead) (gw x)
          ne : ∀ o k → ¬ cellLoc c o ≡ cellLoc i k
          ne o k q = Data.Nat.Properties.<⇒≢ bi (sym (cong (ref-of {FS}) q))
          e₂ = set e₁ xN n
          m₂ = ldM m₁ (cellPtr i) n
          x₁ : e₁ xN ≡ just (cellPtr i)
          x₁ = trans (StepOut.x-e St) ex
          σ₀ = vstate frm bl cbody e mm st
          σ₁ = vstate frm bl cont e₁ m₁ st
          σ₂ = vstate frm bl brtC e₂ m₂ st
          L : stepS P σ₁ ≡ σ₂
          L = ld-step frm bl brtC st xN xN cellLink i e₁ m₁ x₁
                (trans (AsBut.a-heap A₁ _) (trans (wh-miss H₀ (cellLoc c consHead) (gw x) (cellLoc i cellLink) (ne consHead cellLink)) hn))
                (AsBut.a-hlt A₁)
          R2 : stepsS P (StepOut.N St + 1) σ₀ ≡ vstate frm bl brtC e₂ m₂ st
          R2 = trans (steps-+ (StepOut.N St) 1 σ₀) (trans (cong (stepsS P 1) (StepOut.run St)) (step+ 0 σ₁ σ₂ L refl))
          tr2 : Tr (StepOut.N St + 1) σ₀
          tr2 = tr-+ (StepOut.tr St) (subst (Tr 1) (sym (StepOut.run St)) (tr-then L (λ _ → tt) (λ _ ())))
          r₂ : e₂ r ≡ e r
          r₂ = trans (set-miss e₁ xN n r d-rx) (StepOut.r-e St)
          m₂e : e₂ m ≡ just (cellPtr c)
          m₂e = trans (set-miss e₁ xN n m d-mx) (trans (StepOut.m-e St) em)
          al₂ : Mem.alloc m₂ ≡ Mem.alloc mm
          al₂ = AsBut.a-al A₁
          fz₂ : AllocState.freed (Mem.alloc m₂) nx ≡ false
          fz₂ = trans (cong (λ a → AllocState.freed a nx) al₂) (fz nx Data.Nat.Properties.≤-refl)

          by : ∀ xs is → LSeg H₀ n (map hw xs) is → All (λ j → serial j < nx) is → All Ok xs → Out e mm nx x xs
          -- the end: nil the last link
          by [] [] refl _ _ = record
            { N = StepOut.N St + 1 + 3 ; e′ = set e₂ t nilW ; m′ = stM (tagM m₂ nullTag) (cellPtr c) nilW (cellLoc c cellLink)
            ; run = trans (steps-+ (StepOut.N St + 1) 3 σ₀) (trans (cong (stepsS P 3) {x = stepsS P (StepOut.N St + 1) σ₀} {y = vstate frm bl brtC e₂ m₂ st} R2) (proj₁ E))
            ; r-e = trans (set-miss e₂ t nilW r d-rt) r₂
            ; heap = λ l → wh-cong (λ l′ → AsBut.a-heap A₁ l′) (cellLoc c cellLink) nilW l
            ; al = al₂ ; hlt = AsBut.a-hlt A₁ ; log = AsBut.a-log A₁
            ; tr = tr-+ tr2 (subst (Tr 3) (sym R2) (proj₂ E))
            }
            where
              E = endRun e₂ m₂ c (set-hit e₁ xN n) m₂e fz₂
                    (subst (cellLink <_) (sym (trans (cong (λ a → AllocState.block-size a nx) al₂) sz)) (Data.Nat.Properties.<-≤-trans (s≤s z≤n) w2))
                    (AsBut.a-hlt A₁)
          -- another node: a fresh cell, linked from this one, then the next round
          by (x′ ∷ xs′) (i′ ∷ is′) (px′ , rest′) bs′ oks′ = record
            { N = StepOut.N St + 1 + 5 + Out.N Q ; e′ = Out.e′ Q ; m′ = Out.m′ Q
            ; run = trans (steps-+ (StepOut.N St + 1 + 5) (Out.N Q) σ₀) (trans (cong (stepsS P (Out.N Q)) R7) (Out.run Q))
            ; r-e = trans (Out.r-e Q) r₆
            ; heap = λ l → trans (Out.heap Q l) (fwdH-cong (λ l′ → trans (wh-cong (λ l″ → AsBut.a-heap A₁ l″) (cellLoc c cellLink) c′ l′) (cong (λ b → writeHeapMem H₁ (cellLoc c cellLink) (cellPtr (0 , b)) l′) nxt₂)) (suc nx) (map gw (x′ ∷ xs′)) l)
            ; al = trans (Out.al Q) (cong (bumps wO xs′) (cong (bump wO) al₂))
            ; hlt = Out.hlt Q ; log = trans (Out.log Q) (AsBut.a-log A₁)
            ; tr = tr-+ (tr-+ tr2 (subst (Tr 5) (sym R2) (proj₂ K))) (subst (Tr (Out.N Q)) (sym R7) (Out.tr Q))
            }
            where
              x₂ : e₂ xN ≡ just (cellPtr i′)
              x₂ = trans (set-hit e₁ xN n) (cong just px′)
              nxt₂ : AllocState.next-heap-ref (Mem.alloc m₂) ≡ suc nx
              nxt₂ = trans (cong AllocState.next-heap-ref al₂) nxt
              c′ = cellPtr (0 , AllocState.next-heap-ref (Mem.alloc m₂))
              e₃ = set e₂ t c′
              e₄ = set e₃ m c′
              m₄ = stM (allocM m₂ wO) (cellPtr c) c′ (cellLoc c cellLink)
              sz₃ : AllocState.block-size (Mem.alloc (allocM m₂ wO)) nx ≡ wO
              sz₃ = trans (size-with-old FS wO (AllocState.next-heap-ref (Mem.alloc m₂)) (AllocState.block-size (Mem.alloc m₂)) nx
                             (λ q → Data.Nat.Properties.<⇒≢ (Data.Nat.Properties.n<1+n nx) (trans q nxt₂)))
                          (trans (cong (λ a → AllocState.block-size a nx) al₂) sz)
              K = linkRun e₂ m₂ c i′ x₂ m₂e fz₂ (subst (cellLink <_) (sym sz₃) (Data.Nat.Properties.<-≤-trans (s≤s z≤n) w2)) (AsBut.a-hlt A₁)
              R7 : stepsS P (StepOut.N St + 1 + 5) σ₀ ≡ vstate frm bl cbody e₄ m₄ st
              R7 = trans (steps-+ (StepOut.N St + 1) 5 σ₀) (trans (cong (stepsS P 5) {x = stepsS P (StepOut.N St + 1) σ₀} {y = vstate frm bl brtC e₂ m₂ st} R2) (proj₁ K))
              r₆ : e₄ r ≡ e r
              r₆ = trans (set-miss e₃ m c′ r d-rm) (trans (set-miss e₂ t c′ r d-rt) r₂)
              x₆ : e₄ xN ≡ just (cellPtr i′)
              x₆ = trans (set-miss e₃ m c′ xN (λ q → d-mx (sym q))) (trans (set-miss e₂ t c′ xN (λ q → d-tx (sym q))) x₂)
              H₄ = writeHeapMem H₁ (cellLoc c cellLink) c′
              h₄ : ∀ l → LocState.heapMem (Mem.loc m₄) l ≡ H₄ l
              h₄ l = wh-cong (λ l′ → AsBut.a-heap A₁ l′) (cellLoc c cellLink) c′ l
              Q : Out e₄ m₄ (suc nx) x′ xs′
              Q = loop x′ xs′ is′ {i′} e₄ m₄ (suc nx) x₆ (trans (set-hit e₃ m c′) (cong (λ b → just (cellPtr (0 , b))) nxt₂))
                    (lseg-stable h₄ (map hw (x′ ∷ xs′)) (i′ ∷ is′)
                      (lseg-wo H₁ nx cellLink c′ (map hw (x′ ∷ xs′)) (i′ ∷ is′) bs′
                        (lseg-wo H₀ nx consHead (gw x) (map hw (x′ ∷ xs′)) (i′ ∷ is′) bs′ (refl , rest′))))
                    (below-suc (i′ ∷ is′) bs′)
                    (cong suc nxt₂)
                    (trans (cong (λ b → size-with wO b (AllocState.block-size (Mem.alloc m₂)) (suc nx)) nxt₂)
                           (size-with-new FS wO (suc nx) (AllocState.block-size (Mem.alloc m₂))))
                    (λ b le → trans (cong (λ a → AllocState.freed a b) al₂) (fz b (Data.Nat.Properties.≤-trans (Data.Nat.Properties.n≤1+n nx) le)))
                    oks′ (AsBut.a-hlt A₁)
          by []       (_ ∷ _) () _ _
          by (_ ∷ _)  []      () _ _
