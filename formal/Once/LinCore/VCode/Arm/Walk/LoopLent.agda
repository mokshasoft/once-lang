-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Walk.LoopLent — plan 0.159 arm 4 (rev) B2(c), lent: ★ THE LENT REVERSING WALK'S LOOP ON THE
-- MACHINE (`Lowering.AccWalkCode.listLent` at the push's build, bench/cata/hand/list-rev.s borrowed). Each round: a
-- fresh cell (the counter's block), the node's head and the accumulator stored in it, the accumulator the cell, the
-- node its link. The walked list is only read; the heap gains the fresh cells (`pushH`), each linked to the one
-- before, the first to the accumulator; the allocator is bumped once a cell (`alK`). The fresh cells and the
-- accumulator's chain are the answer's chain (`push-seg`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _<_; _≤_; z≤n; s≤s)
import Data.Nat
import Data.Nat.Properties
open import Data.List using (List; []; _∷_; map; length)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.List.Relation.Unary.AllPairs using ([]; _∷_)
open import Once.CCC.Machine.SavedFrames using (savedOf)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
open import Data.Maybe.Base using (Maybe; just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
import Relation.Binary.PropositionalEquality.Core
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

module Once.LinCore.VCode.Arm.Walk.LoopLent
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Data.List.Membership.Propositional using (_∈_)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Values fmt bw using (Id; serial)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; vblock; VCode; VIns; vld; vst; vmov; valloc; brt; ret; _⨾_; module Step; module Machine)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (cellLink)
open import Once.CCC.Codegen.AllocExpandRen using (ref-of)
open import Once.LinCore.VCode.Arm.Walk.CorePush fmt ans bw using (revOnto)
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Trace.Residue

module LL {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; cellLoc; cellPtr)
  open MemOps {FS} using (writeHeapMem)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; set)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepS; stepsS; blockAt; Susp)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-miss; set-hit)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P
    using (ldM; ld-step; st-step; stM; inb; wh-hit; wh-miss; allocM; alloc-step)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr P
    using (LSeg; nilW; mov-step; jump-eq; brt-step; step+; serials)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; VResR; tr-step; tr-+; steps-+)

  -- (the head's word in a cell: past the link)
  hd : ℕ
  hd = 1

  -- a fresh cell's block
  fresh : ℕ → Id
  fresh b = 0 , b

  -- ★ the heap with the fresh cells: the k-th at block `nx + k`, its head the k-th head, its link the cell before (the
  -- first's `y`)
  pushH : (HeapLocation → Maybe W) → ℕ → W → List W → HeapLocation → Maybe W
  pushH H nx y []       = H
  pushH H nx y (h ∷ hs) =
    pushH (writeHeapMem (writeHeapMem H (cellLoc (fresh nx) hd) h) (cellLoc (fresh nx) cellLink) y) (suc nx) (cellPtr (fresh nx)) hs

  -- …the accumulator at the end: the last fresh cell, or `y`
  lastF : ℕ → W → List W → W
  lastF nx y []       = y
  lastF nx y (h ∷ hs) = lastF (suc nx) (cellPtr (fresh nx)) hs

  -- …the fresh cells, first to last
  freshs : ℕ → List W → List Id
  freshs nx []       = []
  freshs nx (h ∷ hs) = fresh nx ∷ freshs (suc nx) hs

  -- …the allocator, bumped once a cell of two words
  alK : List W → AllocState {FS} → AllocState {FS}
  alK []       a = a
  alK (h ∷ hs) a = alK hs (record a { next-heap-ref = suc (AllocState.next-heap-ref a)
                                     ; block-size = size-with 2 (AllocState.next-heap-ref a) (AllocState.block-size a) })

  private
    tr-then : ∀ {N σ σ₁} → stepS P σ ≡ σ₁ → VResR σ → Tr N σ₁ → Tr (suc N) σ
    tr-then {N} e r t = tr-step r (subst (Tr N) (sym e) t)

  -- a write at a block apart from a segment's leaves it
  lseg-wo : ∀ (H : HeapLocation → Maybe W) b o y {x} hs is → All (λ j → serial j < b) is → LSeg H x hs is
          → LSeg (writeHeapMem H (cellLoc (fresh b) o) y) x hs is
  lseg-wo H b o y []       []       []       s = s
  lseg-wo H b o y (h ∷ hs) (j ∷ is) (d ∷ ds) (px , hh , n , hn , s) =
      px , trans (wh-miss H (cellLoc (fresh b) o) y (cellLoc j _) (λ e → Data.Nat.Properties.<⇒≢ d (sym (cong (ref-of {FS}) e)))) hh
    , n , trans (wh-miss H (cellLoc (fresh b) o) y (cellLoc j cellLink) (λ e → Data.Nat.Properties.<⇒≢ d (sym (cong (ref-of {FS}) e)))) hn
    , lseg-wo H b o y hs is ds s
  lseg-wo H b o y []       (_ ∷ _)  _        ()
  lseg-wo H b o y (_ ∷ _)  []       _        ()

  private
    below-suc : ∀ {b} is → All (λ j → serial j < b) is → All (λ j → serial j < suc b) is
    below-suc is ds = Data.List.Relation.Unary.All.map Data.Nat.Properties.m<n⇒m<1+n ds

    no10 : ¬ cellLink ≡ hd
    no10 ()

  -- ★★ the fresh cells, then the accumulator's chain: the heads reversed onto its heads
  push-seg : ∀ (H : HeapLocation → Maybe W) nx y hs {hsA isA} → LSeg H y hsA isA → All (λ j → serial j < nx) isA
           → LSeg (pushH H nx y hs) (lastF nx y hs) (revOnto hs hsA) (revOnto (freshs nx hs) isA)
  push-seg H nx y []       s _  = s
  push-seg H nx y (h ∷ hs) {hsA} {isA} s ds =
    push-seg H₂ (suc nx) (cellPtr (fresh nx)) hs
      (refl , hh₂ , y , wh-hit H₁ (cellLoc (fresh nx) cellLink) y
      , lseg-wo H₁ nx cellLink y hsA isA ds (lseg-wo H nx hd h hsA isA ds s))
      (Data.Nat.Properties.≤-refl ∷ below-suc isA ds)
    where
      H₁ = writeHeapMem H (cellLoc (fresh nx) hd) h
      H₂ = writeHeapMem H₁ (cellLoc (fresh nx) cellLink) y
      hh₂ : H₂ (cellLoc (fresh nx) hd) ≡ just h
      hh₂ = trans (wh-miss H₁ (cellLoc (fresh nx) cellLink) y (cellLoc (fresh nx) hd) (λ e → no10 (cong HeapLocation.heap-offset e)))
                  (wh-hit H (cellLoc (fresh nx) hd) h)

  -- ★ the fresh cells' writes are at their blocks alone
  push-miss : ∀ (H : HeapLocation → Maybe W) nx y hs hl → ref-of {FS} hl < nx → pushH H nx y hs hl ≡ H hl
  push-miss H nx y []       hl lt = refl
  push-miss H nx y (h ∷ hs) hl lt =
    trans (push-miss (writeHeapMem (writeHeapMem H (cellLoc (fresh nx) hd) h) (cellLoc (fresh nx) cellLink) y) (suc nx) (cellPtr (fresh nx)) hs hl
                     (Data.Nat.Properties.m<n⇒m<1+n lt))
      (trans (wh-miss (writeHeapMem H (cellLoc (fresh nx) hd) h) (cellLoc (fresh nx) cellLink) y hl (λ e → Data.Nat.Properties.<⇒≢ lt (sym (cong (ref-of {FS}) e))))
             (wh-miss H (cellLoc (fresh nx) hd) h hl (λ e → Data.Nat.Properties.<⇒≢ lt (sym (cong (ref-of {FS}) e)))))

  ------------------------------------------------------------------------
  -- the fresh cells' blocks and the allocator after the bumps
  ------------------------------------------------------------------------

  fresh-length : ∀ nx hs → length (serials (freshs nx hs)) ≡ length hs
  fresh-length nx []       = refl
  fresh-length nx (h ∷ hs) = cong suc (fresh-length (suc nx) hs)

  fresh-place : ∀ nx hs → map (λ b → (0 , b)) (serials (freshs nx hs)) ≡ freshs nx hs
  fresh-place nx []       = refl
  fresh-place nx (h ∷ hs) = cong (fresh nx ∷_) (fresh-place (suc nx) hs)

  fresh-above : ∀ nx hs → All (nx ≤_) (serials (freshs nx hs))
  fresh-above nx []       = []
  fresh-above nx (h ∷ hs) = Data.Nat.Properties.≤-refl ∷ Data.List.Relation.Unary.All.map Data.Nat.Properties.<⇒≤ (fresh-above (suc nx) hs)

  fresh-below : ∀ nx hs → All (_< length hs + nx) (serials (freshs nx hs))
  fresh-below nx []       = []
  fresh-below nx (h ∷ hs) =
    Data.Nat.Properties.m<n+m nx (s≤s z≤n)
    ∷ Data.List.Relation.Unary.All.map (λ {b} lt → subst (b <_) (Data.Nat.Properties.+-suc (length hs) nx) lt) (fresh-below (suc nx) hs)

  fresh-uniq : ∀ nx hs → Unique (serials (freshs nx hs))
  fresh-uniq nx []       = []
  fresh-uniq nx (h ∷ hs) =
    Data.List.Relation.Unary.All.map (λ {b} le e → Data.Nat.Properties.<-irrefl e le) (fresh-above (suc nx) hs) ∷ fresh-uniq (suc nx) hs

  -- the fresh cells' writes are at their blocks alone
  push-off : ∀ (H : HeapLocation → Maybe W) nx y hs hl → All (λ b → ¬ ref-of {FS} hl ≡ b) (serials (freshs nx hs)) → pushH H nx y hs hl ≡ H hl
  push-off H nx y []       hl []       = refl
  push-off H nx y (h ∷ hs) hl (d ∷ ds) =
    trans (push-off (writeHeapMem (writeHeapMem H (cellLoc (fresh nx) hd) h) (cellLoc (fresh nx) cellLink) y) (suc nx) (cellPtr (fresh nx)) hs hl ds)
      (trans (wh-miss (writeHeapMem H (cellLoc (fresh nx) hd) h) (cellLoc (fresh nx) cellLink) y hl (λ e → d (sym (cong (ref-of {FS}) e))))
             (wh-miss H (cellLoc (fresh nx) hd) h hl (λ e → d (sym (cong (ref-of {FS}) e)))))

  alK-next : ∀ hs a → AllocState.next-heap-ref (alK hs a) ≡ length hs + AllocState.next-heap-ref a
  alK-next []       a = refl
  alK-next (h ∷ hs) a = trans (alK-next hs _) (Data.Nat.Properties.+-suc (length hs) (AllocState.next-heap-ref a))

  alK-freed : ∀ hs a x → AllocState.freed (alK hs a) x ≡ AllocState.freed a x
  alK-freed []       a x = refl
  alK-freed (h ∷ hs) a x = alK-freed hs _ x

  -- (the allocator bumped, its freed blocks as they were: the stack's record update (`Stk.al`) is `alK` itself)
  alK-upd : ∀ hs a → record (alK hs a) { freed = AllocState.freed a } ≡ alK hs a
  alK-upd []       a = refl
  alK-upd (h ∷ hs) a = alK-upd hs _

  alK-size : ∀ hs a x → x < AllocState.next-heap-ref a → AllocState.block-size (alK hs a) x ≡ AllocState.block-size a x
  alK-size []       a x lt = refl
  alK-size (h ∷ hs) a x lt =
    trans (alK-size hs _ x (Data.Nat.Properties.m<n⇒m<1+n lt))
          (size-with-old FS 2 (AllocState.next-heap-ref a) (AllocState.block-size a) x (Data.Nat.Properties.<⇒≢ lt))

  -- a fresh cell is two words
  alK-fresh : ∀ hs a → All (λ b → AllocState.block-size (alK hs a) b ≡ 2) (serials (freshs (AllocState.next-heap-ref a) hs))
  alK-fresh []       a = []
  alK-fresh (h ∷ hs) a =
    trans (alK-size hs _ (AllocState.next-heap-ref a) (Data.Nat.Properties.n<1+n _)) (size-with-new FS 2 (AllocState.next-heap-ref a) (AllocState.block-size a))
    ∷ alK-fresh hs _

  alK-slots : ∀ hs a → AllocState.frame-slots (alK hs a) ≡ AllocState.frame-slots a
  alK-slots []       a = refl
  alK-slots (h ∷ hs) a = alK-slots hs _
  alK-marks : ∀ hs a → AllocState.marks (alK hs a) ≡ AllocState.marks a
  alK-marks []       a = refl
  alK-marks (h ∷ hs) a = alK-marks hs _
  alK-saved : ∀ hs a → AllocState.saved-frames (alK hs a) ≡ AllocState.saved-frames a
  alK-saved []       a = refl
  alK-saved (h ∷ hs) a = alK-saved hs _
  alK-savedOf : ∀ hs a → savedOf (alK hs a) ≡ savedOf a
  alK-savedOf hs a = Relation.Binary.PropositionalEquality.Core.cong₂ _,_ (alK-saved hs a) (alK-marks hs a)

  -- `x` the node, `t` its link, `m` the fresh cell, `h` the head, `acc` the accumulator (apart where one is written)
  module Loop (frm : ℕ) (bl : List (VBlock ℕ)) (st : List Susp) (x t m h acc : ℕ)
              (d-xm : ¬ x ≡ m) (d-mh : ¬ m ≡ h) (d-ah : ¬ acc ≡ h) (d-am : ¬ acc ≡ m) (d-xa : ¬ x ≡ acc) (d-xh : ¬ x ≡ h)
              (d-ax : ¬ acc ≡ x) (d-at : ¬ acc ≡ t)
              (b0 : blockAt bl 0 ≡ just (vblock [] (valloc m 2 ⨾ vld h x hd ⨾ vst m hd h ⨾ vst m cellLink acc ⨾ vmov acc m
                                                   ⨾ vld t x cellLink ⨾ vmov x t ⨾ brt x 1 [] 0 [])))
              (b1 : blockAt bl 1 ≡ just (vblock [] (ret (acc ∷ [])))) where
    entC bodyC retC : VCode ℕ
    entC  = brt x 1 [] 0 []
    bodyC = valloc m 2 ⨾ vld h x hd ⨾ vst m hd h ⨾ vst m cellLink acc ⨾ vmov acc m ⨾ vld t x cellLink ⨾ vmov x t ⨾ entC
    retC  = ret (acc ∷ [])

    -- ★★ THE LOOP: from the entry's branch to the `ret`, a fresh cell a node
    run : ∀ hs is (e : Env) mm {xw y} → e x ≡ just xw → e acc ≡ just y
        → LSeg (LocState.heapMem (Mem.loc mm)) xw hs is → All (λ j → serial j < AllocState.next-heap-ref (Mem.alloc mm)) is
        → (∀ b → AllocState.next-heap-ref (Mem.alloc mm) ≤ b → AllocState.freed (Mem.alloc mm) b ≡ false)
        → LocState.halted (Mem.loc mm) ≡ false
        → Σ ℕ λ N → Σ Env λ e′ → Σ Mem λ m′ → stepsS P N (vstate frm bl entC e mm st) ≡ vstate frm bl retC e′ m′ st
            × e′ acc ≡ just (lastF (AllocState.next-heap-ref (Mem.alloc mm)) y hs)
            × (∀ l → LocState.heapMem (Mem.loc m′) l ≡ pushH (LocState.heapMem (Mem.loc mm)) (AllocState.next-heap-ref (Mem.alloc mm)) y hs l)
            × Mem.alloc m′ ≡ alK hs (Mem.alloc mm) × LocState.halted (Mem.loc m′) ≡ false
            × LocState.ev-log (Mem.loc m′) ≡ LocState.ev-log (Mem.loc mm)
            × Tr N (vstate frm bl entC e mm st)
    run [] [] e mm ex ea refl _ _ hm =
      1 , e , mm , step+ 0 σE _ B refl , ea , (λ _ → refl) , refl , hm , refl , tr-then B (λ _ → tt) (λ _ ())
      where
        σE = vstate frm bl entC e mm st
        B : stepS P σE ≡ vstate frm bl retC e mm st
        B = trans (brt-step frm bl st x 1 [] 0 [] e mm ex refl hm) (jump-eq σE 1 [] b1 refl)
    run (hw ∷ hs) (i ∷ is) e mm {y = y} ex ea (refl , hh , n , hn , seg) (bi ∷ bs) fz hm =
      suc (suc (suc (suc (suc (suc (suc (suc (proj₁ R))))))))
      , proj₁ (proj₂ R) , proj₁ (proj₂ (proj₂ R))
      , step+ (suc (suc (suc (suc (suc (suc (suc (proj₁ R)))))))) σE σ0 B
         (step+ (suc (suc (suc (suc (suc (suc (proj₁ R))))))) σ0 σ1 A
          (step+ (suc (suc (suc (suc (suc (proj₁ R)))))) σ1 σ2 L1
           (step+ (suc (suc (suc (suc (proj₁ R))))) σ2 σ3 S1
            (step+ (suc (suc (suc (proj₁ R)))) σ3 σ4 S2
             (step+ (suc (suc (proj₁ R))) σ4 σ5 M1
              (step+ (suc (proj₁ R)) σ5 σ6 L2
               (step+ (proj₁ R) σ6 σ7 M2 (proj₁ (proj₂ (proj₂ (proj₂ R)))))))))))
      , proj₁ (proj₂ (proj₂ (proj₂ (proj₂ R))))
      , proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ R)))))
      , proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ R))))))
      , proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ R)))))))
      , proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ R))))))))
      , tr-then B (λ _ → tt) (tr-then A (λ _ → tt) (tr-then L1 (λ _ → tt) (tr-then S1 (λ _ → tt) (tr-then S2 (λ _ → tt)
          (tr-then M1 (λ _ → tt) (tr-then L2 (λ _ → tt) (tr-then M2 (λ _ → tt)
          (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ R))))))))))))))))
      where
        nx = AllocState.next-heap-ref (Mem.alloc mm)
        c = cellPtr (fresh nx)
        σE = vstate frm bl entC e mm st
        σ0 = vstate frm bl bodyC e mm st
        B : stepS P σE ≡ σ0
        B = trans (brt-step frm bl st x 1 [] 0 [] e mm ex refl hm) (jump-eq σE 0 [] b0 refl)
        -- the fresh cell
        e₁ = set e m c
        m₁ = allocM mm 2
        K1 = vld h x hd ⨾ vst m hd h ⨾ vst m cellLink acc ⨾ vmov acc m ⨾ vld t x cellLink ⨾ vmov x t ⨾ entC
        σ1 = vstate frm bl K1 e₁ m₁ st
        A : stepS P σ0 ≡ σ1
        A = alloc-step frm bl K1 st m 2 e mm hm
        -- the head
        x₁ : e₁ x ≡ just (cellPtr i)
        x₁ = trans (set-miss e m c x d-xm) ex
        e₂ = set e₁ h hw
        m₂ = ldM m₁ (cellPtr i) hw
        K2 = vst m hd h ⨾ vst m cellLink acc ⨾ vmov acc m ⨾ vld t x cellLink ⨾ vmov x t ⨾ entC
        σ2 = vstate frm bl K2 e₂ m₂ st
        L1 : stepS P σ1 ≡ σ2
        L1 = ld-step frm bl K2 st h x hd i e₁ m₁ x₁ hh hm
        -- the fresh cell filled
        c₂ : e₂ m ≡ just c
        c₂ = trans (set-miss e₁ h hw m d-mh) (set-hit e m c)
        fz₁ : AllocState.freed (Mem.alloc m₁) nx ≡ false
        fz₁ = fz nx Data.Nat.Properties.≤-refl
        sz₁ : AllocState.block-size (Mem.alloc m₁) nx ≡ 2
        sz₁ = size-with-new FS 2 nx (AllocState.block-size (Mem.alloc mm))
        m₃ = stM m₂ c hw (cellLoc (fresh nx) hd)
        K3 = vst m cellLink acc ⨾ vmov acc m ⨾ vld t x cellLink ⨾ vmov x t ⨾ entC
        σ3 = vstate frm bl K3 e₂ m₃ st
        S1 : stepS P σ2 ≡ σ3
        S1 = st-step frm bl K3 st m hd h (fresh nx) e₂ m₂ c₂ (set-hit e₁ h hw)
               (inb (Mem.alloc m₁) (fresh nx) hd fz₁ (subst (hd <_) (sym sz₁) (s≤s (s≤s z≤n)))) hm
        a₂ : e₂ acc ≡ just y
        a₂ = trans (set-miss e₁ h hw acc d-ah) (trans (set-miss e m c acc d-am) ea)
        m₄ = stM m₃ c y (cellLoc (fresh nx) cellLink)
        K4 = vmov acc m ⨾ vld t x cellLink ⨾ vmov x t ⨾ entC
        σ4 = vstate frm bl K4 e₂ m₄ st
        S2 : stepS P σ3 ≡ σ4
        S2 = st-step frm bl K4 st m cellLink acc (fresh nx) e₂ m₃ c₂ a₂
               (inb (Mem.alloc m₁) (fresh nx) cellLink fz₁ (subst (cellLink <_) (sym sz₁) (s≤s z≤n))) hm
        -- the accumulator the cell
        e₃ = set e₂ acc c
        K5 = vld t x cellLink ⨾ vmov x t ⨾ entC
        σ5 = vstate frm bl K5 e₃ m₄ st
        M1 : stepS P σ4 ≡ σ5
        M1 = mov-step frm bl K5 st acc m e₂ m₄ c₂ hm
        -- the node's link
        x₃ : e₃ x ≡ just (cellPtr i)
        x₃ = trans (set-miss e₂ acc c x d-xa) (trans (set-miss e₁ h hw x d-xh) x₁)
        H₀ = LocState.heapMem (Mem.loc mm)
        ne : ∀ o k → ¬ cellLoc (fresh nx) o ≡ cellLoc i k
        ne o k q = Data.Nat.Properties.<⇒≢ bi (sym (cong (ref-of {FS}) q))
        hn₄ : LocState.heapMem (Mem.loc m₄) (cellLoc i cellLink) ≡ just n
        H₁ = writeHeapMem H₀ (cellLoc (fresh nx) hd) hw
        hn₄ = trans (wh-miss H₁ (cellLoc (fresh nx) cellLink) y (cellLoc i cellLink) (ne cellLink cellLink))
                    (trans (wh-miss H₀ (cellLoc (fresh nx) hd) hw (cellLoc i cellLink) (ne hd cellLink)) hn)
        e₄ = set e₃ t n
        m₅ = ldM m₄ (cellPtr i) n
        K6 = vmov x t ⨾ entC
        σ6 = vstate frm bl K6 e₄ m₅ st
        L2 : stepS P σ5 ≡ σ6
        L2 = ld-step frm bl K6 st t x cellLink i e₃ m₄ x₃ hn₄ hm
        e₅ = set e₄ x n
        σ7 = vstate frm bl entC e₅ m₅ st
        M2 : stepS P σ6 ≡ σ7
        M2 = mov-step frm bl entC st x t e₄ m₅ (set-hit e₃ t n) hm
        R = run hs is e₅ m₅ {n} {c} (set-hit e₄ x n)
              (trans (set-miss e₄ x n acc d-ax) (trans (set-miss e₃ t n acc d-at) (set-hit e₂ acc c)))
              (lseg-wo H₁ nx cellLink y hs is bs (lseg-wo H₀ nx hd hw hs is bs seg))
              (below-suc is bs)
              (λ b le → fz b (Data.Nat.Properties.≤-trans (Data.Nat.Properties.n≤1+n nx) le))
              hm
