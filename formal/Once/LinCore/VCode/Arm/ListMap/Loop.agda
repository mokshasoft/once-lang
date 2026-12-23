-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.ListMap.Loop — plan 0.159 arm 5 (list-map) B2(c): ★ THE IN-PLACE MAP'S LOOP ON THE MACHINE
-- (`Lowering.ListWriteCode.plain`'s in-place function, block 1; bench/cata/hand/list-map.s's loop; `Arm.Walk.Loop`'s
-- form). From a cell of the list's segment: the step's code (any code that, at the cell, writes the cell's head the
-- step's word of the old one and changes nothing else but registers other than the node's and the first cell's:
-- `StepM`), the link loaded into `x`, the branch on it; at the segment's end, the end block. The heap is the segment
-- with each head rewritten (`mapH`), the links and every other word as they were: the segment of the new heads
-- (`lseg-map`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_)
import Data.Nat
open import Data.List using (List; []; _∷_; map)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
open import Data.List.Relation.Unary.AllPairs using ([]; _∷_)
import Data.List.Relation.Unary.Unique.Propositional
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
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState; AllocState; module MemOps)
open import Once.Memory.HeapAddress using (HeapLocation; module HeapLocation)

module Once.LinCore.VCode.Arm.ListMap.Loop
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Data.List.Membership.Propositional using (_∈_)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Values fmt bw using (Id; serial)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; vblock; VCode; VIns; vld; vmov; brt; _⨾_; module Step; module Machine)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (cellLink; module Lowering)
open import Once.CCC.Codegen.AllocExpandRen using (ref-of)
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Trace.Residue

module ML {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; cellLoc; cellPtr)
  open MemOps {FS} using (writeHeapMem)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; set)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepS; stepsS; blockAt; Susp)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-miss; set-hit)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (ldM; ld-step; wh-hit; wh-miss)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr P
    using (LSeg; lseg-stable; brt-step; jump-eq; step+; Cells; module Cells; serials)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; VResR; tr-step; tr-+; steps-+)
  open Lowering U ncty using (consHead; seqI)

  Heap : Set
  Heap = HeapLocation → Maybe W

  -- ★ the segment's heads rewritten, one by one
  mapH : Heap → List Id → List W → Heap
  mapH H (i ∷ is) (g ∷ gs) = mapH (writeHeapMem H (cellLoc i consHead) g) is gs
  {-# CATCHALL #-}
  mapH H _        _        = H

  ------------------------------------------------------------------------
  -- 1. The heap's facts
  ------------------------------------------------------------------------

  -- a cell's head is not its link
  head≢link : ∀ i j → ¬ cellLoc i consHead ≡ cellLoc j cellLink
  head≢link i j e = hl (cong HeapLocation.heap-offset e)
    where
      hl : ¬ consHead ≡ cellLink
      hl ()

  -- a write agrees where the heaps agree
  wh-cong : ∀ {H H′ : Heap} → (∀ l → H l ≡ H′ l) → ∀ hl y l → writeHeapMem H hl y l ≡ writeHeapMem H′ hl y l
  wh-cong {H} {H′} e hl y l = cong (MemOps.writeHeapMem-aux {FS} (Once.Memory.HeapAddress._≟HL_ hl l) ◂ y) (e l)
    where
      _◂_ : ∀ {A B C : Set} → (A → B → C) → B → A → C
      (f ◂ b) a = f a b

  mapH-cong : ∀ {H H′ : Heap} → (∀ l → H l ≡ H′ l) → ∀ is gs l → mapH H is gs l ≡ mapH H′ is gs l
  mapH-cong e (i ∷ is) (g ∷ gs) l = mapH-cong (wh-cong e (cellLoc i consHead) g) is gs l
  mapH-cong e []       gs       l = e l
  mapH-cong e (i ∷ is) []       l = e l

  -- the writes miss a word of no cell of theirs
  mapH-miss : ∀ (H : Heap) is gs hl → All (λ b → ¬ ref-of {FS} hl ≡ b) (serials is) → mapH H is gs hl ≡ H hl
  mapH-miss H []       gs       hl a        = refl
  mapH-miss H (i ∷ is) []       hl a        = refl
  mapH-miss H (i ∷ is) (g ∷ gs) hl (d ∷ ds) =
    trans (mapH-miss (writeHeapMem H (cellLoc i consHead) g) is gs hl ds)
          (wh-miss H (cellLoc i consHead) g hl (λ e → d (sym (cong (ref-of {FS}) e))))

  -- a write at another cell's head leaves a segment
  lseg-wrh : ∀ (H : Heap) i y {x} hs is → All (λ j → ¬ serial i ≡ serial j) is → LSeg H x hs is
           → LSeg (writeHeapMem H (cellLoc i consHead) y) x hs is
  lseg-wrh H i y []       []       []       s = s
  lseg-wrh H i y (h ∷ hs) (j ∷ is) (d ∷ ds) (px , hh , n , hn , s) =
      px , trans (wh-miss H (cellLoc i consHead) y (cellLoc j consHead) (λ e → d (cong (ref-of {FS}) e))) hh
    , n , trans (wh-miss H (cellLoc i consHead) y (cellLoc j cellLink) (head≢link i j)) hn
    , lseg-wrh H i y hs is ds s
  lseg-wrh H i y []       (_ ∷ _)  _        ()
  lseg-wrh H i y (_ ∷ _)  []       _        ()

  all-ser : ∀ {i} is → All (λ b → ¬ serial i ≡ b) (serials is) → All (λ j → ¬ serial i ≡ serial j) is
  all-ser []       []       = []
  all-ser {i} (j ∷ is) (d ∷ ds) = d ∷ all-ser {i} is ds

  -- an id's serial apart from the others', as a word's
  all-ref : ∀ {i} is → All (λ b → ¬ serial i ≡ b) (serials is) → ∀ o → All (λ b → ¬ ref-of {FS} (cellLoc i o) ≡ b) (serials is)
  all-ref []       []       o = []
  all-ref {i} (j ∷ is) (d ∷ ds) o = d ∷ all-ref {i} is ds o

  -- ★ the rewritten segment: the new heads, the same links
  lseg-map : ∀ {S : Set} (hw gw : S → W) (H : Heap) {x} xs is → Data.List.Relation.Unary.Unique.Propositional.Unique (serials is)
           → LSeg H x (map hw xs) is → LSeg (mapH H is (map gw xs)) x (map gw xs) is
  lseg-map hw gw H []       []       u s = s
  lseg-map hw gw H (x ∷ xs) (i ∷ is) (d ∷ u) (px , hh , n , hn , s) =
      px
    , trans (mapH-miss H′ is (map gw xs) (cellLoc i consHead) (all-ref {i} is d consHead)) (wh-hit H (cellLoc i consHead) (gw x))
    , n
    , trans (mapH-miss H′ is (map gw xs) (cellLoc i cellLink) (all-ref {i} is d cellLink))
            (trans (wh-miss H (cellLoc i consHead) (gw x) (cellLoc i cellLink) (head≢link i i)) hn)
    , lseg-map hw gw H′ xs is u (lseg-wrh H i (gw x) (map hw xs) is (all-ser {i} is d) s)
    where H′ = writeHeapMem H (cellLoc i consHead) (gw x)
  lseg-map hw gw H []       (_ ∷ _)  u ()
  lseg-map hw gw H (_ ∷ _)  []       u ()

  ------------------------------------------------------------------------
  -- 2. ★★ The loop
  ------------------------------------------------------------------------

  -- the memory as it was but for the heap, which is `H`
  record AsBut (m₀ m : Mem) (H : Heap) : Set where
    field
      a-heap : ∀ l → LocState.heapMem (Mem.loc m) l ≡ H l
      a-al   : Mem.alloc m ≡ Mem.alloc m₀
      a-hlt  : LocState.halted (Mem.loc m) ≡ false
      a-log  : LocState.ev-log (Mem.loc m) ≡ LocState.ev-log (Mem.loc m₀)
      a-flt  : LocState.faulted (Mem.loc m) ≡ LocState.faulted (Mem.loc m₀)
      a-lft  : LocState.left (Mem.loc m) ≡ LocState.left (Mem.loc m₀)

  -- `xN` the node, `r` the first cell (distinct)
  module Map (frm : ℕ) (bl : List (VBlock ℕ)) (st : List Susp) (xN r : ℕ) (stepC : List (VIns ℕ)) (drx : ¬ r ≡ xN)
             {S : Set} (hw gw : S → W) (Ok : S → Set) where

    -- a cell whose head may be written
    Live : AllocState {FS} → ℕ → Set
    Live al s = consHead Data.Nat.< AllocState.block-size al s × AllocState.freed al s ≡ false

    -- ★ the step's run: the cell's head the step's word, the node and the first cell where they were
    record StepOut (e : Env) (m : Mem) (k : VCode ℕ) (i : Id) (x : S) : Set where
      field
        N   : ℕ
        e′  : Env
        m′  : Mem
        run : stepsS P N (vstate frm bl (seqI stepC k) e m st) ≡ vstate frm bl k e′ m′ st
        x-e : e′ xN ≡ e xN
        r-e : e′ r ≡ e r
        asb : AsBut m m′ (writeHeapMem (LocState.heapMem (Mem.loc m)) (cellLoc i consHead) (gw x))
        tr  : Tr N (vstate frm bl (seqI stepC k) e m st)

    StepM : Set
    StepM = ∀ x → Ok x → ∀ (e : Env) m i nx k → e xN ≡ just (cellPtr i) → Live (Mem.alloc m) (serial i)
          → LocState.heapMem (Mem.loc m) (cellLoc i consHead) ≡ just (hw x)
          → LocState.heapMem (Mem.loc m) (cellLoc i cellLink) ≡ just nx
          → LocState.halted (Mem.loc m) ≡ false → StepOut e m k i x

    module Body (stepM : StepM) (eb : VCode ℕ)
                (bc : blockAt bl 1 ≡ just (vblock [] (seqI stepC (vld xN xN cellLink ⨾ brt xN 2 [] 1 []))))
                (be : blockAt bl 2 ≡ just (vblock [] eb)) where
      brtC cont cbody : VCode ℕ
      brtC  = brt xN 2 [] 1 []
      cont  = vld xN xN cellLink ⨾ brtC
      cbody = seqI stepC cont

      record Out (e : Env) (m : Mem) (is : List Id) (xs : List S) : Set where
        field
          N   : ℕ
          e′  : Env
          m′  : Mem
          run : stepsS P N (vstate frm bl cbody e m st) ≡ vstate frm bl eb e′ m′ st
          r-e : e′ r ≡ e r
          asb : AsBut m m′ (mapH (LocState.heapMem (Mem.loc m)) is (map gw xs))
          tr  : Tr N (vstate frm bl cbody e m st)

      -- ★ THE LOOP: from a cell of the segment to the end block, every head rewritten
      loop : ∀ xs is {x i} (e : Env) m → e xN ≡ just (cellPtr i)
           → LSeg (LocState.heapMem (Mem.loc m)) (cellPtr i) (map hw (x ∷ xs)) (i ∷ is)
           → Data.List.Relation.Unary.Unique.Propositional.Unique (serials (i ∷ is))
           → All Ok (x ∷ xs) → All (Live (Mem.alloc m)) (serials (i ∷ is))
           → LocState.halted (Mem.loc m) ≡ false → Out e m (i ∷ is) (x ∷ xs)
      loop xs is {x} {i} e m ex (_ , hh , n , hn , seg) u (ok ∷ oks) (lv ∷ lvs) hm = by xs is seg u oks lvs
        where
          H₀ = LocState.heapMem (Mem.loc m)
          St = stepM x ok e m i n cont ex lv hh hn hm
          e₁ = StepOut.e′ St
          m₁ = StepOut.m′ St
          A₁ = StepOut.asb St
          H₁ = writeHeapMem H₀ (cellLoc i consHead) (gw x)
          e₂ = set e₁ xN n
          m₂ = ldM m₁ (cellPtr i) n
          x₁ : e₁ xN ≡ just (cellPtr i)
          x₁ = trans (StepOut.x-e St) ex
          σ₀ = vstate frm bl cbody e m st
          σ₁ = vstate frm bl cont e₁ m₁ st
          σ₂ = vstate frm bl brtC e₂ m₂ st
          L : stepS P σ₁ ≡ σ₂
          L = ld-step frm bl brtC st xN xN cellLink i e₁ m₁ x₁
                (trans (AsBut.a-heap A₁ _) (trans (wh-miss H₀ (cellLoc i consHead) (gw x) (cellLoc i cellLink) (head≢link i i)) hn))
                (AsBut.a-hlt A₁)
          R2 : stepsS P (StepOut.N St + 1) σ₀ ≡ σ₂
          R2 = trans (steps-+ (StepOut.N St) 1 σ₀) (trans (cong (stepsS P 1) (StepOut.run St)) (step+ 0 σ₁ σ₂ L refl))
          A₂ : AsBut m m₂ H₁
          A₂ = record { a-heap = AsBut.a-heap A₁ ; a-al = AsBut.a-al A₁ ; a-hlt = AsBut.a-hlt A₁ ; a-log = AsBut.a-log A₁
                      ; a-flt = AsBut.a-flt A₁ ; a-lft = AsBut.a-lft A₁ }
          r₂ : e₂ r ≡ e r
          r₂ = trans (set-miss e₁ xN n r drx) (StepOut.r-e St)
          tr2 : Tr (StepOut.N St + 1) σ₀
          tr2 = tr-+ (StepOut.tr St) (subst (Tr 1) (sym (StepOut.run St)) (tr-step (λ _ → tt) (subst (Tr 0) (sym L) (λ _ ()))))

          by : ∀ xs is → LSeg H₀ n (map hw xs) is → Data.List.Relation.Unary.Unique.Propositional.Unique (serials (i ∷ is))
             → All Ok xs → All (Live (Mem.alloc m)) (serials is) → Out e m (i ∷ is) (x ∷ xs)
          by [] [] refl u′ _ _ = record
            { N = (StepOut.N St + 1 + 1) ; e′ = e₂ ; m′ = m₂
            ; run = trans (steps-+ (StepOut.N St + 1) 1 σ₀) (trans (cong (stepsS P 1) R2) (step+ 0 σ₂ _ B refl))
            ; r-e = r₂ ; asb = A₂
            ; tr = tr-+ tr2 (subst (Tr 1) (sym R2) (tr-step (λ _ → tt) (subst (Tr 0) (sym B) (λ _ ()))))
            }
            where
              B : stepS P σ₂ ≡ vstate frm bl eb e₂ m₂ st
              B = trans (brt-step frm bl st xN 2 [] 1 [] e₂ m₂ (set-hit e₁ xN n) refl (AsBut.a-hlt A₁)) (jump-eq σ₂ 2 [] be refl)
          by (x′ ∷ xs′) (i′ ∷ is′) (px′ , rest′) (d ∷ u′) oks′ lvs′ = record
            { N = (StepOut.N St + 1 + 1) + Out.N Q ; e′ = Out.e′ Q ; m′ = Out.m′ Q
            ; run = trans (steps-+ ((StepOut.N St + 1 + 1)) (Out.N Q) σ₀) (trans (cong (stepsS P (Out.N Q)) R3) (Out.run Q))
            ; r-e = trans (Out.r-e Q) r₂
            ; asb = record
                { a-heap = λ l → trans (AsBut.a-heap (Out.asb Q) l)
                                       (mapH-cong (λ l′ → AsBut.a-heap A₂ l′) (i′ ∷ is′) (map gw (x′ ∷ xs′)) l)
                ; a-al = trans (AsBut.a-al (Out.asb Q)) (AsBut.a-al A₂) ; a-hlt = AsBut.a-hlt (Out.asb Q)
                ; a-log = trans (AsBut.a-log (Out.asb Q)) (AsBut.a-log A₂)
                ; a-flt = trans (AsBut.a-flt (Out.asb Q)) (AsBut.a-flt A₂)
                ; a-lft = trans (AsBut.a-lft (Out.asb Q)) (AsBut.a-lft A₂) }
            ; tr = tr-+ (tr-+ tr2 (subst (Tr 1) (sym R2) (tr-step (λ _ → tt) (subst (Tr 0) (sym B) (λ _ ())))))
                        (subst (Tr (Out.N Q)) (sym R3) (Out.tr Q))
            }
            where
              B : stepS P σ₂ ≡ vstate frm bl cbody e₂ m₂ st
              ex₂ : e₂ xN ≡ just (cellPtr i′)
              ex₂ = trans (set-hit e₁ xN n) (cong just px′)
              B = trans (brt-step frm bl st xN 2 [] 1 [] e₂ m₂ ex₂ refl (AsBut.a-hlt A₁)) (jump-eq σ₂ 1 [] bc refl)
              R3 : stepsS P ((StepOut.N St + 1 + 1)) σ₀ ≡ vstate frm bl cbody e₂ m₂ st
              R3 = trans (steps-+ (StepOut.N St + 1) 1 σ₀) (trans (cong (stepsS P 1) R2) (step+ 0 σ₂ _ B refl))
              Q : Out e₂ m₂ (i′ ∷ is′) (x′ ∷ xs′)
              Q = loop xs′ is′ {x′} {i′} e₂ m₂ ex₂
                    (lseg-stable (λ l → AsBut.a-heap A₂ l) (map hw (x′ ∷ xs′)) (i′ ∷ is′)
                      (lseg-wrh H₀ i (gw x) (map hw (x′ ∷ xs′)) (i′ ∷ is′) (all-ser {i} (i′ ∷ is′) d) (refl , rest′)))
                    u′ oks′ (subst (λ al → All (Live al) (serials (i′ ∷ is′))) (sym (AsBut.a-al A₂)) lvs′) (AsBut.a-hlt A₁)
          by []       (_ ∷ _) () _ _ _
          by (_ ∷ _)  []      () _ _ _
