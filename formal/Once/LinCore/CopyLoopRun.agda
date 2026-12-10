-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.CopyLoopRun — plan 0.157 S2 step 7, D513 (2): the list copy
-- loop's two LOOPS on the flat machine, by induction: down the spine
-- (`down-it` per node, `bottom-it` at the nil), the chain growing; back up
-- (`back-it` per node, `last-it` at the chain's first), the list restored
-- and its copy grown from the tail, post-order (`Core.Values.copy`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _∸_; _≤_; _<_; s≤s; z≤n; _⊔_)
import Data.Nat.Properties
import Data.List.Properties
import Once.LinCore.MoveCode
open import Data.Nat.Properties using (≤-trans; <-≤-trans; m≤n+m)
open import Data.List using (List; []; _∷_; _++_; length)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (tt)
open import Data.Bool using (true; false)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; cong)
open import Relation.Nullary using (¬_)
open import Function using (case_of_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base)
open import Once.CCC.Label using (LabelId)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
  using (StoredValue; SV-Tag; AbstractTrace; instr-ctrl; c-label; c-jmp; module LocState; module AllocState)
open import Once.Memory.HeapAddress using (HeapLocation; HeapRef; heap-loc; mkHeapRef)

module Once.LinCore.CopyLoopRun
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.Core.FlatTypes using (⟦_⟧b)
open import Once.LinCore.Image.Universe fmt bw using (Univ)
open import Once.LinCore.Core.Values fmt bw using (Id; serial; szμ)
open import Once.LinCore.Words fmt ans bw
open import Once.LinCore.CopySpine fmt ans bw
open import Once.LinCore.LowerSimL fmt ans bw using (module SimL)
open import Once.LinCore.CopyLoopSim fmt ans bw using (module Scratch; module Rounds)
open import Once.LinCore.CopyLoopBack fmt ans bw using (module Back)
open import Once.LinCore.CopyLoopLast fmt ans bw using (module Last)
open import Once.LinCore.Core.Values fmt bw using (MV; mmu; copy)
open import Data.List.Properties using (++-assoc)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Relation.Unary.Any using (here; there)
open import Once.LinCore.MoveCode using (mvSS)

module Run {FS : FrameSemantics} (U : Univ) (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
            (prog : AbstractTrace) {F} (l : LoopL F) (b : ℕ) (L : ℕ → LabelId) where
  open Rel {FS} U wordOf
  open Spine {FS} U wordOf
  open SimL {FS} U wordOf
  open Steps prog
  open Go using (g-keep)
  open Scratch b (wL l)
  open Rounds U wordOf prog l b L
  open import Once.LinCore.CopyLoop using (module Pieces; module Slots)
  open Pieces b (wL l)
  open Slots b (wL l)
  open import Once.LinCore.LowerSim fmt ans bw using (module Sim)
  open Sim {FS} U wordOf using (slots-frame; len-mvPS; len-mvSP)
  open import Once.LinCore.Moves {FS} using (Seg; Seg-++ˡ; slot; Fr; InFr; mkInFr; ln; Keep; keep-trans; module Keep; module RanW)
  open import Once.CCC.Machine.Flat using (module FlatMachine)
  open FlatMachine {FS} using (FlatState; find-label; module FlatState)
  open FlatState using (floc; falloc; fpc)
  open LocState using (heapMem; halted)
  open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
  open FlatStepsAPI {FS} using (FlatSteps-++)
  open Same

  module BK = Back U wordOf prog l b L
  module LS = Last U wordOf prog l b L

  -- a node's block, live and of the layer's size, below the counter
  Live : FlatState → ℕ → Set
  Live fs s = (wl ≤ AllocState.block-size (falloc fs) s) × (AllocState.freed (falloc fs) s ≡ false)
              × (s < AllocState.next-heap-ref (falloc fs))

  -- the chain's top
  topI : List (Id × El l) → Id
  topI []            = 0 , 0
  topI ((i , _) ∷ _) = i

  private
    loc-inj : ∀ {s s′ k k′} → heap-loc (mkHeapRef s) k ≡ heap-loc (mkHeapRef s′) k′ → s ≡ s′
    loc-inj refl = refl

    -- a block other than the written one's keeps its words
    kept-of : ∀ {rd rd′ : HeapLocation → Maybe W} i s
            → (∀ hl → (∀ k → k < wl → ¬ hl ≡ cellLoc i k) → rd′ hl ≡ rd hl) → ¬ s ≡ serial i → Kept rd rd′ s
    kept-of i s fr ne k = fr (heap-loc (mkHeapRef s) k) (λ k′ _ e → ne (loc-inj e))

    -- a block below the counter keeps its words
    kept-below : ∀ {rd rd′ : HeapLocation → Maybe W} n s
               → (∀ hl → HeapRef.ref-id (HeapLocation.heap-ref hl) < n → rd′ hl ≡ rd hl) → s < n → Kept rd rd′ s
    kept-below n s fr lt k = fr (heap-loc (mkHeapRef s) k) lt

  ----------------------------------------------------------------------
  -- THE LOOPS, over the code's blocks (`L 0` the round down's, `L 1` the
  -- bottom's, `L 2` the round back's, `L 3` the last's, `L 5` the end).
  ----------------------------------------------------------------------

  module Loops (X₀ X₂ X₃ X₅ : AbstractTrace) {o₀ o₁ o₂ o₃ o₅ : ℕ}
               (fl₀ : find-label prog (L 0) ≡ just o₀) (fl₁ : find-label prog (L 1) ≡ just o₁)
               (fl₂ : find-label prog (L 2) ≡ just o₂) (fl₃ : find-label prog (L 3) ≡ just o₃)
               (fl₅ : find-label prog (L 5) ≡ just o₅)
               (sD : Seg prog o₀ (Down ++ X₀))
               (s₁ : Seg prog o₁ (instr-ctrl (c-label (L 1)) ∷ rd c ++ new ++ BK.Back ++ X₂))
               (sB : Seg prog o₂ (BK.Back ++ X₂))
               (s₃ : Seg prog o₃ (instr-ctrl (c-label (L 3)) ∷ rd p ++ tag 1 ++ mvSS c q 1 ++ wr p ++ mvSS a q 1 ++ new
                                   ++ instr-ctrl (c-jmp (L 5)) ∷ X₃))
               (s₅ : Seg prog o₅ (instr-ctrl (c-label (L 5)) ∷ X₅)) where

    -- ★ where the loop down lands: at the bottom, the nil `d-nil` copied (block `n`), the chain `d-pre`
    record DownOut (n : ℕ) (fs fs′ : FlatState) (pre : List (Id × El l)) (C : MV (μt F)) : Set where
      field
        d-pre  : List (Id × El l)
        d-nil  : Id
        d-pad  : List W
        d-v    : rebuild l d-pre (mmu d-nil (nilV l)) ≡ rebuild l pre C
        d-c    : slot fs′ c ≡ just (cellPtr d-nil)
        d-p    : slot fs′ p ≡ just (cellPtr (topI d-pre))
        d-a    : slot fs′ a ≡ just (cellPtr (szμ F , n))
        d-len  : length d-pad ≡ wl ∸ 1
        d-at   : At (heapMem (floc fs′)) d-nil 0 (SV-Tag 0 ∷ d-pad)
        d-rv   : Rv (heapMem (floc fs′)) l d-pre
        d-cp   : At (heapMem (floc fs′)) (szμ F , n) 0 (SV-Tag 0 ∷ d-pad)
        d-next : AllocState.next-heap-ref (falloc fs′) ≡ suc n
        d-size : AllocState.block-size (falloc fs′) n ≡ 1 ⊔ wl
        d-heap : ∀ hl → (∀ s → s ∈ consSers l C → ∀ k → k < wl → ¬ hl ≡ heap-loc (mkHeapRef s) k)
                 → HeapRef.ref-id (HeapLocation.heap-ref hl) < n → heapMem (floc fs′) hl ≡ heapMem (floc fs) hl
        d-out  : ∀ z → Out z → slot fs′ z ≡ slot fs z
    open DownOut

    private
      live-al : ∀ fs fs′ {s} → falloc fs′ ≡ falloc fs → Live fs s → Live fs′ s
      live-al fs fs′ {s} e lv = subst (λ al → (wl ≤ AllocState.block-size al s) × (AllocState.freed al s ≡ false)
                                         × (s < AllocState.next-heap-ref al)) (sym e) lv

      fz-al : ∀ fs fs′ → falloc fs′ ≡ falloc fs
            → (∀ r → AllocState.next-heap-ref (falloc fs) ≤ r → AllocState.freed (falloc fs) r ≡ false)
            → (∀ r → AllocState.next-heap-ref (falloc fs′) ≤ r → AllocState.freed (falloc fs′) r ≡ false)
      fz-al fs fs′ e fz r le = subst (λ al → AllocState.freed al r ≡ false) (sym e) (fz r (subst (λ al → AllocState.next-heap-ref al ≤ r) e le))

      -- the chain one node longer
      rv-on : ∀ {rd rd′ : HeapLocation → Maybe W} i x pre → Rv rd l pre → (∀ s → s ∈ rsers l pre → Kept rd rd′ s)
            → At rd′ i 0 (SV-Tag 1 ∷ ew l x ++ cellPtr (topI pre) ∷ []) → Rv rd′ l ((i , x) ∷ pre)
      rv-on i x []              () k a
      rv-on i x ((j , y) ∷ pre) rv k a = a , rv-frame ((j , y) ∷ pre) k rv

    -- ★ THE LOOP DOWN, from a round's label to the bottom
    down-loop : ∀ {C} pre (fs : FlatState) (fu : ℕ) → length (sers l C) ≤ fu → Sp (heapMem (floc fs)) l C
              → Seg prog (fpc fs) (Down ++ X₀) → halted (floc fs) ≡ false → suc a ≤ Fr fs
              → slot fs c ≡ just (ptrOf C) → slot fs p ≡ just (cellPtr (topI pre))
              → Rv (heapMem (floc fs)) l pre → Dist (rsers l pre ++ sers l C)
              → (∀ s → s ∈ rsers l pre ++ sers l C → Live fs s)
              → (∀ r → AllocState.next-heap-ref (falloc fs) ≤ r → AllocState.freed (falloc fs) r ≡ false)
              → Σ FlatState λ fs′ → Go fs fs′ × Seg prog (fpc fs′) (BK.Back ++ X₂)
                  × DownOut (AllocState.next-heap-ref (falloc fs)) fs fs′ pre C
    down-loop pre fs fu fle (sp-nil {i = i} {pad = pad} len an) sgD h top ec ep rv ds lv fz =
      case LS.bottom-it fs _ (BK.Back ++ X₂) sgD fl₁ s₁ h top ec an len (fz _ Data.Nat.Properties.≤-refl) of λ where
        (fs₁ , G₁ , S₁ , nx₁ , sz₁ , a₁ , cp₁ , hp₁ , out₁ , c₁ , p₁) →
          fs₁ , G₁ , S₁ ,
          record { d-pre = pre ; d-nil = i ; d-pad = pad ; d-v = refl
                 ; d-c = trans c₁ ec ; d-p = trans p₁ ep ; d-a = a₁ ; d-len = len
                 ; d-at = At-frame {heapMem (floc fs)} {heapMem (floc fs₁)} {i} (kept-below n (serial i) hp₁ lt-i) an
                 ; d-rv = rv-frame pre (λ s m → kept-below n s hp₁ (proj₂ (proj₂ (lv s (∈-++⁺ˡ m))))) rv
                 ; d-cp = cp₁ ; d-next = nx₁ ; d-size = sz₁
                 ; d-heap = λ hl _ lt′ → hp₁ hl lt′ ; d-out = out₁ }
      where
        n = AllocState.next-heap-ref (falloc fs)
        lt-i : serial i < n
        lt-i = proj₂ (proj₂ (lv (serial i) (∈-++⁺ʳ (rsers l pre) (subst (serial i ∈_) (sym (sers-nil l i)) (here refl)))))
    down-loop pre fs zero fle (sp-cons {i = i} {x = x} {s = C′} ai spC′) sgD h top ec ep rv ds lv fz =
      ⊥-elim (no0 (subst (_≤ 0) (cong length (sers-cons l i x C′)) fle))
      where
        no0 : ∀ {m} → suc m ≤ 0 → ⊥
        no0 ()
    down-loop pre fs (suc fu) fle (sp-cons {i = i} {x = x} {s = C′} ai spC′) sgD h top ec ep rv ds lv fz =
      case down-it fs {o₀} {i} {topI pre} {x} {ptrOf C′} (Seg-++ˡ prog (fpc fs) Down X₀ sgD) fl₀ h top ec ep ai
                   (proj₁ lv-i) (proj₁ (proj₂ lv-i)) (proj₂ (proj₂ lv-i)) of λ where
        (fs₁ , G₁ , pc₁ , A₁ , c₁ , p₁ , at₁ , hf₁ , out₁) →
          let K₁ = g-keep G₁
              pre₁ = (i , x) ∷ pre
              kp : ∀ s → ¬ s ≡ serial i → Kept (heapMem (floc fs)) (heapMem (floc fs₁)) s
              kp s ne = kept-of i s hf₁ ne
              ds₁ : Dist (rsers l pre₁ ++ sers l C′)
              ds₁ = subst Dist (sym (++-assoc (rsers l pre) (serial i ∷ []) (sers l C′))) ds′
              mem : ∀ {s} → s ∈ rsers l pre₁ ++ sers l C′ → s ∈ rsers l pre ++ sers l (mmu i (consV l x C′))
              mem m = subst (λ z → _ ∈ rsers l pre ++ z) (sym (sers-cons l i x C′))
                        (subst (_ ∈_) (++-assoc (rsers l pre) (serial i ∷ []) (sers l C′)) m)
          in
          case down-loop pre₁ fs₁ fu (Data.Nat.Properties.≤-pred (subst (_≤ suc fu) (cong length (sers-cons l i x C′)) fle))
                 (sp-frame (λ s m → kp s (ne-C′ s m)) spC′)
                 (subst (λ z → Seg prog z (Down ++ X₀)) (sym pc₁) sD) (hk K₁ h) (subst (suc a ≤_) (sym (Keep.k-slots K₁)) top)
                 c₁ p₁ (rv-on i x pre rv (λ s m → kp s (ne-pre s m)) at₁) ds₁
                 (λ s m → live-al fs fs₁ A₁ (lv s (mem m))) (fz-al fs fs₁ A₁ fz) of λ where
            (fs₂ , G₂ , S₂ , D₂) →
              let nx : AllocState.next-heap-ref (falloc fs₁) ≡ AllocState.next-heap-ref (falloc fs)
                  nx = cong AllocState.next-heap-ref A₁ in
              fs₂ , go-trans G₁ G₂ , S₂ ,
              record { d-pre = d-pre D₂ ; d-nil = d-nil D₂ ; d-pad = d-pad D₂ ; d-v = d-v D₂
                     ; d-c = d-c D₂ ; d-p = d-p D₂
                     ; d-a = subst (λ m → slot fs₂ a ≡ just (cellPtr (szμ F , m))) nx (d-a D₂)
                     ; d-len = d-len D₂ ; d-at = d-at D₂ ; d-rv = d-rv D₂
                     ; d-cp = subst (λ m → At (heapMem (floc fs₂)) (szμ F , m) 0 (SV-Tag 0 ∷ d-pad D₂)) nx (d-cp D₂)
                     ; d-next = trans (d-next D₂) (cong suc nx)
                     ; d-size = subst (λ m → AllocState.block-size (falloc fs₂) m ≡ 1 ⊔ wl) nx (d-size D₂)
                     ; d-heap = λ hl ne lt′ →
                         trans (d-heap D₂ hl (λ s m → ne s (subst (s ∈_) (sym (consSers-cons l i x C′)) (there m)))
                                 (subst (_ <_) (sym nx) lt′))
                               (hf₁ hl (λ k k< e → ne (serial i) (subst (serial i ∈_) (sym (consSers-cons l i x C′)) (here refl)) k k< e))
                     ; d-out = λ z o → trans (d-out D₂ z o) (out₁ z o) }
      where
        ds′ : Dist (rsers l pre ++ serial i ∷ sers l C′)
        ds′ = subst (λ z → Dist (rsers l pre ++ z)) (sers-cons l i x C′) ds
        parts = dist-++ (rsers l pre) (serial i ∷ sers l C′) ds′
        ne-pre : ∀ s → s ∈ rsers l pre → ¬ s ≡ serial i
        ne-pre s m e = proj₂ (proj₂ parts) s m (here e)
        ne-C′ : ∀ s → s ∈ sers l C′ → ¬ s ≡ serial i
        ne-C′ s m e = proj₁ (proj₁ (proj₂ parts)) (subst (_∈ sers l C′) e m)
        lv-i : Live fs (serial i)
        lv-i = lv (serial i) (∈-++⁺ʳ (rsers l pre) (subst (serial i ∈_) (sym (sers-cons l i x C′)) (here refl)))

