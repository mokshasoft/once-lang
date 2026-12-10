-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.CopyLoopAll — plan 0.157 S2 step 7, D513 (2): the list copy
-- loop, WHOLE, on the flat machine: from the entry (an empty list copied at
-- once; else the head marked, the loop down, the loop back) to the end. The
-- copy is `Core.Values.copy`'s (post-order, fresh cells from the counter), and
-- the lent list is RESTORED: every block below the counter holds what it
-- did (its nodes' words are their value's, read from the spine at the
-- start and at the end; every other word was never written).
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

module Once.LinCore.CopyLoopAll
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

module AllM {FS : FrameSemantics} (U : Univ) (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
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

  open import Data.List.Membership.DecPropositional Data.Nat._≟_ using (_∈?_)
  open import Relation.Nullary using (yes; no)
  open import Once.LinCore.CopyLoopRun fmt ans bw using (module Run)
  open import Once.LinCore.CopyLoopUp fmt ans bw using (module UpM)
  open import Once.LinCore.CopyLoopHead fmt ans bw using (module Head)
  open Run U wordOf prog l b L using (Live; topI; module Loops)
  open UpM U wordOf prog l b L using (module Up)
  module BK = Back U wordOf prog l b L
  module HD = Head U wordOf prog l b L

  private
    live-al : ∀ fs fs′ {s} → falloc fs′ ≡ falloc fs → Live fs s → Live fs′ s
    live-al fs fs′ {s} e lv = subst (λ al → (wl ≤ AllocState.block-size al s) × (AllocState.freed al s ≡ false)
                                          × (s < AllocState.next-heap-ref al)) (sym e) lv

    unfr-keep : ∀ {fs fs′ r} → Keep [] fs fs′ → AllocState.freed (falloc fs) r ≡ false → AllocState.freed (falloc fs′) r ≡ false
    unfr-keep {fs} {fs′} {r} K e = no-true (AllocState.freed (falloc fs′) r) refl
      where
        tf : true ≡ false → ⊥
        tf ()
        no-true : ∀ v → AllocState.freed (falloc fs′) r ≡ v → v ≡ false
        no-true false _  = refl
        no-true true  e′ = case Keep.k-unfr K r e′ of λ where
          (inj₁ t) → ⊥-elim (tf (trans (sym t) e))
          (inj₂ ())

    live-keep : ∀ {fs fs′ s} → Keep [] fs fs′ → Live fs s → Live fs′ s
    live-keep {fs} {fs′} {s} K (bs , nf , lt) =
      subst (wl ≤_) (sym (Keep.k-size K s lt)) bs , unfr-keep K nf , <-≤-trans lt (Keep.k-next K)

    fz-keep : ∀ {fs fs′} → Keep [] fs fs′
            → (∀ r → AllocState.next-heap-ref (falloc fs) ≤ r → AllocState.freed (falloc fs) r ≡ false)
            → (∀ r → AllocState.next-heap-ref (falloc fs′) ≤ r → AllocState.freed (falloc fs′) r ≡ false)
    fz-keep K fz r le = unfr-keep K (fz r (≤-trans (Keep.k-next K) le))

    loc-inj : ∀ {s s′ k k′} → heap-loc (mkHeapRef s) k ≡ heap-loc (mkHeapRef s′) k′ → s ≡ s′
    loc-inj refl = refl

    off-inj : ∀ {s s′ k k′} → heap-loc (mkHeapRef s) k ≡ heap-loc (mkHeapRef s′) k′ → k ≡ k′
    off-inj refl = refl

    one : ∀ {n r} → n ≤ r → r < suc n → r ≡ n
    one le lt′ = Data.Nat.Properties.≤-antisym (Data.Nat.Properties.≤-pred lt′) le

  ----------------------------------------------------------------------
  -- ★ THE WHOLE COPY, over the code's blocks: the entry (its own segment),
  -- `L 0`…`L 5` at their labels, `X₅` the code after.
  ----------------------------------------------------------------------

  module All (e : ℕ) (X₀ X₂ X₃ X₅ : AbstractTrace) {o₀ o₁ o₂ o₃ o₄ o₅ : ℕ}
             (fl₀ : find-label prog (L 0) ≡ just o₀) (fl₁ : find-label prog (L 1) ≡ just o₁)
             (fl₂ : find-label prog (L 2) ≡ just o₂) (fl₃ : find-label prog (L 3) ≡ just o₃)
             (fl₄ : find-label prog (L 4) ≡ just o₄) (fl₅ : find-label prog (L 5) ≡ just o₅)
             (sD : Seg prog o₀ (Down ++ X₀))
             (s₁ : Seg prog o₁ (instr-ctrl (c-label (L 1)) ∷ rd c ++ new ++ BK.Back ++ X₂))
             (sB : Seg prog o₂ (BK.Back ++ X₂))
             (s₃ : Seg prog o₃ (instr-ctrl (c-label (L 3)) ∷ rd p ++ tag 1 ++ mvSS c q 1 ++ wr p ++ mvSS a q 1 ++ new
                                 ++ instr-ctrl (c-jmp (L 5)) ∷ X₃))
             (s₄ : Seg prog o₄ (instr-ctrl (c-label (L 4)) ∷ rd c ++ new ++ instr-ctrl (c-label (L 5)) ∷ X₅))
             (s₅ : Seg prog o₅ (instr-ctrl (c-label (L 5)) ∷ X₅))
             (uniq₅ : ∀ q′ → Seg prog q′ (instr-ctrl (c-label (L 5)) ∷ []) → q′ ≡ o₅) where
    open Loops X₀ X₂ X₃ X₅ fl₀ fl₁ fl₂ fl₃ fl₅ sD s₁ sB s₃ s₅ using (down-loop; DownOut; module DownOut)
    open Up X₂ X₃ X₅ fl₂ fl₃ fl₅ sB s₃ s₅ using (back-loop)

    Entry : AbstractTrace
    Entry = mvSS e c 1 ++ br c (L 4) ++ rd c ++ mvSS c p 1 ++ mvSS q c 1 ++ tag 0 ++ wr p ++ Down ++ X₀

    copy-all : ∀ (fs : FlatState) {V : MV (μt F)}
             → Seg prog (fpc fs) Entry → halted (floc fs) ≡ false → suc a ≤ Fr fs → e < b
             → slot fs e ≡ just (ptrOf V) → Sp (heapMem (floc fs)) l V → Dist (sers l V)
             → (∀ s → s ∈ sers l V → Live fs s)
             → (∀ r → AllocState.next-heap-ref (falloc fs) ≤ r → AllocState.freed (falloc fs) r ≡ false)
             → let n₀ = AllocState.next-heap-ref (falloc fs) in
               Σ FlatState λ fs′ → Go fs fs′ × Seg prog (fpc fs′) X₅ × fpc fs′ ≡ suc o₅
                 × slot fs′ a ≡ just (ptrOf (proj₁ (copy V n₀))) × Sp (heapMem (floc fs′)) l (proj₁ (copy V n₀))
                 × AllocState.next-heap-ref (falloc fs′) ≡ proj₁ (proj₂ (copy V n₀))
                 × (∀ r → n₀ ≤ r → r < AllocState.next-heap-ref (falloc fs′) → AllocState.block-size (falloc fs′) r ≡ 1 ⊔ wl)
                 × (∀ hl → HeapRef.ref-id (HeapLocation.heap-ref hl) < n₀ → heapMem (floc fs′) hl ≡ heapMem (floc fs) hl)
                 × (∀ z → Out z → slot fs′ z ≡ slot fs z)
    copy-all fs s₀ h top e<b ee (sp-nil {i = i} {pad = pad} len an) ds lv fz =
      case HD.empty-it fs e {i} {o₄} {pad} _ (instr-ctrl (c-label (L 5)) ∷ X₅) s₀ fl₄ s₄ h top e<b ee an len
                       (fz _ Data.Nat.Properties.≤-refl) of λ where
        (fs₁ , G₁ , S₁ , nx₁ , sz₁ , a₁ , cp₁ , hp₁ , out₁) →
          case lab1 fs₁ (L 5) (proj₁ S₁ , tt) (hk (g-keep G₁) h) of λ where
            (fs₂ , st₂ , SS₂ , sl₂ , _) →
              let cn = copy-nil l i n₀
                  H₂ = Same.s-heap SS₂ ; A₂ = Same.s-alloc SS₂ in
              fs₂ , go-trans G₁ (go 1 st₂ (Same.s-keep SS₂))
              , subst (λ z → Seg prog z X₅) (sym (Same.s-pc SS₂)) (proj₂ S₁)
              , trans (Same.s-pc SS₂) (cong suc (uniq₅ (fpc fs₁) (proj₁ S₁ , tt)))
              , trans (sl₂ a) (trans a₁ (cong (λ z → just (ptrOf z)) (sym (proj₁ cn))))
              , subst (Sp (heapMem (floc fs₂)) l) (sym (proj₁ cn))
                  (sp-nil len (subst (λ m → At m (szμ F , n₀) 0 (SV-Tag 0 ∷ pad)) (sym H₂) cp₁))
              , trans (cong AllocState.next-heap-ref A₂) (trans nx₁ (sym (proj₂ cn)))
              , (λ r le lt′ → trans (cong (λ al → AllocState.block-size al r) A₂)
                                (subst (λ m → AllocState.block-size (falloc fs₁) m ≡ 1 ⊔ wl)
                                       (sym (one le (subst (r <_) (trans (cong AllocState.next-heap-ref A₂) nx₁) lt′))) sz₁))
              , (λ hl lt′ → trans (cong (λ m → m hl) H₂) (hp₁ hl lt′))
              , (λ z o → trans (sl₂ z) (out₁ z o))
      where
        n₀ = AllocState.next-heap-ref (falloc fs)
    copy-all fs s₀ h top e<b ee sp₀@(sp-cons {i = i} {x = x} {s = C′} ai spC′) ds lv fz =
      case HD.head-it fs e {i} {x} {ptrOf C′} (Down ++ X₀) s₀ h top e<b ee ai
                      (proj₁ lv-i) (proj₁ (proj₂ lv-i)) (proj₂ (proj₂ lv-i)) of λ where
        (fs₁ , G₁ , S₁ , A₁ , c₁ , p₁ , at₁ , hf₁ , out₁) →
          let K₁ = g-keep G₁
              spC′₁ = sp-frame (λ s m k → hf₁ (heap-loc (mkHeapRef s) k) (λ k′ _ eq → neC′ s m (loc-inj eq))) spC′
              lv₁ = λ s m → live-al fs fs₁ A₁ (lv s (subst (s ∈_) (sym (sers-cons l i x C′)) m))
              fz₁ = λ r le → subst (λ al → AllocState.freed al r ≡ false) (sym A₁)
                               (fz r (subst (λ al → AllocState.next-heap-ref al ≤ r) A₁ le))
          in
          case down-loop ((i , x) ∷ []) fs₁ (length (sers l C′)) Data.Nat.Properties.≤-refl spC′₁ S₁ (hk K₁ h)
                 (subst (suc a ≤_) (sym (Keep.k-slots K₁)) top) c₁ p₁ (ptrOf C′ , at₁) ds′ lv₁ fz₁ of λ where
            (fs₂ , G₂ , S₂ , D) →
              let K₂ = keep-trans K₁ (g-keep G₂)
                  n₁ : AllocState.next-heap-ref (falloc fs₁) ≡ n₀
                  n₁ = cong AllocState.next-heap-ref A₁
                  pre = DownOut.d-pre D
                  nil = mmu (DownOut.d-nil D) (nilV l)
                  cn = copy-nil l (DownOut.d-nil D) n₀
                  vEq : rebuild l pre nil ≡ mmu i (consV l x C′)
                  vEq = DownOut.d-v D
                  memV : ∀ {s} → s ∈ rsers l pre ++ sers l nil → s ∈ sers l (mmu i (consV l x C′))
                  memV m = subst (_ ∈_) (cong (sers l) vEq) (subst (_ ∈_) (sym (sers-rebuild l pre nil)) m)
                  nx₂ : AllocState.next-heap-ref (falloc fs₂) ≡ proj₁ (proj₂ (copy nil n₀))
                  nx₂ = trans (DownOut.d-next D) (trans (cong suc n₁) (sym (proj₂ cn)))
                  a₂ = trans (subst (λ m → slot fs₂ a ≡ just (cellPtr (szμ F , m))) n₁ (DownOut.d-a D))
                             (cong (λ z → just (ptrOf z)) (sym (proj₁ cn)))
                  spCN = subst (Sp (heapMem (floc fs₂)) l) (sym (proj₁ cn))
                           (sp-nil (DownOut.d-len D) (subst (λ m → At (heapMem (floc fs₂)) (szμ F , m) 0 (SV-Tag 0 ∷ DownOut.d-pad D)) n₁ (DownOut.d-cp D)))
                  ds₂ = subst Dist (sers-rebuild l pre nil) (subst (λ v → Dist (sers l v)) (sym vEq) ds)
              in
              case back-loop n₀ pre (length pre) Data.Nat.Properties.≤-refl {nil} fs₂ S₂ (hk K₂ h)
                     (subst (suc a ≤_) (sym (Keep.k-slots K₂)) top) (DownOut.d-p D) (DownOut.d-c D) a₂ (DownOut.d-rv D)
                     (sp-nil (DownOut.d-len D) (DownOut.d-at D)) spCN nx₂ ds₂
                     (λ s m → live-keep K₂ (lv s (memV (∈-++⁺ˡ m)))) (λ s m → proj₂ (proj₂ (lv s (memV m)))) (fz-keep K₂ fz) of λ where
                (fs₃ , G₃ , S₃ , pc₃ , spV , spCp , a₃ , nx₃ , sz₃ , hf₃ , out₃) →
                  let spV₃ = subst (Sp (heapMem (floc fs₃)) l) vEq spV
                      nx₂′ = trans nx₂ (proj₂ cn)
                      n₀≤₂ : n₀ ≤ AllocState.next-heap-ref (falloc fs₂)
                      n₀≤₂ = subst (n₀ ≤_) (sym nx₂′) (Data.Nat.Properties.n≤1+n n₀)
                      ⊆pre : ∀ {s} → s ∈ rsers l pre → s ∈ consSers l (mmu i (consV l x C′))
                      ⊆pre {s} m = subst (λ v → s ∈ consSers l v) vEq
                                 (subst (s ∈_) (sym (consSers-rebuild l pre nil))
                                   (subst (λ z → s ∈ rsers l pre ++ z) (sym (consSers-nil l (DownOut.d-nil D)))
                                     (∈-++⁺ˡ {ys = []} m)))
                      notW→ : ∀ hl → (∀ s → s ∈ consSers l (mmu i (consV l x C′)) → ∀ k′ → k′ < wl → ¬ hl ≡ heap-loc (mkHeapRef s) k′)
                            → HeapRef.ref-id (HeapLocation.heap-ref hl) < n₀ → heapMem (floc fs₃) hl ≡ heapMem (floc fs) hl
                      notW→ hl nw lt′ =
                        trans (hf₃ hl (λ s m k′ k′< eq → nw s (⊆pre m) k′ k′< eq) (<-≤-trans lt′ n₀≤₂))
                          (trans (DownOut.d-heap D hl (λ s m k′ k′< eq → nw s (⊆C′ m) k′ k′< eq) (subst (_ <_) (sym n₁) lt′))
                                 (hf₁ hl (λ k′ k′< eq → nw (serial i) here-in k′ k′< eq)))
                  in
                  fs₃ , go-trans G₁ (go-trans G₂ G₃) , S₃ , pc₃
                  , subst (λ v → slot fs₃ a ≡ just (ptrOf (proj₁ (copy v n₀)))) vEq a₃
                  , subst (λ v → Sp (heapMem (floc fs₃)) l (proj₁ (copy v n₀))) vEq spCp
                  , subst (λ v → AllocState.next-heap-ref (falloc fs₃) ≡ proj₁ (proj₂ (copy v n₀))) vEq nx₃
                  , (λ r le lt′ → case Data.Nat.Properties.m≤n⇒m<n∨m≡n le of λ where
                       (inj₁ n<r) → sz₃ r (subst (_≤ r) (sym nx₂′) n<r) lt′
                       (inj₂ refl) → trans (Keep.k-size (g-keep G₃) n₀ (subst (n₀ <_) (sym nx₂′) (Data.Nat.Properties.n<1+n n₀)))
                                           (subst (λ m → AllocState.block-size (falloc fs₂) m ≡ 1 ⊔ wl) n₁ (DownOut.d-size D)))
                  , (λ hl lt′ → restore hl lt′ spV₃ (notW→ hl))
                  , (λ z o → trans (out₃ z o) (trans (DownOut.d-out D z o) (out₁ z o)))
      where
        n₀ = AllocState.next-heap-ref (falloc fs)
        V = mmu i (consV l x C′)
        ds′ : Dist (serial i ∷ sers l C′)
        ds′ = subst Dist (sers-cons l i x C′) ds
        neC′ : ∀ s → s ∈ sers l C′ → ¬ s ≡ serial i
        neC′ s m e′ = proj₁ ds′ (subst (_∈ sers l C′) e′ m)
        lv-i = lv (serial i) (subst (serial i ∈_) (sym (sers-cons l i x C′)) (here refl))
        here-in : serial i ∈ consSers l V
        here-in = subst (serial i ∈_) (sym (consSers-cons l i x C′)) (here refl)
        ⊆C′ : ∀ {s} → s ∈ consSers l C′ → s ∈ consSers l V
        ⊆C′ m = subst (_ ∈_) (sym (consSers-cons l i x C′)) (there m)
        -- ★ the lent list restored: a node's word is its value's (both spines), any other never written
        restore : ∀ {rd} hl → HeapRef.ref-id (HeapLocation.heap-ref hl) < n₀ → Sp rd l V
                → ((∀ s → s ∈ consSers l V → ∀ k′ → k′ < wl → ¬ hl ≡ heap-loc (mkHeapRef s) k′)
                   → HeapRef.ref-id (HeapLocation.heap-ref hl) < n₀ → rd hl ≡ heapMem (floc fs) hl)
                → rd hl ≡ heapMem (floc fs) hl
        restore {rd} hl lt′ spE fr = case r ∈? consSers l V of λ where
            (yes m) → case k Data.Nat.<? wl of λ where
              (yes k<) → sym (sp-agree sp₀ spE r m k k<)
              (no ¬k<) → fr (λ s m′ k′ k′< eq → ¬k< (subst (_< wl) (sym (off-inj eq)) k′<)) lt′
            (no ¬m) → fr (λ s m′ k′ k′< eq → ¬m (subst (_∈ consSers l V) (sym (loc-inj eq)) m′)) lt′
          where
            r = HeapRef.ref-id (HeapLocation.heap-ref hl)
            k = HeapLocation.heap-offset hl
