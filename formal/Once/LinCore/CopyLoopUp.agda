-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.CopyLoopUp — plan 0.157 S2 step 7, D513 (2): the list copy
-- loop's LOOP BACK on the flat machine, by induction on the reversed chain
-- (`back-it` per node, `last-it` at the chain's first): the list restored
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

module Once.LinCore.CopyLoopUp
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

module UpM {FS : FrameSemantics} (U : Univ) (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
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

  open import Once.LinCore.CopyLoopRun fmt ans bw using (module Run)
  open Run U wordOf prog l b L using (Live; topI)
  module BK = Back U wordOf prog l b L
  module LS = Last U wordOf prog l b L

  private
    loc-inj : ∀ {s s′ k k′} → heap-loc (mkHeapRef s) k ≡ heap-loc (mkHeapRef s′) k′ → s ≡ s′
    loc-inj refl = refl

  module Up (X₂ X₃ X₅ : AbstractTrace) {o₂ o₃ o₅ : ℕ}
            (fl₂ : find-label prog (L 2) ≡ just o₂) (fl₃ : find-label prog (L 3) ≡ just o₃)
            (fl₅ : find-label prog (L 5) ≡ just o₅)
            (sB : Seg prog o₂ (BK.Back ++ X₂))
            (s₃ : Seg prog o₃ (instr-ctrl (c-label (L 3)) ∷ rd p ++ tag 1 ++ mvSS c q 1 ++ wr p ++ mvSS a q 1 ++ new
                                ++ instr-ctrl (c-jmp (L 5)) ∷ X₃))
            (s₅ : Seg prog o₅ (instr-ctrl (c-label (L 5)) ∷ X₅)) where

    -- a round's heap: below the counter `n`, only node `i`'s words written
    FrW : ℕ → Id → (HeapLocation → Maybe W) → (HeapLocation → Maybe W) → Set
    FrW n i rd rd′ = ∀ hl → (∀ k → k < wl → ¬ hl ≡ cellLoc i k) → HeapRef.ref-id (HeapLocation.heap-ref hl) < n → rd′ hl ≡ rd hl
    private
      -- along a run that frees nothing, a live block stays live and an unfreed one unfreed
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

    -- ★ THE LOOP BACK, from a round's label (the chain `pre` over the restored list `C`, the copy so far
    -- `C`'s copy from `n₀`) to the end: the whole list restored, its copy whole
    back-loop : ∀ (n₀ : ℕ) pre (fu : ℕ) → length pre ≤ fu → ∀ {C} (fs : FlatState)
              → Seg prog (fpc fs) (BK.Back ++ X₂) → halted (floc fs) ≡ false → suc a ≤ Fr fs
              → slot fs p ≡ just (cellPtr (topI pre)) → slot fs c ≡ just (ptrOf C)
              → slot fs a ≡ just (ptrOf (proj₁ (copy C n₀)))
              → Rv (heapMem (floc fs)) l pre → Sp (heapMem (floc fs)) l C → Sp (heapMem (floc fs)) l (proj₁ (copy C n₀))
              → AllocState.next-heap-ref (falloc fs) ≡ proj₁ (proj₂ (copy C n₀))
              → Dist (rsers l pre ++ sers l C)
              → (∀ s → s ∈ rsers l pre → Live fs s) → (∀ s → s ∈ rsers l pre ++ sers l C → s < n₀)
              → (∀ r → AllocState.next-heap-ref (falloc fs) ≤ r → AllocState.freed (falloc fs) r ≡ false)
              → Σ FlatState λ fs′ → Go fs fs′ × Seg prog (fpc fs′) X₅ × fpc fs′ ≡ suc o₅
                  × Sp (heapMem (floc fs′)) l (rebuild l pre C) × Sp (heapMem (floc fs′)) l (proj₁ (copy (rebuild l pre C) n₀))
                  × slot fs′ a ≡ just (ptrOf (proj₁ (copy (rebuild l pre C) n₀)))
                  × AllocState.next-heap-ref (falloc fs′) ≡ proj₁ (proj₂ (copy (rebuild l pre C) n₀))
                  × (∀ r → AllocState.next-heap-ref (falloc fs) ≤ r → r < AllocState.next-heap-ref (falloc fs′)
                       → AllocState.block-size (falloc fs′) r ≡ 1 ⊔ wl)
                  × (∀ hl → (∀ s → s ∈ rsers l pre → ∀ k → k < wl → ¬ hl ≡ heap-loc (mkHeapRef s) k)
                       → HeapRef.ref-id (HeapLocation.heap-ref hl) < AllocState.next-heap-ref (falloc fs)
                       → heapMem (floc fs′) hl ≡ heapMem (floc fs) hl)
                  × (∀ z → Out z → slot fs′ z ≡ slot fs z)
    back-loop n₀ [] fu fle fs sgB h top ep ec ea () spC spA nx ds lv lo fz
    back-loop n₀ ((i , x) ∷ []) fu fle {C} fs sgB h top ep ec ea (lk , ai0) spC spA nx ds lv lo fz =
      case LS.last-it fs {i} {x} {o₃} {o₅} {lk} {ptrOf C} {ptrOf A} _ X₃ X₅ sgB fl₃ s₃ fl₅ s₅ h top ep ec ea ai0
                      (proj₁ lv-i) (proj₁ (proj₂ lv-i)) (proj₂ (proj₂ lv-i)) (fz _ Data.Nat.Properties.≤-refl) of λ where
        (fs₁ , G₁ , S₁ , pc₁ , nx₁ , sz₁ , a₁ , ati , atn , hf₁ , out₁) →
          let cc = copy-cons l i x C n₀
              spC₁ = sp-cons ati (sp-frame (λ s m → kC s m hf₁) spC)
              spA₁ = sp-cons (subst (λ m → At (heapMem (floc fs₁)) (szμ F , m) 0 (SV-Tag 1 ∷ ew l x ++ ptrOf A ∷ [])) nx atn)
                             (sp-frame (λ s m → kA s m hf₁) spA)
          in
          fs₁ , G₁ , S₁ , pc₁ , spC₁ , subst (Sp (heapMem (floc fs₁)) l) (sym (proj₁ cc)) spA₁
          , trans a₁ (cong (λ z → just (ptrOf z)) (trans (cong (λ m → mmu (szμ F , m) (consV l x A)) nx) (sym (proj₁ cc))))
          , trans nx₁ (trans (cong suc nx) (sym (proj₂ cc)))
          , (λ r le lt′ → subst (λ m → AllocState.block-size (falloc fs₁) m ≡ 1 ⊔ wl) (sym (one le (subst (r <_) nx₁ lt′))) sz₁)
          , (λ hl ne lt′ → hf₁ hl (λ k k< e → ne (serial i) (here refl) k k< e) lt′)
          , out₁
      where
        A = proj₁ (copy C n₀)
        lv-i = lv (serial i) (here refl)
        n = AllocState.next-heap-ref (falloc fs)
        parts = dist-++ (serial i ∷ []) (sers l C) ds
        n₀≤n : n₀ ≤ n
        n₀≤n = subst (n₀ ≤_) (sym nx) (copy-le spC n₀)
        -- the list's cells: not i's, below the counter
        kC : ∀ s → s ∈ sers l C → ∀ {rd rd′} → FrW n i rd rd′ → Kept rd rd′ s
        kC s m hf hk′ = hf (heap-loc (mkHeapRef s) hk′)
                          (λ k′ _ e → proj₂ (proj₂ parts) (serial i) (here refl) (subst (_∈ sers l C) (loc-inj e) m))
                          (<-≤-trans (lo s (there m)) n₀≤n)
        -- the copy's cells: from n₀ on (so not i's), below the counter
        kA : ∀ s → s ∈ sers l A → ∀ {rd rd′} → FrW n i rd rd′ → Kept rd rd′ s
        kA s m hf hk′ = case copy-sers spC n₀ s m of λ where
          (le , lt′) → hf (heap-loc (mkHeapRef s) hk′)
                          (λ k′ _ e → Data.Nat.Properties.<-irrefl (sym (loc-inj e)) (<-≤-trans (lo (serial i) (here refl)) le))
                          (subst (s <_) (sym nx) lt′)
        one : ∀ {r} → n ≤ r → r < suc n → r ≡ n
        one le lt′ = Data.Nat.Properties.≤-antisym (Data.Nat.Properties.≤-pred lt′) le
    back-loop n₀ ((i , x) ∷ (j , y) ∷ pre′) zero () fs sgB h top ep ec ea (ai , rv′) spC spA nx ds lv lo fz
    back-loop n₀ ((i , x) ∷ rest@((j , y) ∷ pre′)) (suc fu) fle {C} fs sgB h top ep ec ea (ai , rv′) spC spA nx ds lv lo fz =
      case BK.back-it fs {o₂} {i} {j} {x} {ptrOf C} {ptrOf A} (Seg-++ˡ prog (fpc fs) BK.Back X₂ sgB) fl₂ h top ep ec ea ai
                      (proj₁ lv-i) (proj₁ (proj₂ lv-i)) (proj₂ (proj₂ lv-i)) (fz _ Data.Nat.Properties.≤-refl) of λ where
        (fs₁ , G₁ , pc₁ , nx₁ , sz₁ , c₁ , p₁ , a₁ , ati , atn , hf₁ , out₁) →
          let K₁ = g-keep G₁
              cc = copy-cons l i x C n₀
              spC₁ = sp-cons ati (sp-frame (λ s m → kC s m hf₁) spC)
              spA₁ = sp-cons (subst (λ m → At (heapMem (floc fs₁)) (szμ F , m) 0 (SV-Tag 1 ∷ ew l x ++ ptrOf A ∷ [])) nx atn)
                             (sp-frame (λ s m → kA s m hf₁) spA)
              rv₁ = rv-frame ((j , y) ∷ pre′) (λ s m → kR s m hf₁) rv′
              ds₁ : Dist (rsers l ((j , y) ∷ pre′) ++ sers l (mmu i (consV l x C)))
              ds₁ = subst (λ z → Dist (rsers l ((j , y) ∷ pre′) ++ z)) (sym (sers-cons l i x C))
                      (subst Dist (++-assoc (rsers l ((j , y) ∷ pre′)) (serial i ∷ []) (sers l C)) ds)
              mem : ∀ {s} → s ∈ rsers l ((j , y) ∷ pre′) ++ sers l (mmu i (consV l x C)) → s ∈ rsers l ((i , x) ∷ (j , y) ∷ pre′) ++ sers l C
              mem m = subst (_ ∈_) (sym (++-assoc (rsers l ((j , y) ∷ pre′)) (serial i ∷ []) (sers l C)))
                        (subst (λ z → _ ∈ rsers l ((j , y) ∷ pre′) ++ z) (sers-cons l i x C) m)
          in
          case back-loop n₀ rest fu (Data.Nat.Properties.≤-pred fle) {mmu i (consV l x C)} fs₁ (subst (λ z → Seg prog z (BK.Back ++ X₂)) (sym pc₁) sB)
                 (hk K₁ h) (subst (suc a ≤_) (sym (Keep.k-slots K₁)) top) p₁ c₁
                 (trans a₁ (cong (λ z → just (ptrOf z)) (trans (cong (λ m → mmu (szμ F , m) (consV l x A)) nx) (sym (proj₁ cc)))))
                 rv₁ spC₁ (subst (Sp (heapMem (floc fs₁)) l) (sym (proj₁ cc)) spA₁)
                 (trans nx₁ (trans (cong suc nx) (sym (proj₂ cc)))) ds₁
                 (λ s m → live-keep K₁ (lv s (∈-++⁺ˡ m))) (λ s m → lo s (mem m)) (fz-keep K₁ fz) of λ where
            (fs₂ , G₂ , S₂ , pc₂ , spV , spCp , a₂ , nx₂ , sz₂ , hf₂ , out₂) →
              fs₂ , go-trans G₁ G₂ , S₂ , pc₂ , spV , spCp , a₂ , nx₂
              , (λ r le lt′ → case Data.Nat.Properties.m≤n⇒m<n∨m≡n le of λ where
                   (inj₁ n<r) → sz₂ r (subst (_≤ r) (sym nx₁) n<r) lt′
                   (inj₂ refl) → trans (Keep.k-size (g-keep G₂) n (subst (n <_) (sym nx₁) (Data.Nat.Properties.n<1+n n))) sz₁)
              , (λ hl ne lt′ → trans (hf₂ hl (λ s m → ne s (∈-++⁺ˡ m)) (<-≤-trans lt′ (Keep.k-next K₁)))
                                     (hf₁ hl (λ k k< e → ne (serial i) (∈-++⁺ʳ (rsers l ((j , y) ∷ pre′)) (here refl)) k k< e) lt′))
              , (λ z o → trans (out₂ z o) (out₁ z o))
      where
        A = proj₁ (copy C n₀)
        lv-i = lv (serial i) (∈-++⁺ʳ (rsers l rest) (here refl))
        n = AllocState.next-heap-ref (falloc fs)
        parts = dist-++ (rsers l rest ++ serial i ∷ []) (sers l C) ds
        chain = dist-++ (rsers l rest) (serial i ∷ []) (proj₁ parts)
        n₀≤n : n₀ ≤ n
        n₀≤n = subst (n₀ ≤_) (sym nx) (copy-le spC n₀)
        iin : serial i ∈ rsers l rest ++ serial i ∷ []
        iin = ∈-++⁺ʳ (rsers l rest) (here refl)
        kC : ∀ s → s ∈ sers l C → ∀ {rd rd′} → FrW n i rd rd′ → Kept rd rd′ s
        kC s m hf hk′ = hf (heap-loc (mkHeapRef s) hk′)
                          (λ k′ _ e → proj₂ (proj₂ parts) (serial i) iin (subst (_∈ sers l C) (loc-inj e) m))
                          (<-≤-trans (lo s (∈-++⁺ʳ (rsers l ((i , x) ∷ rest)) m)) n₀≤n)
        kA : ∀ s → s ∈ sers l A → ∀ {rd rd′} → FrW n i rd rd′ → Kept rd rd′ s
        kA s m hf hk′ = case copy-sers spC n₀ s m of λ where
          (le , lt′) → hf (heap-loc (mkHeapRef s) hk′)
                          (λ k′ _ e → Data.Nat.Properties.<-irrefl (sym (loc-inj e)) (<-≤-trans (lo (serial i) (∈-++⁺ˡ iin)) le))
                          (subst (s <_) (sym nx) lt′)
        kR : ∀ s → s ∈ rsers l rest → ∀ {rd rd′} → FrW n i rd rd′ → Kept rd rd′ s
        kR s m hf hk′ = hf (heap-loc (mkHeapRef s) hk′)
                          (λ k′ _ e → proj₂ (proj₂ chain) s m (here (loc-inj e)))
                          (proj₂ (proj₂ (lv s (∈-++⁺ˡ m))))
