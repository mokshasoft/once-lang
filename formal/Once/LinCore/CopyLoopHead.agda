-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.CopyLoopHead — plan 0.157 S2 step 7, D513 (2): the list copy
-- loop's ENTRY on the flat machine. The lent list's head, a cons node, is
-- the reversed chain's first node: its tag set to 0 (the chain's end), its
-- link kept; the cursor its link. An EMPTY list (the head a nil node) is
-- copied at once: its words into a fresh cell.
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
open import Data.Sum using (inj₁)
open import Data.Unit using (tt)
open import Data.Bool using (false)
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

module Once.LinCore.CopyLoopHead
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
open import Once.LinCore.MoveCode using (mvSS)

module Head {FS : FrameSemantics} (U : Univ) (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
            (prog : AbstractTrace) {F} (l : LoopL F) (b : ℕ) (L : ℕ → LabelId) where
  open Rel {FS} U wordOf
  open Spine {FS} U wordOf
  open SimL {FS} U wordOf
  open Steps prog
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

  -- ★ the entry, the head a cons node `i` linked to `ws`
  head-it : ∀ (fs : FlatState) e {i x} {ws : W} (Rest : AbstractTrace)
          → Seg prog (fpc fs) (mvSS e c 1 ++ br c (L 4) ++ rd c ++ mvSS c p 1 ++ mvSS q c 1 ++ tag 0 ++ wr p ++ Rest)
          → halted (floc fs) ≡ false → suc a ≤ Fr fs → e < b
          → slot fs e ≡ just (cellPtr i)
          → At (heapMem (floc fs)) i 0 (SV-Tag 1 ∷ ew l x ++ ws ∷ [])
          → wl ≤ AllocState.block-size (falloc fs) (serial i) → AllocState.freed (falloc fs) (serial i) ≡ false
          → serial i < AllocState.next-heap-ref (falloc fs)
          → Σ FlatState λ fs′ → Go fs fs′ × Seg prog (fpc fs′) Rest × falloc fs′ ≡ falloc fs
              × slot fs′ c ≡ just ws × slot fs′ p ≡ just (cellPtr i)
              × At (heapMem (floc fs′)) i 0 (SV-Tag 0 ∷ ew l x ++ ws ∷ [])
              × (∀ hl → (∀ k → k < wl → ¬ hl ≡ cellLoc i k) → heapMem (floc fs′) hl ≡ heapMem (floc fs) hl)
              × (∀ z → Out z → slot fs′ z ≡ slot fs z)
  head-it fs e {i} {x} {ws} Rest s₀ h top e<b ee ai bs nf lt =
    case mv1 fs e c (Seg-++ˡ prog (fpc fs) (mvSS e c 1) R₁ s₀) h e< c< ee of λ where
     (fs₁ , st₁ , S₁ , c₁ , r₁ , _) →
      let K₁ = s-keep S₁ ; g₁ = seq (mvSS e c 1) R₁ fs₁ s₀ (s-pc S₁) in
      case br-no fs₁ c (L 4) {i} (Seg-++ˡ prog (fpc fs₁) (br c (L 4)) R₂ g₁) (hk K₁ h) (fk K₁ c<)
                 c₁ (trans (cong (λ m → m (cellLoc i 0)) (s-heap S₁)) (proj₁ ai)) of λ where
       (fs₂ , st₂ , S₂ , sl₂ , _) →
        let K₂ = keep-trans K₁ (s-keep S₂) ; g₂ = seq (br c (L 4)) R₂ fs₂ g₁ (s-pc S₂)
            H₂ = trans (s-heap S₂) (s-heap S₁) ; A₂ = trans (s-alloc S₂) (s-alloc S₁) in
        case rd1 fs₂ c b wl (node ws) (Seg-++ˡ prog (fpc fs₂) (rd c) R₃ g₂) (hk K₂ h) (fk K₂ c<) (trans (sl₂ c) c₁)
                 (subst (λ m → At m i 0 (node ws)) (sym H₂) ai) (node-len l x ws) (frK K₂) of λ where
         (fs₃ , st₃ , S₃ , SA₃ , R₃′ , _) →
          let K₃ = keep-trans K₂ (s-keep S₃) ; g₃ = seq (rd c) R₃ fs₃ g₂ (pc-rd fs₂ fs₃ (s-pc S₃))
              H₃ = trans (s-heap S₃) H₂ ; A₃ = trans (s-alloc S₃) A₂
              c₃ = trans (R₃′ c (λ k k< e′ → buf≢c k k< (sym e′))) (trans (sl₂ c) c₁) in
          case mv1 fs₃ c p (Seg-++ˡ prog (fpc fs₃) (mvSS c p 1) R₄ g₃) (hk K₃ h) (fk K₃ c<) (fk K₃ p<) c₃ of λ where
           (fs₄ , st₄ , S₄ , p₄ , r₄ , _) →
            let K₄ = keep-trans K₃ (s-keep S₄) ; g₄ = seq (mvSS c p 1) R₄ fs₄ g₃ (s-pc S₄)
                H₄ = trans (s-heap S₄) H₃ ; A₄ = trans (s-alloc S₄) A₃
                q₃ = subst (λ z → slot fs₃ z ≡ just ws) (sym qe) (get-last pre ws SA₃)
                q₄ = trans (r₄ q (≢< (Data.Nat.Properties.<-trans q<t t<p))) q₃ in
            case mv1 fs₄ q c (Seg-++ˡ prog (fpc fs₄) (mvSS q c 1) R₅ g₄) (hk K₄ h) (fk K₄ q<) (fk K₄ c<) q₄ of λ where
             (fs₅ , st₅ , S₅ , c₅ , r₅ , _) →
              let K₅ = keep-trans K₄ (s-keep S₅) ; g₅ = seq (mvSS q c 1) R₅ fs₅ g₄ (s-pc S₅)
                  H₅ = trans (s-heap S₅) H₄ ; A₅ = trans (s-alloc S₅) A₄ in
              case tag1 fs₅ 0 b (Seg-++ˡ prog (fpc fs₅) (tag 0) R₆ g₅) (hk K₅ h) (fk K₅ b<) of λ where
               (fs₆ , st₆ , S₆ , b₆ , r₆ , _) →
                let K₆ = keep-trans K₅ (s-keep S₆) ; g₆ = seq (tag 0) R₆ fs₆ g₅ (s-pc S₆)
                    H₆ = trans (s-heap S₆) H₅ ; A₆ = trans (s-alloc S₆) A₅
                    SA₅ = slots-frame {slot fs₃} {slot fs₅} (node ws)
                            (λ k k< → let k<′ = subst (k <_) (node-len l x ws) k< in
                                      trans (r₅ (k + b) (buf≢c k k<′)) (r₄ (k + b) (buf≢p k k<′))) SA₃
                    SA₆ : SlotsAt (slot fs₆) b (SV-Tag 0 ∷ ew l x ++ ws ∷ [])
                    SA₆ = b₆ , slots-frame (ew l x ++ ws ∷ []) (λ k k< → r₆ (k + suc b) (≢> (m≤n+m (suc b) k))) (proj₂ SA₅)
                    p₆ = trans (r₆ p (≢> (Data.Nat.Properties.<-trans b<t′ t<p))) (trans (r₅ p (≢< p<c)) p₄) in
                case wr1 fs₆ p b wl (SV-Tag 0 ∷ ew l x ++ ws ∷ []) (Seg-++ˡ prog (fpc fs₆) (wr p) Rest g₆) (hk K₆ h) (fk K₆ p<) p₆ SA₆
                         (node-len l x ws) (frK K₆)
                         (subst (λ al → wl ≤ AllocState.block-size al (serial i)) (sym A₆) bs)
                         (subst (λ al → AllocState.freed al (serial i) ≡ false) (sym A₆) nf)
                         (subst (λ al → serial i < AllocState.next-heap-ref al) (sym A₆) lt) of λ where
                 (fs₇ , st₇ , pc₇ , K₇′ , A₇ , at₇ , hf₇ , sl₇ , _) →
                   fs₇
                   , go _ (FlatSteps-++ st₁ (FlatSteps-++ st₂ (FlatSteps-++ st₃ (FlatSteps-++ st₄ (FlatSteps-++ st₅
                           (FlatSteps-++ st₆ st₇)))))) (keep-trans K₆ K₇′)
                   , seq (wr p) Rest fs₇ g₆ (pc-wr fs₆ fs₇ pc₇)
                   , trans A₇ A₆
                   , trans (sl₇ c) (trans (r₆ c (≢> (Data.Nat.Properties.<-trans b<t′ t<c))) c₅)
                   , trans (sl₇ p) p₆
                   , at₇
                   , (λ hl ne → trans (hf₇ hl ne) (cong (λ m → m hl) H₆))
                   , (λ z o → trans (sl₇ z) (trans (r₆ z (out≢ z o b Data.Nat.Properties.≤-refl b≤a)) (trans (r₅ z (out≢ z o c b≤c ≤-refl′))
                                (trans (r₄ z (out≢ z o p b≤p p≤a)) (trans (R₃′ z (out≢buf z o)) (trans (sl₂ z) (r₁ z (out≢ z o c b≤c ≤-refl′))))))))
    where
      open In fs top
      pre = SV-Tag 1 ∷ ew l x
      node : W → List W
      node w = pre ++ w ∷ []
      R₆ = wr p ++ Rest
      R₅ = tag 0 ++ R₆
      R₄ = mvSS q c 1 ++ R₅
      R₃ = mvSS c p 1 ++ R₄
      R₂ = rd c ++ R₃
      R₁ = br c (L 4) ++ R₂
      e< : e < Fr fs
      e< = Data.Nat.Properties.<-trans e<b (<-≤-trans (Data.Nat.Properties.≤-<-trans b≤a (Data.Nat.Properties.n<1+n a)) top)
      b< : b < Fr fs
      b< = Data.Nat.Properties.≤-<-trans b≤a a<
      b<t′ : b < t
      b<t′ = Data.Nat.Properties.+-monoˡ-< b {0} {wl} (Data.Nat.Properties.≤-trans (s≤s z≤n) (last< l))
      qe : q ≡ length pre + b
      qe = cong (_+ b) (sym (pre-len x))
      frK : ∀ {fs′} → Keep [] fs fs′ → InFr fs′ b wl
      frK K = mkInFr (λ k k< → fk K (InFr.in-fr buf k k<))
      pc-rd : ∀ fs₂ fs₃ → fpc fs₃ ≡ suc (ln wl) + fpc fs₂ → fpc fs₃ ≡ length (rd c) + fpc fs₂
      pc-rd fs₂ fs₃ e′ = trans e′ (cong (λ n → suc n + fpc fs₂) (sym (len-mvPS 0 b wl)))
      pc-wr : ∀ fs₆ fs₇ → fpc fs₇ ≡ suc (ln wl) + fpc fs₆ → fpc fs₇ ≡ length (wr p) + fpc fs₆
      pc-wr fs₆ fs₇ e′ = trans e′ (cong (λ n → suc n + fpc fs₆) (sym (len-mvSP b 0 wl)))

  -- ★ the EMPTY list: the head a nil node `i`; its words into a fresh cell, the copy
  empty-it : ∀ (fs : FlatState) e {i o₄} {pad : List W} (Rest₁ Rest₂ : AbstractTrace)
           → Seg prog (fpc fs) (mvSS e c 1 ++ br c (L 4) ++ Rest₁) → find-label prog (L 4) ≡ just o₄
           → Seg prog o₄ (instr-ctrl (c-label (L 4)) ∷ rd c ++ new ++ Rest₂)
           → halted (floc fs) ≡ false → suc a ≤ Fr fs → e < b
           → slot fs e ≡ just (cellPtr i)
           → At (heapMem (floc fs)) i 0 (SV-Tag 0 ∷ pad) → length pad ≡ wl ∸ 1
           → AllocState.freed (falloc fs) (AllocState.next-heap-ref (falloc fs)) ≡ false
           → let n = AllocState.next-heap-ref (falloc fs) in
             Σ FlatState λ fs′ → Go fs fs′ × Seg prog (fpc fs′) Rest₂
               × AllocState.next-heap-ref (falloc fs′) ≡ suc n × AllocState.block-size (falloc fs′) n ≡ 1 ⊔ wl
               × slot fs′ a ≡ just (cellPtr (szμ F , n))
               × At (heapMem (floc fs′)) (szμ F , n) 0 (SV-Tag 0 ∷ pad)
               × (∀ hl → HeapRef.ref-id (HeapLocation.heap-ref hl) < n → heapMem (floc fs′) hl ≡ heapMem (floc fs) hl)
               × (∀ z → Out z → slot fs′ z ≡ slot fs z)
  empty-it fs e {i} {o₄} {pad} Rest₁ Rest₂ s₀ fl s₄ h top e<b ee ai len fz =
    case mv1 fs e c (Seg-++ˡ prog (fpc fs) (mvSS e c 1) R₁ s₀) h e< c< ee of λ where
     (fs₁ , st₁ , S₁ , c₁ , r₁ , _) →
      let K₁ = s-keep S₁ ; g₁ = seq (mvSS e c 1) R₁ fs₁ s₀ (s-pc S₁) in
      case br-yes fs₁ c (L 4) {i} (Seg-++ˡ prog (fpc fs₁) (br c (L 4)) Rest₁ g₁) (hk K₁ h) (fk K₁ c<)
                  c₁ (trans (cong (λ m → m (cellLoc i 0)) (s-heap S₁)) (proj₁ ai)) fl of λ where
       (fs₂ , st₂ , pc₂ , K₂′ , A₂′ , H₂′ , sl₂ , _) →
        let K₂ = keep-trans K₁ K₂′ ; g₂ = subst (λ z → Seg prog z B₄) (sym pc₂) s₄
            H₂ = trans H₂′ (s-heap S₁) ; A₂ = trans A₂′ (s-alloc S₁) in
        case lab1 fs₂ (L 4) (proj₁ g₂ , tt) (hk K₂ h) of λ where
         (fs₃ , st₃ , S₃ , sl₃ , _) →
          let K₃ = keep-trans K₂ (s-keep S₃) ; g₃ = subst (λ z → Seg prog z R₃) (sym (s-pc S₃)) (proj₂ g₂)
              H₃ = trans (s-heap S₃) H₂ ; A₃ = trans (s-alloc S₃) A₂ in
          case rd1 fs₃ c b wl (SV-Tag 0 ∷ pad) (Seg-++ˡ prog (fpc fs₃) (rd c) R₄ g₃) (hk K₃ h) (fk K₃ c<)
                   (trans (sl₃ c) (trans (sl₂ c) c₁)) (subst (λ m → At m i 0 (SV-Tag 0 ∷ pad)) (sym H₃) ai) (nil-len l pad len) (frK K₃) of λ where
           (fs₄ , st₄ , S₄ , SA₄ , R₄′ , _) →
            let K₄ = keep-trans K₃ (s-keep S₄) ; g₄ = seq (rd c) R₄ fs₄ g₃ (pc-rd fs₃ fs₄ (s-pc S₄))
                A₄ = trans (s-alloc S₄) A₃ ; H₄ = trans (s-heap S₄) H₃
                nx₄ = cong AllocState.next-heap-ref A₄ in
            case new1 fs₄ a b wl (szμ F) (SV-Tag 0 ∷ pad) (Seg-++ˡ prog (fpc fs₄) new Rest₂ g₄) (hk K₄ h) (fk K₄ a<) (frK K₄) SA₄
                     (nil-len l pad len) (trans (cong (λ al → AllocState.freed al (AllocState.next-heap-ref al)) A₄) fz) of λ where
             (fs₅ , st₅ , Rn , cell₅ , top₅ , stk₅) →
               fs₅
               , go _ (FlatSteps-++ st₁ (FlatSteps-++ st₂ (FlatSteps-++ st₃ (FlatSteps-++ st₄ st₅)))) (keep-trans K₄ (RanW.r-keep Rn))
               , seq new Rest₂ fs₅ g₄ (pc-new fs₄ fs₅ (RanW.r-pc Rn))
               , trans (RanW.r-next Rn) (cong suc nx₄)
               , subst (λ m → AllocState.block-size (falloc fs₅) m ≡ 1 ⊔ wl) nx₄ (proj₁ (RanW.r-born Rn))
               , subst (λ m → slot fs₅ a ≡ just (cellPtr (szμ F , m))) nx₄ top₅
               , subst (λ m → At (heapMem (floc fs₅)) (szμ F , m) 0 (SV-Tag 0 ∷ pad)) nx₄ cell₅
               , (λ hl lt′ → trans (RanW.r-old Rn hl (subst (_ <_) (sym nx₄) lt′) (λ ())) (cong (λ m → m hl) H₄))
               , (λ z o → trans (stk₅ z (out≢ z o a b≤a Data.Nat.Properties.≤-refl)) (trans (R₄′ z (out≢buf z o))
                            (trans (sl₃ z) (trans (sl₂ z) (r₁ z (out≢ z o c b≤c ≤-refl′))))))
    where
      open In fs top
      B₄ = instr-ctrl (c-label (L 4)) ∷ rd c ++ new ++ Rest₂
      R₄ = new ++ Rest₂
      R₃ = rd c ++ R₄
      R₁ = br c (L 4) ++ Rest₁
      e< : e < Fr fs
      e< = Data.Nat.Properties.<-trans e<b (<-≤-trans (Data.Nat.Properties.≤-<-trans b≤a (Data.Nat.Properties.n<1+n a)) top)
      frK : ∀ {fs′} → Keep [] fs fs′ → InFr fs′ b wl
      frK K = mkInFr (λ k k< → fk K (InFr.in-fr buf k k<))
      pc-rd : ∀ fs₂ fs₃ → fpc fs₃ ≡ suc (ln wl) + fpc fs₂ → fpc fs₃ ≡ length (rd c) + fpc fs₂
      pc-rd fs₂ fs₃ e′ = trans e′ (cong (λ n → suc n + fpc fs₂) (sym (len-mvPS 0 b wl)))
      pc-new : ∀ fs₉ fs₁₀ → fpc fs₁₀ ≡ suc (suc (ln wl + 2)) + fpc fs₉ → fpc fs₁₀ ≡ length new + fpc fs₉
      pc-new fs₉ fs₁₀ e′ = trans e′ (cong (_+ fpc fs₉) (sym len-new))
        where
          len-new : length new ≡ suc (suc (ln wl + 2))
          len-new = trans (cong (λ z → suc (suc z)) (Data.List.Properties.length-++ (Once.LinCore.MoveCode.mvSP b 0 wl)))
                          (cong (λ z → suc (suc (z + 2))) (len-mvSP b 0 wl))
