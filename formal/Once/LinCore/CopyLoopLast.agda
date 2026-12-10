-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.CopyLoopLast — plan 0.157 S2 step 7, D513 (2): the list copy
-- loop's TURN and END on the flat machine. At the BOTTOM (the cursor a nil
-- node) the nil's words go into a fresh cell, the copy's first; the loop
-- back starts. The LAST round back meets the chain's first node (tag 0): its
-- tag and link restored, its copy built, the copy done.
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

module Once.LinCore.CopyLoopLast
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

module Last {FS : FrameSemantics} (U : Univ) (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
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

  private
    frK : ∀ {fs fs′} (top : suc a ≤ Fr fs) → Keep [] fs fs′ → InFr fs′ b wl
    frK {fs} top K = mkInFr (λ k k< → fk K (InFr.in-fr (In.buf fs top) k k<))
    pc-rd : ∀ x fs₂ fs₃ → fpc fs₃ ≡ suc (ln wl) + fpc fs₂ → fpc fs₃ ≡ length (rd x) + fpc fs₂
    pc-rd x fs₂ fs₃ e′ = trans e′ (cong (λ n → suc n + fpc fs₂) (sym (len-mvPS 0 b wl)))
    pc-wr : ∀ x fs₆ fs₇ → fpc fs₇ ≡ suc (ln wl) + fpc fs₆ → fpc fs₇ ≡ length (wr x) + fpc fs₆
    pc-wr x fs₆ fs₇ e′ = trans e′ (cong (λ n → suc n + fpc fs₆) (sym (len-mvSP b 0 wl)))
    pc-new : ∀ fs₉ fs₁₀ → fpc fs₁₀ ≡ suc (suc (ln wl + 2)) + fpc fs₉ → fpc fs₁₀ ≡ length new + fpc fs₉
    pc-new fs₉ fs₁₀ e′ = trans e′ (cong (_+ fpc fs₉) (sym len-new))
      where
        len-new : length new ≡ suc (suc (ln wl + 2))
        len-new = trans (cong (λ z → suc (suc z)) (Data.List.Properties.length-++ (Once.LinCore.MoveCode.mvSP b 0 wl)))
                        (cong (λ z → suc (suc (z + 2))) (len-mvSP b 0 wl))

  -- ★ the BOTTOM: the cursor a nil node `i`; its words into a fresh cell, the copy's first
  bottom-it : ∀ (fs : FlatState) {i o₁} {pad : List W} (Rest₀ Rest₁ : AbstractTrace)
            → Seg prog (fpc fs) (instr-ctrl (c-label (L 0)) ∷ br c (L 1) ++ Rest₀) → find-label prog (L 1) ≡ just o₁
            → Seg prog o₁ (instr-ctrl (c-label (L 1)) ∷ rd c ++ new ++ Rest₁)
            → halted (floc fs) ≡ false → suc a ≤ Fr fs
            → slot fs c ≡ just (cellPtr i)
            → At (heapMem (floc fs)) i 0 (SV-Tag 0 ∷ pad) → length pad ≡ wl ∸ 1
            → AllocState.freed (falloc fs) (AllocState.next-heap-ref (falloc fs)) ≡ false
            → let n = AllocState.next-heap-ref (falloc fs) in
              Σ FlatState λ fs′ → Go fs fs′ × Seg prog (fpc fs′) Rest₁
                × AllocState.next-heap-ref (falloc fs′) ≡ suc n × AllocState.block-size (falloc fs′) n ≡ 1 ⊔ wl
                × slot fs′ a ≡ just (cellPtr (szμ F , n))
                × At (heapMem (floc fs′)) (szμ F , n) 0 (SV-Tag 0 ∷ pad)
                × (∀ hl → HeapRef.ref-id (HeapLocation.heap-ref hl) < n → heapMem (floc fs′) hl ≡ heapMem (floc fs) hl)
                × (∀ z → Out z → slot fs′ z ≡ slot fs z) × slot fs′ c ≡ slot fs c × slot fs′ p ≡ slot fs p
  bottom-it fs {i} {o₁} {pad} Rest₀ Rest₁ s₀ fl s₁ h top ec ai len fz =
    case lab1 fs (L 0) (proj₁ s₀ , tt) h of λ where
     (fs₁ , st₁ , S₁ , sl₁ , _) →
      let K₁ = s-keep S₁ ; g₁ = subst (λ z → Seg prog z (br c (L 1) ++ Rest₀)) (sym (s-pc S₁)) (proj₂ s₀) in
      case br-yes fs₁ c (L 1) {i} (Seg-++ˡ prog (fpc fs₁) (br c (L 1)) Rest₀ g₁) (hk K₁ h) (fk K₁ c<)
                  (trans (sl₁ c) ec) (trans (cong (λ m → m (cellLoc i 0)) (s-heap S₁)) (proj₁ ai)) fl of λ where
       (fs₂ , st₂ , pc₂ , K₂′ , A₂′ , H₂′ , sl₂ , _) →
        let K₂ = keep-trans K₁ K₂′ ; g₂ = subst (λ z → Seg prog z B₁) (sym pc₂) s₁
            H₂ = trans H₂′ (s-heap S₁) ; A₂ = trans A₂′ (s-alloc S₁) in
        case lab1 fs₂ (L 1) (proj₁ g₂ , tt) (hk K₂ h) of λ where
         (fs₃ , st₃ , S₃ , sl₃ , _) →
          let K₃ = keep-trans K₂ (s-keep S₃) ; g₃ = subst (λ z → Seg prog z (rd c ++ new ++ Rest₁)) (sym (s-pc S₃)) (proj₂ g₂)
              H₃ = trans (s-heap S₃) H₂ ; A₃ = trans (s-alloc S₃) A₂ in
          case rd1 fs₃ c b wl (SV-Tag 0 ∷ pad) (Seg-++ˡ prog (fpc fs₃) (rd c) (new ++ Rest₁) g₃) (hk K₃ h) (fk K₃ c<)
                   (trans (sl₃ c) (trans (sl₂ c) (trans (sl₁ c) ec))) (subst (λ m → At m i 0 (SV-Tag 0 ∷ pad)) (sym H₃) ai)
                   (nil-len l pad len) (frK top K₃) of λ where
           (fs₄ , st₄ , S₄ , SA₄ , R₄′ , _) →
            let K₄ = keep-trans K₃ (s-keep S₄) ; g₄ = seq (rd c) (new ++ Rest₁) fs₄ g₃ (pc-rd c fs₃ fs₄ (s-pc S₄))
                A₄ = trans (s-alloc S₄) A₃ ; H₄ = trans (s-heap S₄) H₃
                nx₄ = cong AllocState.next-heap-ref A₄ in
            case new1 fs₄ a b wl (szμ F) (SV-Tag 0 ∷ pad) (Seg-++ˡ prog (fpc fs₄) new Rest₁ g₄) (hk K₄ h) (fk K₄ (In.a< fs top)) (frK top K₄) SA₄
                     (nil-len l pad len) (trans (cong (λ al → AllocState.freed al (AllocState.next-heap-ref al)) A₄) fz) of λ where
             (fs₅ , st₅ , Rn , cell₅ , top₅ , stk₅) →
               let kept : ∀ z → ¬ z ≡ a → (∀ k → k < wl → ¬ z ≡ k + b) → slot fs₅ z ≡ slot fs z
                   kept z na nb = trans (stk₅ z na) (trans (R₄′ z nb) (trans (sl₃ z) (trans (sl₂ z) (sl₁ z)))) in
               fs₅
               , go _ (FlatSteps-++ st₁ (FlatSteps-++ st₂ (FlatSteps-++ st₃ (FlatSteps-++ st₄ st₅)))) (keep-trans K₄ (RanW.r-keep Rn))
               , seq new Rest₁ fs₅ g₄ (pc-new fs₄ fs₅ (RanW.r-pc Rn))
               , trans (RanW.r-next Rn) (cong suc nx₄)
               , subst (λ m → AllocState.block-size (falloc fs₅) m ≡ 1 ⊔ wl) nx₄ (proj₁ (RanW.r-born Rn))
               , subst (λ m → slot fs₅ a ≡ just (cellPtr (szμ F , m))) nx₄ top₅
               , subst (λ m → At (heapMem (floc fs₅)) (szμ F , m) 0 (SV-Tag 0 ∷ pad)) nx₄ cell₅
               , (λ hl lt′ → trans (RanW.r-old Rn hl (subst (_ <_) (sym nx₄) lt′) (λ ())) (cong (λ m → m hl) H₄))
               , (λ z o → kept z (out≢ z o a b≤a Data.Nat.Properties.≤-refl) (out≢buf z o))
               , kept c (≢< (Data.Nat.Properties.n<1+n c)) (λ k k< e′ → buf≢c k k< (sym e′))
               , kept p (≢< (Data.Nat.Properties.<-trans p<c (Data.Nat.Properties.n<1+n c))) (λ k k< e′ → buf≢p k k< (sym e′))
    where
      B₁ = instr-ctrl (c-label (L 1)) ∷ rd c ++ new ++ Rest₁
      c< = In.c< fs top

  -- ★ the LAST round back: the chain's first node `i` (tag 0): its tag and link (`wc`) restored,
  -- its copy (linked to `wa`) the whole copy; then the end
  last-it : ∀ (fs : FlatState) {i x o₃ o₅} {lk wc wa : W} (Rest₂ Rest₃ Rest₅ : AbstractTrace)
          → Seg prog (fpc fs) (instr-ctrl (c-label (L 2)) ∷ br p (L 3) ++ Rest₂) → find-label prog (L 3) ≡ just o₃
          → Seg prog o₃ (instr-ctrl (c-label (L 3)) ∷ rd p ++ tag 1 ++ mvSS c q 1 ++ wr p ++ mvSS a q 1 ++ new
                          ++ instr-ctrl (c-jmp (L 5)) ∷ Rest₃)
          → find-label prog (L 5) ≡ just o₅ → Seg prog o₅ (instr-ctrl (c-label (L 5)) ∷ Rest₅)
          → halted (floc fs) ≡ false → suc a ≤ Fr fs
          → slot fs p ≡ just (cellPtr i) → slot fs c ≡ just wc → slot fs a ≡ just wa
          → At (heapMem (floc fs)) i 0 (SV-Tag 0 ∷ ew l x ++ lk ∷ [])
          → wl ≤ AllocState.block-size (falloc fs) (serial i) → AllocState.freed (falloc fs) (serial i) ≡ false
          → serial i < AllocState.next-heap-ref (falloc fs)
          → AllocState.freed (falloc fs) (AllocState.next-heap-ref (falloc fs)) ≡ false
          → let n = AllocState.next-heap-ref (falloc fs) in
            Σ FlatState λ fs′ → Go fs fs′ × Seg prog (fpc fs′) Rest₅ × fpc fs′ ≡ suc o₅
              × AllocState.next-heap-ref (falloc fs′) ≡ suc n × AllocState.block-size (falloc fs′) n ≡ 1 ⊔ wl
              × slot fs′ a ≡ just (cellPtr (szμ F , n))
              × At (heapMem (floc fs′)) i 0 (SV-Tag 1 ∷ ew l x ++ wc ∷ [])
              × At (heapMem (floc fs′)) (szμ F , n) 0 (SV-Tag 1 ∷ ew l x ++ wa ∷ [])
              × (∀ hl → (∀ k → k < wl → ¬ hl ≡ cellLoc i k) → HeapRef.ref-id (HeapLocation.heap-ref hl) < n
                   → heapMem (floc fs′) hl ≡ heapMem (floc fs) hl)
              × (∀ z → Out z → slot fs′ z ≡ slot fs z)
  last-it fs {i} {x} {o₃} {o₅} {lk} {wc} {wa} Rest₂ Rest₃ Rest₅ s₀ fl₃ s₃ fl₅ s₅ h top ep ec ea ai bs nf lt fz =
    case lab1 fs (L 2) (proj₁ s₀ , tt) h of λ where
     (fs₁ , st₁ , S₁ , sl₁ , _) →
      let K₁ = s-keep S₁ ; g₁ = subst (λ z → Seg prog z (br p (L 3) ++ Rest₂)) (sym (s-pc S₁)) (proj₂ s₀) in
      case br-yes fs₁ p (L 3) {i} (Seg-++ˡ prog (fpc fs₁) (br p (L 3)) Rest₂ g₁) (hk K₁ h) (fk K₁ p<)
                  (trans (sl₁ p) ep) (trans (cong (λ m → m (cellLoc i 0)) (s-heap S₁)) (proj₁ ai)) fl₃ of λ where
       (fs₂ , st₂ , pc₂ , K₂′ , A₂′ , H₂′ , sl₂ , _) →
        let K₂ = keep-trans K₁ K₂′ ; g₂ = subst (λ z → Seg prog z B₃) (sym pc₂) s₃
            H₂ = trans H₂′ (s-heap S₁) ; A₂ = trans A₂′ (s-alloc S₁) in
        case lab1 fs₂ (L 3) (proj₁ g₂ , tt) (hk K₂ h) of λ where
         (fs₃ , st₃ , S₃ , sl₃ , _) →
          let K₃ = keep-trans K₂ (s-keep S₃) ; g₃ = subst (λ z → Seg prog z R₃) (sym (s-pc S₃)) (proj₂ g₂)
              H₃ = trans (s-heap S₃) H₂ ; A₃ = trans (s-alloc S₃) A₂
              p₃ = trans (sl₃ p) (trans (sl₂ p) (trans (sl₁ p) ep)) in
          case rd1 fs₃ p b wl (node0 lk) (Seg-++ˡ prog (fpc fs₃) (rd p) R₄ g₃) (hk K₃ h) (fk K₃ p<) p₃
                   (subst (λ m → At m i 0 (node0 lk)) (sym H₃) ai) (node-len l x lk) (frK top K₃) of λ where
           (fs₄ , st₄ , S₄ , SA₄ , R₄′ , _) →
            let K₄ = keep-trans K₃ (s-keep S₄) ; g₄ = seq (rd p) R₄ fs₄ g₃ (pc-rd p fs₃ fs₄ (s-pc S₄))
                H₄ = trans (s-heap S₄) H₃ ; A₄ = trans (s-alloc S₄) A₃ in
            case tag1 fs₄ 1 b (Seg-++ˡ prog (fpc fs₄) (tag 1) R₅ g₄) (hk K₄ h) (fk K₄ b<) of λ where
             (fs₅ , st₅ , S₅ , b₅ , r₅ , _) →
              let K₅ = keep-trans K₄ (s-keep S₅) ; g₅ = seq (tag 1) R₅ fs₅ g₄ (s-pc S₅)
                  H₅ = trans (s-heap S₅) H₄ ; A₅ = trans (s-alloc S₅) A₄
                  SA₅ : SlotsAt (slot fs₅) b (node lk)
                  SA₅ = b₅ , slots-frame (ew l x ++ lk ∷ []) (λ k k< → r₅ (k + suc b) (≢> (m≤n+m (suc b) k))) (proj₂ SA₄)
                  c₅ = trans (r₅ c (≢> b<c)) (trans (R₄′ c (λ k k< e′ → buf≢c k k< (sym e′))) (trans (sl₃ c) (trans (sl₂ c) (trans (sl₁ c) ec)))) in
              case mv1 fs₅ c q (Seg-++ˡ prog (fpc fs₅) (mvSS c q 1) R₆ g₅) (hk K₅ h) (fk K₅ c<) (fk K₅ q<) c₅ of λ where
               (fs₆ , st₆ , S₆ , q₆ , r₆ , _) →
                let K₆ = keep-trans K₅ (s-keep S₆) ; g₆ = seq (mvSS c q 1) R₆ fs₆ g₅ (s-pc S₆)
                    H₆ = trans (s-heap S₆) H₅ ; A₆ = trans (s-alloc S₆) A₅
                    SA₆ = set-last {slot fs₅} {slot fs₆} pre lk wc SA₅ (subst (λ z → slot fs₆ z ≡ just wc) qe q₆)
                                   (λ z ne → r₆ z (λ e′ → ne (trans e′ qe)))
                    p₆ = trans (r₆ p (≢> (Data.Nat.Properties.<-trans q<t t<p))) (trans (r₅ p (≢> b<p))
                           (trans (R₄′ p (λ k k< e′ → buf≢p k k< (sym e′))) p₃)) in
                case wr1 fs₆ p b wl (node wc) (Seg-++ˡ prog (fpc fs₆) (wr p) R₇ g₆) (hk K₆ h) (fk K₆ p<) p₆ SA₆
                         (node-len l x wc) (frK top K₆)
                         (subst (λ al → wl ≤ AllocState.block-size al (serial i)) (sym A₆) bs)
                         (subst (λ al → AllocState.freed al (serial i) ≡ false) (sym A₆) nf)
                         (subst (λ al → serial i < AllocState.next-heap-ref al) (sym A₆) lt) of λ where
                 (fs₇ , st₇ , pc₇ , K₇′ , A₇′ , at₇ , hf₇ , sl₇ , _) →
                  let K₇ = keep-trans K₆ K₇′ ; g₇ = seq (wr p) R₇ fs₇ g₆ (pc-wr p fs₆ fs₇ pc₇) ; A₇ = trans A₇′ A₆
                      a₇ = trans (sl₇ a) (trans (r₆ a (≢> (Data.Nat.Properties.<-≤-trans q<t (Data.Nat.Properties.≤-trans t≤a Data.Nat.Properties.≤-refl))))
                             (trans (r₅ a (≢> (Data.Nat.Properties.<-≤-trans b<t′ t≤a)))
                               (trans (R₄′ a (λ k k< e′ → buf≢a k k< (sym e′))) (trans (sl₃ a) (trans (sl₂ a) (trans (sl₁ a) ea)))))) in
                  case mv1 fs₇ a q (Seg-++ˡ prog (fpc fs₇) (mvSS a q 1) R₈ g₇) (hk K₇ h) (fk K₇ (In.a< fs top)) (fk K₇ q<) a₇ of λ where
                   (fs₈ , st₈ , S₈ , q₈ , r₈ , _) →
                    let K₈ = keep-trans K₇ (s-keep S₈) ; g₈ = seq (mvSS a q 1) R₈ fs₈ g₇ (s-pc S₈) ; A₈ = trans (s-alloc S₈) A₇
                        SA₇ = slots-frame {slot fs₆} {slot fs₇} (node wc) (λ k k< → sl₇ (k + b)) SA₆
                        SA₈ = set-last {slot fs₇} {slot fs₈} pre wc wa SA₇ (subst (λ z → slot fs₈ z ≡ just wa) qe q₈)
                                       (λ z ne → r₈ z (λ e′ → ne (trans e′ qe)))
                        nx₈ = cong AllocState.next-heap-ref A₈ in
                    case new1 fs₈ a b wl (szμ F) (node wa) (Seg-++ˡ prog (fpc fs₈) new R₉ g₈) (hk K₈ h) (fk K₈ (In.a< fs top)) (frK top K₈) SA₈
                             (node-len l x wa) (trans (cong (λ al → AllocState.freed al (AllocState.next-heap-ref al)) A₈) fz) of λ where
                     (fs₉ , st₉ , Rn , cell₉ , top₉ , stk₉) →
                      let K₉ = keep-trans K₈ (RanW.r-keep Rn) ; g₉ = seq new R₉ fs₉ g₈ (pc-new fs₈ fs₉ (RanW.r-pc Rn)) in
                      case jmp1 fs₉ (L 5) (proj₁ g₉ , tt) (hk K₉ h) fl₅ of λ where
                       (fs₁₀ , st₁₀ , pc₁₀ , K₁₀′ , A₁₀ , H₁₀ , sl₁₀ , _) →
                        let K₁₀ = keep-trans K₉ K₁₀′ ; g₁₀ = subst (λ z → Seg prog z (instr-ctrl (c-label (L 5)) ∷ Rest₅)) (sym pc₁₀) s₅ in
                        case lab1 fs₁₀ (L 5) (proj₁ g₁₀ , tt) (hk K₁₀ h) of λ where
                         (fs₁₁ , st₁₁ , S₁₁ , sl₁₁ , _) →
                          let H₁₁ = s-heap S₁₁
                              old₉ : ∀ hl → HeapRef.ref-id (HeapLocation.heap-ref hl) < AllocState.next-heap-ref (falloc fs)
                                   → heapMem (floc fs₉) hl ≡ heapMem (floc fs₈) hl
                              old₉ hl lt′ = RanW.r-old Rn hl (subst (_ <_) (sym nx₈) lt′) (λ ())
                              H₈ = s-heap S₈
                              -- the later heaps, from fs₉'s
                              up : ∀ hl → heapMem (floc fs₁₁) hl ≡ heapMem (floc fs₉) hl
                              up hl = trans (cong (λ m → m hl) H₁₁) (cong (λ m → m hl) H₁₀)
                          in
                          fs₁₁
                          , go _ (FlatSteps-++ st₁ (FlatSteps-++ st₂ (FlatSteps-++ st₃ (FlatSteps-++ st₄ (FlatSteps-++ st₅
                                  (FlatSteps-++ st₆ (FlatSteps-++ st₇ (FlatSteps-++ st₈ (FlatSteps-++ st₉ (FlatSteps-++ st₁₀ st₁₁))))))))))
                                 (keep-trans K₁₀ (s-keep S₁₁))
                          , subst (λ z → Seg prog z Rest₅) (sym (s-pc S₁₁)) (proj₂ g₁₀)
                          , trans (s-pc S₁₁) (cong suc pc₁₀)
                          , trans (cong AllocState.next-heap-ref (trans (s-alloc S₁₁) A₁₀)) (trans (RanW.r-next Rn) (cong suc nx₈))
                          , trans (cong (λ al → AllocState.block-size al (AllocState.next-heap-ref (falloc fs))) (trans (s-alloc S₁₁) A₁₀))
                                  (subst (λ m → AllocState.block-size (falloc fs₉) m ≡ 1 ⊔ wl) nx₈ (proj₁ (RanW.r-born Rn)))
                          , trans (sl₁₁ a) (trans (sl₁₀ a) (subst (λ m → slot fs₉ a ≡ just (cellPtr (szμ F , m))) nx₈ top₉))
                          , At-frame {heapMem (floc fs₈)} {heapMem (floc fs₁₁)} {i} (λ k → trans (up (cellLoc i k)) (old₉ (cellLoc i k) lt))
                              (subst (λ m → At m i 0 (node wc)) (sym H₈) at₇)
                          , At-frame {heapMem (floc fs₉)} {heapMem (floc fs₁₁)} {szμ F , AllocState.next-heap-ref (falloc fs)} (λ k → up (cellLoc (szμ F , _) k))
                              (subst (λ m → At (heapMem (floc fs₉)) (szμ F , m) 0 (node wa)) nx₈ cell₉)
                          , (λ hl ne lt′ → trans (up hl) (trans (old₉ hl lt′) (trans (cong (λ m → m hl) H₈)
                                             (trans (hf₇ hl ne) (cong (λ m → m hl) H₆)))))
                          , (λ z o → trans (sl₁₁ z) (trans (sl₁₀ z) (trans (stk₉ z (out≢ z o a b≤a Data.Nat.Properties.≤-refl))
                                       (trans (r₈ z (out≢ z o q b≤q q≤a)) (trans (sl₇ z) (trans (r₆ z (out≢ z o q b≤q q≤a))
                                         (trans (r₅ z (out≢ z o b Data.Nat.Properties.≤-refl b≤a))
                                           (trans (R₄′ z (out≢buf z o)) (trans (sl₃ z) (trans (sl₂ z) (sl₁ z)))))))))))
    where
      open In fs top
      pre = SV-Tag 1 ∷ ew l x
      node : W → List W
      node w = pre ++ w ∷ []
      node0 : W → List W
      node0 w = SV-Tag 0 ∷ ew l x ++ w ∷ []
      R₉ = instr-ctrl (c-jmp (L 5)) ∷ Rest₃
      R₈ = new ++ R₉
      R₇ = mvSS a q 1 ++ R₈
      R₆ = wr p ++ R₇
      R₅ = mvSS c q 1 ++ R₆
      R₄ = tag 1 ++ R₅
      R₃ = rd p ++ R₄
      B₃ = instr-ctrl (c-label (L 3)) ∷ R₃
      qe : q ≡ length pre + b
      qe = cong (_+ b) (sym (pre-len x))
      b<t′ : b < t
      b<t′ = Data.Nat.Properties.+-monoˡ-< b {0} {wl} (Data.Nat.Properties.≤-trans (s≤s z≤n) (last< l))
      b<p : b < p
      b<p = Data.Nat.Properties.<-trans b<t′ t<p
      b<c : b < c
      b<c = Data.Nat.Properties.<-trans b<t′ t<c
      b< : b < Fr fs
      b< = Data.Nat.Properties.≤-<-trans b≤a a<
