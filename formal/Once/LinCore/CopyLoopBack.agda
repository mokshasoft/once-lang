-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.CopyLoopBack — plan 0.157 S2 step 7, D513 (2): the list copy
-- loop's ROUND BACK (label 2 to label 2) on the flat machine: the chain's top
-- `i` (its link turned to the node before, `j`) gets its link back (the
-- cursor `wc`, the list restored below it) and becomes the cursor; its copy,
-- a fresh cell linked to the copy so far `wa`, becomes the copy so far.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _∸_; _≤_; _<_; s≤s; z≤n; _⊔_)
import Data.Nat.Properties
import Data.List.Properties
import Once.LinCore.MoveCode
open import Data.Nat.Properties using (≤-trans)
open import Data.List using (List; []; _∷_; _++_; length)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit using (tt)
open import Data.Bool using (false)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; cong)
open import Relation.Nullary using (¬_)
open import Function using (case_of_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Flat using (Base)
open import Once.CCC.Label using (LabelId)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
  using (StoredValue; SV-Tag; AbstractTrace; instr-ctrl; c-label; c-jmp; module LocState; module AllocState)
open import Once.Memory.HeapAddress using (HeapLocation; HeapRef; heap-loc; mkHeapRef)

module Once.LinCore.CopyLoopBack
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core fmt
open import Once.LinCore.Flat using (⟦_⟧b)
open import Once.LinCore.Keys fmt bw using (Univ)
open import Once.LinCore.Values fmt bw using (Id; serial; szμ)
open import Once.LinCore.Words fmt ans bw
open import Once.LinCore.CopySpine fmt ans bw
open import Once.LinCore.LowerSimL fmt ans bw using (module SimL)
open import Once.LinCore.CopyLoopSim fmt ans bw using (module Scratch; module Rounds)
open import Once.LinCore.MoveCode using (mvSS)

module Back {FS : FrameSemantics} (U : Univ) (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
            (prog : AbstractTrace) {F} (l : LoopL F) (b : ℕ) (L : ℕ → LabelId) where
  open Rel {FS} U wordOf
  open Spine {FS} U wordOf
  open SimL {FS} U wordOf
  open Steps prog
  open Scratch b (wL l)
  open Rounds U wordOf prog l b L
  open import Once.LinCore.CopyLoop using (module Pieces)
  open Pieces b (wL l)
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

  Back : AbstractTrace
  Back = instr-ctrl (c-label (L 2)) ∷ br p (L 3) ++ rd p ++ mvSS q t 1 ++ mvSS c q 1 ++ mvSS p c 1 ++ mvSS t p 1
         ++ wr c ++ mvSS a q 1 ++ new ++ instr-ctrl (c-jmp (L 2)) ∷ []

  back-it : ∀ (fs : FlatState) {o₂ i j x} {wc wa : W}
          → Seg prog (fpc fs) Back → find-label prog (L 2) ≡ just o₂
          → halted (floc fs) ≡ false → suc a ≤ Fr fs
          → slot fs p ≡ just (cellPtr i) → slot fs c ≡ just wc → slot fs a ≡ just wa
          → At (heapMem (floc fs)) i 0 (SV-Tag 1 ∷ ew l x ++ cellPtr j ∷ [])
          → wl ≤ AllocState.block-size (falloc fs) (serial i) → AllocState.freed (falloc fs) (serial i) ≡ false
          → serial i < AllocState.next-heap-ref (falloc fs)
          → AllocState.freed (falloc fs) (AllocState.next-heap-ref (falloc fs)) ≡ false
          → let n = AllocState.next-heap-ref (falloc fs) in
            Σ FlatState λ fs′ → Go fs fs′ × fpc fs′ ≡ o₂
              × AllocState.next-heap-ref (falloc fs′) ≡ suc n × AllocState.block-size (falloc fs′) n ≡ 1 ⊔ wl
              × slot fs′ c ≡ just (cellPtr i) × slot fs′ p ≡ just (cellPtr j) × slot fs′ a ≡ just (cellPtr (szμ F , n))
              × At (heapMem (floc fs′)) i 0 (SV-Tag 1 ∷ ew l x ++ wc ∷ [])
              × At (heapMem (floc fs′)) (szμ F , n) 0 (SV-Tag 1 ∷ ew l x ++ wa ∷ [])
              × (∀ hl → (∀ k → k < wl → ¬ hl ≡ cellLoc i k) → HeapRef.ref-id (HeapLocation.heap-ref hl) < n
                   → heapMem (floc fs′) hl ≡ heapMem (floc fs) hl)
              × (∀ z → Out z → slot fs′ z ≡ slot fs z)
  back-it fs {o₂} {i} {j} {x} {wc} {wa} s₀ fl h top ep ec ea ai bs nf lt fz =
    case lab1 fs (L 2) (proj₁ s₀ , tt) h of λ where
     (fs₁ , st₁ , S₁ , sl₁ , _) →
      let K₁ = s-keep S₁ ; g₁ = subst (λ z → Seg prog z R₁) (sym (s-pc S₁)) (proj₂ s₀) in
      case br-no fs₁ p (L 3) {i} (Seg-++ˡ prog (fpc fs₁) (br p (L 3)) R₂ g₁) (hk K₁ h) (fk K₁ p<)
                 (trans (sl₁ p) ep) (trans (cong (λ m → m (cellLoc i 0)) (s-heap S₁)) (proj₁ ai)) of λ where
       (fs₂ , st₂ , S₂ , sl₂ , _) →
        let K₂ = keep-trans K₁ (s-keep S₂) ; g₂ = seq (br p (L 3)) R₂ fs₂ g₁ (s-pc S₂)
            H₂ = trans (s-heap S₂) (s-heap S₁) ; A₂ = trans (s-alloc S₂) (s-alloc S₁) in
        case rd1 fs₂ p b wl (node (cellPtr j)) (Seg-++ˡ prog (fpc fs₂) (rd p) R₃ g₂) (hk K₂ h) (fk K₂ p<) (trans (sl₂ p) (trans (sl₁ p) ep))
                 (subst (λ m → At m i 0 (node (cellPtr j))) (sym H₂) ai) (node-len l x (cellPtr j)) (frK K₂) of λ where
         (fs₃ , st₃ , S₃ , SA₃ , R₃′ , _) →
          let K₃ = keep-trans K₂ (s-keep S₃) ; g₃ = seq (rd p) R₃ fs₃ g₂ (pc-rd fs₂ fs₃ (s-pc S₃))
              H₃ = trans (s-heap S₃) H₂ ; A₃ = trans (s-alloc S₃) A₂
              q₃ = subst (λ z → slot fs₃ z ≡ just (cellPtr j)) (sym qe) (get-last pre (cellPtr j) SA₃) in
          case mv1 fs₃ q t (Seg-++ˡ prog (fpc fs₃) (mvSS q t 1) R₄ g₃) (hk K₃ h) (fk K₃ q<) (fk K₃ t<) q₃ of λ where
           (fs₄ , st₄ , S₄ , t₄ , r₄ , _) →
            let K₄ = keep-trans K₃ (s-keep S₄) ; g₄ = seq (mvSS q t 1) R₄ fs₄ g₃ (s-pc S₄)
                H₄ = trans (s-heap S₄) H₃ ; A₄ = trans (s-alloc S₄) A₃
                c₄ = trans (r₄ c (≢> t<c)) (trans (R₃′ c (λ k k< e → buf≢c k k< (sym e))) (trans (sl₂ c) (trans (sl₁ c) ec))) in
            case mv1 fs₄ c q (Seg-++ˡ prog (fpc fs₄) (mvSS c q 1) R₅ g₄) (hk K₄ h) (fk K₄ c<) (fk K₄ q<) c₄ of λ where
             (fs₅ , st₅ , S₅ , q₅ , r₅ , _) →
              let K₅ = keep-trans K₄ (s-keep S₅) ; g₅ = seq (mvSS c q 1) R₅ fs₅ g₄ (s-pc S₅)
                  H₅ = trans (s-heap S₅) H₄ ; A₅ = trans (s-alloc S₅) A₄
                  p₅ = trans (r₅ p (≢> (Data.Nat.Properties.<-trans q<t t<p))) (trans (r₄ p (≢> t<p))
                         (trans (R₃′ p (λ k k< e → buf≢p k k< (sym e))) (trans (sl₂ p) (trans (sl₁ p) ep)))) in
              case mv1 fs₅ p c (Seg-++ˡ prog (fpc fs₅) (mvSS p c 1) R₆ g₅) (hk K₅ h) (fk K₅ p<) (fk K₅ c<) p₅ of λ where
               (fs₆ , st₆ , S₆ , c₆ , r₆ , _) →
                let K₆ = keep-trans K₅ (s-keep S₆) ; g₆ = seq (mvSS p c 1) R₆ fs₆ g₅ (s-pc S₆)
                    H₆ = trans (s-heap S₆) H₅ ; A₆ = trans (s-alloc S₆) A₅
                    t₆ = trans (r₆ t (≢< t<c)) (trans (r₅ t (≢> q<t)) t₄) in
                case mv1 fs₆ t p (Seg-++ˡ prog (fpc fs₆) (mvSS t p 1) R₇ g₆) (hk K₆ h) (fk K₆ t<) (fk K₆ p<) t₆ of λ where
                 (fs₇ , st₇ , S₇ , p₇ , r₇ , _) →
                  let K₇ = keep-trans K₆ (s-keep S₇) ; g₇ = seq (mvSS t p 1) R₇ fs₇ g₆ (s-pc S₇)
                      H₇ = trans (s-heap S₇) H₆ ; A₇ = trans (s-alloc S₇) A₆
                      SA₄ = slots-frame (node (cellPtr j)) (λ k k< → r₄ (k + b) (buf≢t k (subst (k <_) (node-len l x (cellPtr j)) k<))) SA₃
                      SA₅ = set-last {slot fs₄} {slot fs₅} pre (cellPtr j) wc SA₄ (subst (λ z → slot fs₅ z ≡ just wc) qe q₅)
                                     (λ z ne → r₅ z (λ e → ne (trans e qe)))
                      SA₇ = slots-frame (node wc)
                              (λ k k< → let k<′ = subst (k <_) (node-len l x wc) k< in
                                        trans (r₇ (k + b) (buf≢p k k<′)) (r₆ (k + b) (buf≢c k k<′))) SA₅
                      c₇ = trans (r₇ c (≢> p<c)) c₆ in
                  case wr1 fs₇ c b wl (node wc) (Seg-++ˡ prog (fpc fs₇) (wr c) R₈ g₇) (hk K₇ h) (fk K₇ c<) c₇ SA₇
                           (node-len l x wc) (frK K₇)
                           (subst (λ al → wl ≤ AllocState.block-size al (serial i)) (sym A₇) bs)
                           (subst (λ al → AllocState.freed al (serial i) ≡ false) (sym A₇) nf)
                           (subst (λ al → serial i < AllocState.next-heap-ref al) (sym A₇) lt) of λ where
                   (fs₈ , st₈ , pc₈ , K₈′ , A₈′ , at₈ , hf₈ , sl₈ , _) →
                    let K₈ = keep-trans K₇ K₈′ ; g₈ = seq (wr c) R₈ fs₈ g₇ (pc-wr fs₇ fs₈ pc₈) ; A₈ = trans A₈′ A₇
                        a₈ = trans (sl₈ a) (trans (r₇ a (≢> (Data.Nat.Properties.<-trans p<c (Data.Nat.Properties.n<1+n c))))
                               (trans (r₆ a (≢> (Data.Nat.Properties.n<1+n c))) (trans (r₅ a (≢> (Data.Nat.Properties.<-≤-trans q<c (Data.Nat.Properties.n≤1+n c))))
                                 (trans (r₄ a (≢> (Data.Nat.Properties.<-≤-trans t<c (Data.Nat.Properties.n≤1+n c))))
                                   (trans (R₃′ a (λ k k< e → buf≢a k k< (sym e))) (trans (sl₂ a) (trans (sl₁ a) ea))))))) in
                    case mv1 fs₈ a q (Seg-++ˡ prog (fpc fs₈) (mvSS a q 1) R₉ g₈) (hk K₈ h) (fk K₈ a<) (fk K₈ q<) a₈ of λ where
                     (fs₉ , st₉ , S₉ , q₉ , r₉ , _) →
                      let K₉ = keep-trans K₈ (s-keep S₉) ; g₉ = seq (mvSS a q 1) R₉ fs₉ g₈ (s-pc S₉) ; A₉ = trans (s-alloc S₉) A₈
                          SA₈ = slots-frame (node wc) (λ k k< → sl₈ (k + b)) SA₇
                          SA₉ = set-last {slot fs₈} {slot fs₉} pre wc wa SA₈ (subst (λ z → slot fs₉ z ≡ just wa) qe q₉)
                                         (λ z ne → r₉ z (λ e → ne (trans e qe)))
                          n₉ = trans (cong AllocState.next-heap-ref A₉) refl in
                      case new1 fs₉ a b wl (szμ F) (node wa) (Seg-++ˡ prog (fpc fs₉) new R₁₀ g₉) (hk K₉ h) (fk K₉ a<) (frK K₉) SA₉
                               (node-len l x wa) (trans (cong (λ al → AllocState.freed al (AllocState.next-heap-ref al)) A₉) fz) of λ where
                       (fs₁₀ , st₁₀ , Rn , cell₁₀ , top₁₀ , stk₁₀) →
                        let K₁₀ = keep-trans K₉ (RanW.r-keep Rn)
                            g₁₀ = seq new R₁₀ fs₁₀ g₉ (pc-new fs₉ fs₁₀ (RanW.r-pc Rn)) in
                        case jmp1 fs₁₀ (L 2) g₁₀ (hk K₁₀ h) fl of λ where
                         (fs₁₁ , st₁₁ , pc₁₁ , K₁₁′ , A₁₁ , H₁₁ , sl₁₁ , _) →
                          let nx₉ : AllocState.next-heap-ref (falloc fs₉) ≡ AllocState.next-heap-ref (falloc fs)
                              nx₉ = cong AllocState.next-heap-ref A₉
                              -- i's block, below the counter: untouched by the fresh cell
                              old₁₀ : ∀ hl → HeapRef.ref-id (HeapLocation.heap-ref hl) < AllocState.next-heap-ref (falloc fs)
                                    → heapMem (floc fs₁₀) hl ≡ heapMem (floc fs₉) hl
                              old₁₀ hl lt′ = RanW.r-old Rn hl (subst (_ <_) (sym nx₉) lt′) (λ ())
                              H₉ = s-heap S₉
                          in
                          fs₁₁
                          , go _ (FlatSteps-++ st₁ (FlatSteps-++ st₂ (FlatSteps-++ st₃ (FlatSteps-++ st₄ (FlatSteps-++ st₅
                                  (FlatSteps-++ st₆ (FlatSteps-++ st₇ (FlatSteps-++ st₈ (FlatSteps-++ st₉ (FlatSteps-++ st₁₀ st₁₁))))))))))
                                 (keep-trans K₁₀ K₁₁′)
                          , pc₁₁
                          , trans (cong AllocState.next-heap-ref A₁₁) (trans (RanW.r-next Rn) (cong suc nx₉))
                          , trans (cong (λ al → AllocState.block-size al (AllocState.next-heap-ref (falloc fs))) A₁₁)
                                  (subst (λ m → AllocState.block-size (falloc fs₁₀) m ≡ 1 ⊔ wl) nx₉ (proj₁ (RanW.r-born Rn)))
                          , trans (sl₁₁ c) (trans (stk₁₀ c (≢< (Data.Nat.Properties.n<1+n c))) (trans (r₉ c (≢> q<c)) (trans (sl₈ c) c₇)))
                          , trans (sl₁₁ p) (trans (stk₁₀ p (≢< (Data.Nat.Properties.<-trans p<c (Data.Nat.Properties.n<1+n c))))
                              (trans (r₉ p (≢> (Data.Nat.Properties.<-trans q<t t<p))) (trans (sl₈ p) p₇)))
                          , trans (sl₁₁ a) (subst (λ m → slot fs₁₀ a ≡ just (cellPtr (szμ F , m))) nx₉ top₁₀)
                          , subst (λ m → At m i 0 (node wc)) (sym H₁₁)
                              (At-frame {heapMem (floc fs₉)} {heapMem (floc fs₁₀)} {i}
                                 (λ k → old₁₀ (cellLoc i k) lt) (subst (λ m → At m i 0 (node wc)) (sym H₉) at₈))
                          , subst (λ m → At m (szμ F , AllocState.next-heap-ref (falloc fs)) 0 (node wa)) (sym H₁₁)
                              (subst (λ m → At (heapMem (floc fs₁₀)) (szμ F , m) 0 (node wa)) nx₉ cell₁₀)
                          , (λ hl ne lt′ → trans (cong (λ m → m hl) H₁₁) (trans (old₁₀ hl lt′) (trans (cong (λ m → m hl) H₉)
                                             (trans (hf₈ hl ne) (cong (λ m → m hl) H₇)))))
                          , (λ z o → trans (sl₁₁ z) (trans (stk₁₀ z (out≢ z o a b≤a Data.Nat.Properties.≤-refl)) (trans (r₉ z (out≢ z o q b≤q q≤a))
                                       (trans (sl₈ z) (trans (r₇ z (out≢ z o p b≤p p≤a)) (trans (r₆ z (out≢ z o c b≤c ≤-refl′))
                                         (trans (r₅ z (out≢ z o q b≤q q≤a)) (trans (r₄ z (out≢ z o t b≤t t≤a))
                                           (trans (R₃′ z (out≢buf z o)) (trans (sl₂ z) (sl₁ z)))))))))))
    where
      open In fs top
      pre = SV-Tag 1 ∷ ew l x
      node : W → List W
      node w = pre ++ w ∷ []
      R₁₁ = instr-ctrl (c-jmp (L 2)) ∷ []
      R₁₀ = R₁₁
      R₉ = new ++ R₁₀
      R₈ = mvSS a q 1 ++ R₉
      R₇ = wr c ++ R₈
      R₆ = mvSS t p 1 ++ R₇
      R₅ = mvSS p c 1 ++ R₆
      R₄ = mvSS c q 1 ++ R₅
      R₃ = mvSS q t 1 ++ R₄
      R₂ = rd p ++ R₃
      R₁ = br p (L 3) ++ R₂
      qe : q ≡ length pre + b
      qe = cong (_+ b) (sym (pre-len x))
      frK : ∀ {fs′} → Keep [] fs fs′ → InFr fs′ b wl
      frK K = mkInFr (λ k k< → fk K (InFr.in-fr buf k k<))
      pc-rd : ∀ fs₂ fs₃ → fpc fs₃ ≡ suc (ln wl) + fpc fs₂ → fpc fs₃ ≡ length (rd p) + fpc fs₂
      pc-rd fs₂ fs₃ e = trans e (cong (λ n → suc n + fpc fs₂) (sym (len-mvPS 0 b wl)))
      pc-wr : ∀ fs₇ fs₈ → fpc fs₈ ≡ suc (ln wl) + fpc fs₇ → fpc fs₈ ≡ length (wr c) + fpc fs₇
      pc-wr fs₇ fs₈ e = trans e (cong (λ n → suc n + fpc fs₇) (sym (len-mvSP b 0 wl)))
      pc-new : ∀ fs₉ fs₁₀ → fpc fs₁₀ ≡ suc (suc (ln wl + 2)) + fpc fs₉ → fpc fs₁₀ ≡ length new + fpc fs₉
      pc-new fs₉ fs₁₀ e = trans e (cong (_+ fpc fs₉) (sym len-new))
        where
          len-new : length new ≡ suc (suc (ln wl + 2))
          len-new = trans (cong (λ z → suc (suc z)) (Data.List.Properties.length-++ (Once.LinCore.MoveCode.mvSP b 0 wl)))
                          (cong (λ z → suc (suc (z + 2))) (len-mvSP b 0 wl))
