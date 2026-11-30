-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.CopyLoopSim — plan 0.157 S2 step 7, D513 (2): the list copy
-- loop's ROUNDS on the flat machine, from `LowerSimL`'s pieces. A round down
-- turns the cursor's node onto the reversed chain (`CopySpine.Rv`); a round
-- back restores the chain's top and builds its copy on the copy so far.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _∸_; _≤_; _<_; s≤s; z≤n; _⊔_)
import Data.Nat.Properties
open import Data.Nat.Properties using (+-comm; ≤-trans; <-≤-trans; m≤n+m; m≤m+n; +-identityʳ; +-suc)
open import Data.List using (List; []; _∷_; _++_; length)
open import Data.List.Properties using (length-++)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Data.Empty using (⊥-elim)
open import Data.Bool using (true; false)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; cong)
open import Relation.Nullary using (¬_)
open import Function using (case_of_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Flat using (Base)
open import Once.CCC.Label using (LabelId)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
  using (StoredValue; SV-Ptr; SV-Tag; AbstractTrace; instr-ctrl; c-label; c-jmp; c-branch-tag-zero; module LocState; module AllocState)
open import Once.Memory.HeapAddress using (HeapLocation; heap-loc; mkHeapRef)

module Once.LinCore.CopyLoopSim
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core fmt
open import Once.LinCore.Flat using (⟦_⟧b)
open import Once.LinCore.Keys fmt bw using (Univ)
open import Once.LinCore.Values fmt bw using (MV; mmu; Id; serial)
open import Once.LinCore.Words fmt ans bw
open import Once.LinCore.CopySpine fmt ans bw
open import Once.LinCore.LowerSimL fmt ans bw using (module SimL)
open import Once.LinCore.MoveCode using (mvPS; mvSP; mvSS)

-- ★ the scratch's arithmetic: the buffer `k + b` (`k < wl`), then `t p c a`
module Scratch (b wl : ℕ) where
  open import Once.LinCore.CopyLoop using (module Slots)
  open Slots b wl public

  -- a slot outside the scratch
  Out : ℕ → Set
  Out z = z < b ⊎ suc a ≤ z

  private
    ≤t : ∀ k → k < wl → k + b < t
    ≤t k k< = Data.Nat.Properties.+-monoˡ-< b k<

  -- (t p c a are b + wl, + 1, + 2, + 3: below suc a, at or above b)
  t≤a : t ≤ a
  t≤a = ≤-trans (Data.Nat.Properties.n≤1+n t) (≤-trans (Data.Nat.Properties.n≤1+n p) (Data.Nat.Properties.n≤1+n c))
  b≤t : b ≤ t
  b≤t = m≤n+m b wl

  buf≢t : ∀ k → k < wl → ¬ k + b ≡ t
  buf≢t k k< e = Data.Nat.Properties.<-irrefl e (≤t k k<)
  buf≢p : ∀ k → k < wl → ¬ k + b ≡ p
  buf≢p k k< e = Data.Nat.Properties.<-irrefl e (Data.Nat.Properties.<-trans (≤t k k<) (Data.Nat.Properties.n<1+n t))
  buf≢c : ∀ k → k < wl → ¬ k + b ≡ c
  buf≢c k k< e = Data.Nat.Properties.<-irrefl e (Data.Nat.Properties.<-trans (≤t k k<) (s≤s (Data.Nat.Properties.n≤1+n t)))
  buf≢a : ∀ k → k < wl → ¬ k + b ≡ a
  buf≢a k k< e = Data.Nat.Properties.<-irrefl e (<-≤-trans (≤t k k<) t≤a)

  out≢buf : ∀ z → Out z → ∀ k → k < wl → ¬ z ≡ k + b
  out≢buf z (inj₁ z<) k k< e = Data.Nat.Properties.<-irrefl e (<-≤-trans z< (m≤n+m b k))
  out≢buf z (inj₂ a≤) k k< e = Data.Nat.Properties.<-irrefl (sym e)
    (<-≤-trans (≤t k k<) (≤-trans (Data.Nat.Properties.n≤1+n t) (≤-trans (Data.Nat.Properties.n≤1+n p) (≤-trans (Data.Nat.Properties.n≤1+n c) (Data.Nat.Properties.<⇒≤ a≤)))))

  out≢ : ∀ z → Out z → ∀ y → b ≤ y → y ≤ a → ¬ z ≡ y
  out≢ z (inj₁ z<) y b≤ y≤ e = Data.Nat.Properties.<-irrefl e (<-≤-trans z< b≤)
  out≢ z (inj₂ a≤) y b≤ y≤ e = Data.Nat.Properties.<-irrefl (sym e) (<-≤-trans (s≤s y≤) a≤)

module Rounds {FS : FrameSemantics} (U : Univ) (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
              (prog : AbstractTrace) {F} (l : LoopL F) (b : ℕ) (L : ℕ → LabelId) where
  open Rel {FS} U wordOf
  open Spine {FS} U wordOf
  open SimL {FS} U wordOf
  open Steps prog
  open Scratch b (wL l)
  open import Once.LinCore.CopyLoop using (module Pieces)
  open Pieces b (wL l)
  open import Once.LinCore.LowerSim fmt ans bw using (module Sim)
  open Sim {FS} U wordOf using (slots-frame; len-mvPS; len-mvSP)
  open import Once.LinCore.Moves {FS} using (Seg; Seg-++ˡ; slot; Fr; InFr; mkInFr; infr; ln; Keep; keep-trans; module Keep)
  open import Once.CCC.Machine.Flat using (module FlatMachine)
  open FlatMachine {FS} using (FlatState; find-label; module FlatState)
  open FlatState using (floc; falloc; fpc)
  open LocState using (heapMem; halted)
  open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
  open FlatStepsAPI {FS} using (FlatSteps-++)

  wl : ℕ
  wl = wL l

  ----------------------------------------------------------------------
  -- 1. THE BUFFER'S LAST WORD (a node's link).
  ----------------------------------------------------------------------

  get-last : ∀ {sm : ℕ → Maybe W} {o} (xs : List W) y → SlotsAt sm o (xs ++ y ∷ []) → sm (length xs + o) ≡ just y
  get-last []       y (e , _)  = e
  get-last {sm} {o} (x ∷ xs) y (_ , sa) = trans (cong sm (sym (+-suc (length xs) o))) (get-last xs y sa)

  set-last : ∀ {sm sm′ : ℕ → Maybe W} {o} (xs : List W) y y′ → SlotsAt sm o (xs ++ y ∷ [])
           → sm′ (length xs + o) ≡ just y′ → (∀ z → ¬ z ≡ length xs + o → sm′ z ≡ sm z) → SlotsAt sm′ o (xs ++ y′ ∷ [])
  set-last []       y y′ (e , _)  e′ r = e′ , tt
  set-last {sm} {sm′} {o} (x ∷ xs) y y′ (e , sa) e′ r =
    trans (r o (λ eq → Data.Nat.Properties.<-irrefl eq (s≤s (m≤n+m o (length xs))))) e
    , set-last {sm} {sm′} {suc o} xs y y′ sa (trans (cong sm′ (+-suc (length xs) o)) e′) (λ z ne → r z (λ eq → ne (trans eq (sym (+-suc (length xs) o)))))

  -- a cons node's words before its link: as many as the buffer's last offset
  pre-len : ∀ x → length (SV-Tag 1 ∷ ew l x) ≡ wl ∸ 1
  pre-len x = pre-len′ l x

  ----------------------------------------------------------------------
  -- 2. KEPT ALONG A RUN.
  ----------------------------------------------------------------------

  hk : ∀ {fs fs′} → Keep [] fs fs′ → halted (floc fs) ≡ false → halted (floc fs′) ≡ false
  hk K h = trans (Keep.k-halt K) h

  fk : ∀ {fs fs′ x} → Keep [] fs fs′ → x < Fr fs → x < Fr fs′
  fk {x = x} K lt = subst (x <_) (sym (Keep.k-slots K)) lt

  private
    ≤s : ∀ {x y} → x ≤ y → x < suc y
    ≤s le = s≤s le

  -- the scratch's order: q < t < p < c < a
  q<t : q < t
  q<t = Data.Nat.Properties.+-monoˡ-< b (last< l)
  t<p : t < p
  t<p = Data.Nat.Properties.n<1+n t
  p<c : p < c
  p<c = Data.Nat.Properties.n<1+n p
  t<c : t < c
  t<c = Data.Nat.Properties.<-trans t<p p<c
  q<c : q < c
  q<c = Data.Nat.Properties.<-trans q<t t<c
  ≢> : ∀ {m n} → m < n → ¬ n ≡ m
  ≢> lt′ e = Data.Nat.Properties.<-irrefl (sym e) lt′
  ≢< : ∀ {m n} → m < n → ¬ m ≡ n
  ≢< lt′ e = Data.Nat.Properties.<-irrefl e lt′
  ≤-refl′ : c ≤ a
  ≤-refl′ = Data.Nat.Properties.n≤1+n c
  b≤p : b ≤ p
  b≤p = ≤-trans b≤t (Data.Nat.Properties.n≤1+n t)
  b≤c : b ≤ c
  b≤c = ≤-trans b≤p (Data.Nat.Properties.n≤1+n p)
  b≤q : b ≤ q
  b≤q = m≤n+m b (wl ∸ 1)
  b≤a : b ≤ a
  b≤a = ≤-trans b≤c ≤-refl′
  p≤a : p ≤ a
  p≤a = ≤-trans (Data.Nat.Properties.n≤1+n p) (Data.Nat.Properties.n≤1+n c)
  q≤a : q ≤ a
  q≤a = ≤-trans (Data.Nat.Properties.<⇒≤ q<t) t≤a

  -- the scratch's slots, inside a frame that holds `a`
  module In (fs : FlatState) (top : suc a ≤ Fr fs) where
    t< : t < Fr fs
    t< = <-≤-trans (≤s t≤a) top
    p< : p < Fr fs
    p< = <-≤-trans (≤s (≤-trans (Data.Nat.Properties.n≤1+n p) (Data.Nat.Properties.n≤1+n c))) top
    c< : c < Fr fs
    c< = <-≤-trans (≤s (Data.Nat.Properties.n≤1+n c)) top
    a< : a < Fr fs
    a< = top
    buf : InFr fs b wl
    buf = infr {hi = Fr fs} (Data.Nat.Properties.≤-refl) (≤-trans (Data.Nat.Properties.≤-reflexive (+-comm b wl)) (Data.Nat.Properties.<⇒≤ t<))
    q< : q < Fr fs
    q< = InFr.in-fr buf (wl ∸ 1) (last< l)

  ----------------------------------------------------------------------
  -- 3. ★ A ROUND DOWN (label 0 to label 0): the cursor's node `i`, whose
  -- link is to the rest `s`, turned onto the chain's top `j`; the cursor
  -- the rest.
  ----------------------------------------------------------------------

  Down : AbstractTrace
  Down = instr-ctrl (c-label (L 0)) ∷ br c (L 1) ++ rd c ++ mvSS q t 1 ++ mvSS p q 1 ++ mvSS c p 1 ++ mvSS t c 1
         ++ wr p ++ instr-ctrl (c-jmp (L 0)) ∷ []

  down-it : ∀ (fs : FlatState) {o₀ i j x} {ws : W}
          → Seg prog (fpc fs) Down → find-label prog (L 0) ≡ just o₀
          → halted (floc fs) ≡ false → suc a ≤ Fr fs
          → slot fs c ≡ just (cellPtr i) → slot fs p ≡ just (cellPtr j)
          → At (heapMem (floc fs)) i 0 (SV-Tag 1 ∷ ew l x ++ ws ∷ [])
          → wl ≤ AllocState.block-size (falloc fs) (serial i) → AllocState.freed (falloc fs) (serial i) ≡ false
          → serial i < AllocState.next-heap-ref (falloc fs)
          → Σ FlatState λ fs′ → Go fs fs′ × fpc fs′ ≡ o₀ × falloc fs′ ≡ falloc fs
              × slot fs′ c ≡ just ws × slot fs′ p ≡ just (cellPtr i)
              × At (heapMem (floc fs′)) i 0 (SV-Tag 1 ∷ ew l x ++ cellPtr j ∷ [])
              × (∀ hl → (∀ k → k < wl → ¬ hl ≡ cellLoc i k) → heapMem (floc fs′) hl ≡ heapMem (floc fs) hl)
              × (∀ z → Out z → slot fs′ z ≡ slot fs z)
  down-it fs {o₀} {i} {j} {x} {ws} s₀ fl h top ec ep ai bs nf lt =
    case lab1 fs (L 0) (proj₁ s₀ , tt) h of λ where
     (fs₁ , st₁ , S₁ , sl₁ , _) →
      let K₁ = s-keep S₁ ; g₁ = subst (λ z → Seg prog z R₁) (sym (s-pc S₁)) (proj₂ s₀) in
      case br-no fs₁ c (L 1) {i} (Seg-++ˡ prog (fpc fs₁) (br c (L 1)) R₂ g₁) (hk K₁ h) (fk K₁ c<)
                 (trans (sl₁ c) ec) (trans (cong (λ m → m (cellLoc i 0)) (s-heap S₁)) (proj₁ ai)) of λ where
       (fs₂ , st₂ , S₂ , sl₂ , _) →
        let K₂ = keep-trans K₁ (s-keep S₂) ; g₂ = seq (br c (L 1)) R₂ fs₂ g₁ (s-pc S₂)
            H₂ = trans (s-heap S₂) (s-heap S₁) ; A₂ = trans (s-alloc S₂) (s-alloc S₁) in
        case rd1 fs₂ c b wl node (Seg-++ˡ prog (fpc fs₂) (rd c) R₃ g₂) (hk K₂ h) (fk K₂ c<) (trans (sl₂ c) (trans (sl₁ c) ec))
                 (subst (λ m → At m i 0 node) (sym H₂) ai) (node-len l x ws) (frK K₂) of λ where
         (fs₃ , st₃ , S₃ , SA₃ , R₃′ , _) →
          let K₃ = keep-trans K₂ (s-keep S₃) ; g₃ = seq (rd c) R₃ fs₃ g₂ (pc-rd S₃)
              H₃ = trans (s-heap S₃) H₂ ; A₃ = trans (s-alloc S₃) A₂
              q₃ = subst (λ z → slot fs₃ z ≡ just ws) (sym qe) (get-last pre ws SA₃) in
          case mv1 fs₃ q t (Seg-++ˡ prog (fpc fs₃) (mvSS q t 1) R₄ g₃) (hk K₃ h) (fk K₃ q<) (fk K₃ t<) q₃ of λ where
           (fs₄ , st₄ , S₄ , t₄ , r₄ , _) →
            let K₄ = keep-trans K₃ (s-keep S₄) ; g₄ = seq (mvSS q t 1) R₄ fs₄ g₃ (s-pc S₄)
                H₄ = trans (s-heap S₄) H₃ ; A₄ = trans (s-alloc S₄) A₃
                p₄ = trans (r₄ p (≢> t<p)) (trans (R₃′ p (λ k k< e → buf≢p k k< (sym e))) (trans (sl₂ p) (trans (sl₁ p) ep))) in
            case mv1 fs₄ p q (Seg-++ˡ prog (fpc fs₄) (mvSS p q 1) R₅ g₄) (hk K₄ h) (fk K₄ p<) (fk K₄ q<) p₄ of λ where
             (fs₅ , st₅ , S₅ , q₅ , r₅ , _) →
              let K₅ = keep-trans K₄ (s-keep S₅) ; g₅ = seq (mvSS p q 1) R₅ fs₅ g₄ (s-pc S₅)
                  H₅ = trans (s-heap S₅) H₄ ; A₅ = trans (s-alloc S₅) A₄
                  c₅ = trans (r₅ c (≢> q<c)) (trans (r₄ c (≢> t<c)) (trans (R₃′ c (λ k k< e → buf≢c k k< (sym e))) (trans (sl₂ c) (trans (sl₁ c) ec)))) in
              case mv1 fs₅ c p (Seg-++ˡ prog (fpc fs₅) (mvSS c p 1) R₆ g₅) (hk K₅ h) (fk K₅ c<) (fk K₅ p<) c₅ of λ where
               (fs₆ , st₆ , S₆ , p₆ , r₆ , _) →
                let K₆ = keep-trans K₅ (s-keep S₆) ; g₆ = seq (mvSS c p 1) R₆ fs₆ g₅ (s-pc S₆)
                    H₆ = trans (s-heap S₆) H₅ ; A₆ = trans (s-alloc S₆) A₅
                    t₆ = trans (r₆ t (λ e → ≢> t<p (sym e))) (trans (r₅ t (≢> q<t)) t₄) in
                case mv1 fs₆ t c (Seg-++ˡ prog (fpc fs₆) (mvSS t c 1) R₇ g₆) (hk K₆ h) (fk K₆ t<) (fk K₆ c<) t₆ of λ where
                 (fs₇ , st₇ , S₇ , c₇ , r₇ , _) →
                  let K₇ = keep-trans K₆ (s-keep S₇) ; g₇ = seq (mvSS t c 1) R₇ fs₇ g₆ (s-pc S₇)
                      H₇ = trans (s-heap S₇) H₆ ; A₇ = trans (s-alloc S₇) A₆
                      SA₄ = slots-frame node (λ k k< → r₄ (k + b) (buf≢t k (subst (k <_) (node-len l x ws) k<))) SA₃
                      SA₅ = set-last {slot fs₄} {slot fs₅} pre ws (cellPtr j) SA₄ (subst (λ z → slot fs₅ z ≡ just (cellPtr j)) qe q₅)
                                     (λ z ne → r₅ z (λ e → ne (trans e qe)))
                      SA₇ = slots-frame (pre ++ cellPtr j ∷ [])
                              (λ k k< → let k<′ = subst (k <_) (node-len l x (cellPtr j)) k< in
                                        trans (r₇ (k + b) (buf≢c k k<′)) (r₆ (k + b) (buf≢p k k<′))) SA₅
                      p₇ = trans (r₇ p (λ e → ≢> p<c (sym e))) p₆ in
                  case wr1 fs₇ p b wl (pre ++ cellPtr j ∷ []) (Seg-++ˡ prog (fpc fs₇) (wr p) R₈ g₇) (hk K₇ h) (fk K₇ p<) p₇ SA₇
                           (node-len l x (cellPtr j)) (frK K₇)
                           (subst (λ al → wl ≤ AllocState.block-size al (serial i)) (sym A₇) bs)
                           (subst (λ al → AllocState.freed al (serial i) ≡ false) (sym A₇) nf)
                           (subst (λ al → serial i < AllocState.next-heap-ref al) (sym A₇) lt) of λ where
                   (fs₈ , st₈ , pc₈ , K₈′ , A₈ , at₈ , hf₈ , sl₈ , _) →
                    let K₈ = keep-trans K₇ K₈′ ; g₈ = seq (wr p) R₈ fs₈ g₇ (pc-wr fs₇ fs₈ pc₈) in
                    case jmp1 fs₈ (L 0) g₈ (hk K₈ h) fl of λ where
                     (fs₉ , st₉ , pc₉ , K₉′ , A₉ , H₉ , sl₉ , _) →
                       fs₉
                       , go _ (FlatSteps-++ st₁ (FlatSteps-++ st₂ (FlatSteps-++ st₃ (FlatSteps-++ st₄ (FlatSteps-++ st₅
                               (FlatSteps-++ st₆ (FlatSteps-++ st₇ (FlatSteps-++ st₈ st₉))))))))
                              (keep-trans K₈ K₉′)
                       , pc₉
                       , trans A₉ (trans A₈ A₇)
                       , trans (sl₉ c) (trans (sl₈ c) c₇)
                       , trans (sl₉ p) (trans (sl₈ p) p₇)
                       , subst (λ m → At m i 0 (pre ++ cellPtr j ∷ [])) (sym H₉) at₈
                       , (λ hl ne → trans (cong (λ m → m hl) H₉) (trans (hf₈ hl ne) (cong (λ m → m hl) H₇)))
                       , (λ z o → trans (sl₉ z) (trans (sl₈ z) (trans (r₇ z (out≢ z o c b≤c ≤-refl′)) (trans (r₆ z (out≢ z o p b≤p p≤a))
                                    (trans (r₅ z (out≢ z o q b≤q q≤a)) (trans (r₄ z (out≢ z o t b≤t t≤a))
                                      (trans (R₃′ z (out≢buf z o)) (trans (sl₂ z) (sl₁ z)))))))))
    where
      open Same
      open In fs top
      pre = SV-Tag 1 ∷ ew l x
      node = pre ++ ws ∷ []
      R₈ = instr-ctrl (c-jmp (L 0)) ∷ []
      R₇ = wr p ++ R₈
      R₆ = mvSS t c 1 ++ R₇
      R₅ = mvSS c p 1 ++ R₆
      R₄ = mvSS p q 1 ++ R₅
      R₃ = mvSS q t 1 ++ R₄
      R₂ = rd c ++ R₃
      R₁ = br c (L 1) ++ R₂
      qe : q ≡ length pre + b
      qe = cong (_+ b) (sym (pre-len x))
      frK : ∀ {fs′} → Keep [] fs fs′ → InFr fs′ b wl
      frK K = mkInFr (λ k k< → fk K (InFr.in-fr buf k k<))
      pc-rd : ∀ {fs₂ fs₃} → Same (suc (ln wl)) fs₂ fs₃ → fpc fs₃ ≡ length (rd c) + fpc fs₂
      pc-rd {fs₂} S = trans (s-pc S) (cong (λ n → suc n + fpc fs₂) (sym (len-mvPS 0 b wl)))
      pc-wr : ∀ fs₇ fs₈ → fpc fs₈ ≡ suc (ln wl) + fpc fs₇ → fpc fs₈ ≡ length (wr p) + fpc fs₇
      pc-wr fs₇ fs₈ e = trans e (cong (λ n → suc n + fpc fs₇) (sym (len-mvSP b 0 wl)))
