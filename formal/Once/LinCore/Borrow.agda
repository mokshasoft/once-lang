-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.Borrow — plan 0.157 D2/D7, D513: ★ THE BORROW RULE over the
-- core's runs. A run frees only what is its own: no event of its trace frees
-- a cell of the frame's rest (`Pre`'s `r`: what is lent to it, and what the
-- saved frames hold), at ANY point of the trace — so a lent cell is only ever
-- read while it is lent. `exchange`'s frame rule says the rest is as it was
-- at the END; this says it is never touched on the way. Proved once, by
-- `exchange`'s induction (one clause per kind, D508); every in-place pass of
-- S3 cites it.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _+_; _≤_; z≤n; s≤s)
open import Data.Nat.Properties using (≤-trans; ≤-reflexive; m≤m+n; m≤n+m; n≤0⇒n≡0; +-monoˡ-≤; +-assoc; +-comm)
open import Data.List using (List; []; _∷_; _++_)
open import Data.List.Properties using (++-identityʳ)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.All.Properties using (++⁺)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst; trans; cong)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers; T)
open import Agda.Builtin.Sigma using (_,_; fst; snd)
open import Once.LinCore.Flat using (Base)
open import Once.LinCore.Free using (_≼_; []≼; ∷≼; Weave; w-[]; w-run; w-tmp)

module Once.LinCore.Borrow
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core fmt
open import Once.LinCore.Values fmt bw
open import Once.LinCore.Events fmt ans bw
open import Once.LinCore.Frame fmt ans bw using (exchange; exchange-map; pre-l; pre-r; pre-free; pre-reuse; lent-w)

------------------------------------------------------------------------
-- 1. THE STATEMENT: every free of the trace is of a cell the rest has none of.
------------------------------------------------------------------------

FreeOff : Heap → Ev → Set
FreeOff r (alloc _)   = ⊤
FreeOff r (free j)    = r j ≡ 0
FreeOff r (peek _)    = ⊤
FreeOff r (io _ _ _)  = ⊤
FreeOff r (stp _ _)   = ⊤
FreeOff r (tmp _)     = ⊤

Spare : Heap → Trace → Set
Spare r t = All (FreeOff r) t

------------------------------------------------------------------------
-- 2. ITS LAWS: a smaller rest, a prefix, temporaries woven in.
------------------------------------------------------------------------

private
  off-≤ : ∀ {r r′ : Heap} → (∀ i → r i ≤ r′ i) → ∀ ev → FreeOff r′ ev → FreeOff r ev
  off-≤ le (alloc _)  p = tt
  off-≤ le (free j)   p = n≤0⇒n≡0 (subst (_ ≤_) p (le j))
  off-≤ le (peek _)   p = tt
  off-≤ le (io _ _ _) p = tt
  off-≤ le (stp _ _)  p = tt
  off-≤ le (tmp _)    p = tt

spare-≤ : ∀ {r r′ : Heap} {t} → (∀ i → r i ≤ r′ i) → Spare r′ t → Spare r t
spare-≤ le []       = []
spare-≤ le (p ∷ ps) = off-≤ le _ p ∷ spare-≤ le ps

-- the rest beside more of the frame
spare-+ : ∀ {r : Heap} (K : Heap) {t} → Spare (λ i → K i + r i) t → Spare r t
spare-+ {r} K = spare-≤ (λ i → m≤n+m (r i) (K i))

spare-≼ : ∀ {r t t′} → t′ ≼ t → Spare r t → Spare r t′
spare-≼ []≼     _        = []
spare-≼ (∷≼ q)  (p ∷ ps) = p ∷ spare-≼ q ps

spare-weave : ∀ {r t ts t′} → Weave tmp t ts t′ → Spare r t → Spare r t′
spare-weave w-[]      []       = []
spare-weave (w-run w) (p ∷ ps) = p ∷ spare-weave w ps
spare-weave (w-tmp w) ps       = tt ∷ spare-weave w ps

------------------------------------------------------------------------
-- 3. THE LEAVES' TRACES: a copy only allocates; a free frees the value's own.
------------------------------------------------------------------------

-- ★ a cell of the run's input is none of the rest's (`Pre`: at most one owner)
off-of : ∀ {h n A} {v : MV A} {r} → Pre h n v r → ∀ j → 1 ≤ cnt v j → r j ≡ 0
off-of {v = v} {r} pre j p = one (≤-trans (+-monoˡ-≤ (r j) p) (≤-trans (Pre.sub pre j) (Pre.le1 pre j)))
  where one : ∀ {x} → 1 + x ≤ 1 → x ≡ 0
        one (s≤s z≤n) = refl

private
  -- a cell's own count in a value holding it
  own1 : ∀ j (X : ℕ) → 1 ≤ δ j j + X
  own1 j X = ≤-trans (≤-reflexive (sym (δ-same j))) (m≤m+n (δ j j) X)
  own2 : ∀ j (X Y : ℕ) → 1 ≤ (δ j j + X) + Y
  own2 j X Y = ≤-trans (own1 j X) (m≤m+n (δ j j + X) Y)
  sub-assoc : ∀ {h : Heap} {rf : Heap} j (x a : Heap) → (∀ k → ((δ j k + x k) + a k) + rf k ≤ h k)
            → ∀ k → (δ j k + (x k + a k)) + rf k ≤ h k
  sub-assoc {h} {rf} j x a sb k = subst (λ z → z + rf k ≤ h k) (+-assoc (δ j k) (x k) (a k)) (sb k)

copy-spare : ∀ {A} (v : MV A) n {r} → Spare r (snd (snd (copy v n)))
copy-spare mone n = []
copy-spare (mpair a b) n = ++⁺ (copy-spare a n) (copy-spare b (fst (snd (copy a n))))
copy-spare (minl a) n = copy-spare a n
copy-spare (minr b) n = copy-spare b n
copy-spare (mbase x) n = []
copy-spare (mmu i v) n = ++⁺ (copy-spare v n) (tt ∷ [])
copy-spare (mct x) n = copy-spare x n
copy-spare (mfn i c x) n = ++⁺ (copy-spare x n) (tt ∷ [])
copy-spare (mnu i p) n = ++⁺ (copy-spare p n) (tt ∷ [])

freeAll-spare : ∀ {A} (v : MV A) {r : Heap} → (∀ j → 1 ≤ cnt v j → r j ≡ 0) → Spare r (freeAll v)
freeAll-spare mone k = []
freeAll-spare (mpair a b) k =
  ++⁺ (freeAll-spare a (λ j p → k j (≤-trans p (m≤m+n (cnt a j) (cnt b j)))))
      (freeAll-spare b (λ j p → k j (≤-trans p (m≤n+m (cnt b j) (cnt a j)))))
freeAll-spare (minl a) k = freeAll-spare a k
freeAll-spare (minr b) k = freeAll-spare b k
freeAll-spare (mbase x) k = []
freeAll-spare (mmu i v) k =
  k i (≤-trans (≤-reflexive (sym (δ-same i))) (m≤m+n (δ i i) (cnt v i))) ∷ freeAll-spare v (λ j p → k j (≤-trans p (m≤n+m (cnt v j) (δ i j))))
freeAll-spare (mct x) k = freeAll-spare x k
freeAll-spare (mfn i c x) k =
  k i (≤-trans (≤-reflexive (sym (δ-same i))) (m≤m+n (δ i i) (cnt x i))) ∷ freeAll-spare x (λ j p → k j (≤-trans p (m≤n+m (cnt x j) (δ i j))))
freeAll-spare (mnu i p) k =
  k i (≤-trans (≤-reflexive (sym (δ-same i))) (m≤m+n (δ i i) (cnt p i))) ∷ freeAll-spare p (λ j q → k j (≤-trans q (m≤n+m (cnt p j) (δ i j))))

-- an op's path touches no cell
op-spare : ∀ {X} {b : T X} {t res r} → OpPath b t res → Spare r t
op-spare p-ret      = []
op-spare (p-call q) = tt ∷ op-spare q
op-spare p-halt     = tt ∷ []
op-spare p-cut      = []

------------------------------------------------------------------------
-- 4. ★ THE THEOREM, by `exchange`'s induction: at each free, the cell is the
-- current input's, so none of the rest's (`off-of`).
------------------------------------------------------------------------

SpX : ∀ {E A} (e : MV E) (v : MV A) (n : ℕ) (t : Trace) → Set
SpX e v n t = ∀ {h r} → Pre h n v r → Lent e r → Spare r t

spare-leaf : ∀ {Γ} {ds : Defs Γ} {E A B} {f : Tm Γ E A B} {e v w n n′ t} → Leaf ds f e v n w n′ t → SpX e v n t
spare-leaf (lf-dup {v = v} {n}) pre lent = copy-spare v n
spare-leaf (lf-drop {v = v}) pre lent = freeAll-spare v (off-of pre)
spare-leaf lf-In pre lent = tt ∷ []
spare-leaf (lf-Outμ {v = v} {i = j}) pre lent = off-of pre j (own1 j (cnt v j)) ∷ []
spare-leaf (lf-copy {e = e} {n}) pre lent = copy-spare e n
spare-leaf lf-lam pre lent = tt ∷ []
spare-leaf lf-lamω pre lent = tt ∷ []
spare-leaf lf-lamωᶜ pre lent = tt ∷ []
spare-leaf lf-unf pre lent = tt ∷ []

spare-view : ∀ {Γ} {ds : Defs Γ} {E A B E′ A′} {f : Tm Γ E A B} {g : Tm Γ E′ A′ B} {e v e′ v′ t₀ n t}
           → View f e v g e′ v′ t₀ → SpX e′ v′ n t → SpX e v n (t₀ ++ t)
spare-view vw-case₁ sp pre lent = sp record { le1 = Pre.le1 pre ; above = Pre.above pre ; sub = Pre.sub pre } lent
spare-view vw-case₂ sp pre lent = sp record { le1 = Pre.le1 pre ; above = Pre.above pre ; sub = Pre.sub pre } lent
spare-view vw-lift sp pre lent = sp pre lent₀
spare-view (vw-fst {e₁ = e₁} {e₂}) sp pre lent = sp pre (λ i p → lent i (≤-trans p (m≤m+n (cnt e₁ i) (cnt e₂ i))))
spare-view (vw-snd {e₁ = e₁} {e₂}) sp pre lent = sp pre (λ i p → lent i (≤-trans p (m≤n+m (cnt e₂ i) (cnt e₁ i))))
spare-view vw-caseE₁ sp pre lent = sp pre lent
spare-view vw-caseE₂ sp pre lent = sp pre lent
spare-view (vw-out {i = i} {v}) sp pre lent = tt ∷ sp pre (λ j p → lent j (≤-trans p (m≤n+m (cnt v j) (δ i j))))

spare-call : ∀ {Γ} {ds : Defs Γ} {E A B Δ E′ A′} {f : Tm Γ E A B} {ds′ : Defs Δ} {g : Tm Δ E′ A′ B} {e v e′ v′ t₀ n t}
           → Call ds f e v ds′ g e′ v′ t₀ → SpX e′ v′ n t → SpX e v n (t₀ ++ t)
spare-call (cl-app _) sp pre lent = sp record { le1 = Pre.le1 pre ; above = Pre.above pre ; sub = Pre.sub pre } lent₀
spare-call (cl-bapp _) sp pre lent = sp pre lent
spare-call (cl-ev {i = j} {x} {a}) sp {h} {rf} pre lent =
  let (_ , le′ , sb′ , _) = free-step j (λ k → cnt x k + cnt a k) h rf (Pre.le1 pre) (sub-assoc j (cnt x) (cnt a) (Pre.sub pre))
  in off-of pre j (own2 j (cnt x j) (cnt a j)) ∷ sp (pre-free {v′ = mpair x a} j pre le′ sb′) lent₀
spare-call (cl-evω {i = j} {x} {a}) sp {h} {rf} pre lent =
  let (_ , le′ , sb′ , _) = free-step j (λ k → cnt x k + cnt a k) h rf (Pre.le1 pre) (sub-assoc j (cnt x) (cnt a) (Pre.sub pre))
  in off-of pre j (own2 j (cnt x j) (cnt a j)) ∷ sp (pre-free {v′ = mpair x a} j pre le′ sb′) lent₀
spare-call (cl-evωᶜ {i = j} {x} {a}) sp {h} {rf} pre lent =
  let (_ , le′ , sb′ , _) = free-step j (λ k → cnt x k + cnt a k) h rf (Pre.le1 pre) (sub-assoc j (cnt x) (cnt a) (Pre.sub pre))
  in off-of pre j (own2 j (cnt x j) (cnt a j)) ∷ sp (pre-free {v′ = mpair x a} j pre le′ sb′) lent₀
spare-call (cl-nout {i = j} {p}) sp {h} {rf} pre lent =
  let (_ , le′ , sb′ , _) = free-step j (cnt p) h rf (Pre.le1 pre) (Pre.sub pre)
  in off-of pre j (own1 j (cnt p j)) ∷ sp (pre-free {v′ = p} j pre le′ sb′) lent₀
spare-call (cl-bev {i = i} {x}) sp pre lent = tt ∷ sp pre (λ j p → lent j (≤-trans p (m≤n+m (cnt x j) (δ i j))))
spare-call (cl-bevᶜ {i = i} {x}) sp pre lent = tt ∷ sp pre (λ j p → lent j (≤-trans p (m≤n+m (cnt x j) (δ i j))))

spare-map : ∀ {Γ} {ds : Defs Γ} {E A F} {alg : Tm Γ E (LF∙ F A) A} {e : MV E} {G x n o t} → RunMap ds F alg e G x n o t
          → SpX e x n t

-- ★ the borrow rule: a run frees nothing of the frame's rest, at any point
spare : ∀ {Γ} {ds : Defs Γ} {E A B} {f : Tm Γ E A B} {e v o n t} → Run ds f e v n o t → SpX e v n t
spare (r-move π) pre lent = []
spare (r-∘ rg (go-on rf)) pre lent =
  let (okg , eqg) = exchange rg pre lent in ++⁺ (spare rg pre lent) (spare rf (post rg pre okg eqg) lent)
spare (r-∘ rg stopped) pre lent = ++⁺ (spare rg pre lent) []
spare (r-⊗ {c = c} rf (go-on {u = a′} (fm-gives rg))) {h} {r} pre lent =
  let (oka , eqa) = exchange rf (pre-l pre) (lent-w (cnt c) lent)
  in ++⁺ (spare-+ (cnt c) (spare rf (pre-l pre) (lent-w (cnt c) lent)))
         (spare-+ (cnt a′) (spare rg (pre-r {a′ = a′} {c} {r} (post rf (pre-l pre) oka eqa)) (lent-w (cnt a′) lent)))
spare (r-⊗ {c = c} rf (go-on {u = a′} (fm-stop rg))) {h} {r} pre lent =
  let (oka , eqa) = exchange rf (pre-l pre) (lent-w (cnt c) lent)
  in ++⁺ (spare-+ (cnt c) (spare rf (pre-l pre) (lent-w (cnt c) lent)))
         (spare-+ (cnt a′) (spare rg (pre-r {a′ = a′} {c} {r} (post rf (pre-l pre) oka eqa)) (lent-w (cnt a′) lent)))
spare (r-⊗ {c = c} rf stopped) pre lent = ++⁺ (spare-+ (cnt c) (spare rf (pre-l pre) (lent-w (cnt c) lent))) []
spare (r-leaf l) pre lent = spare-leaf l pre lent
spare {ds = ds} (r-view vw r) pre lent = spare-view {ds = ds} vw (spare r) pre lent
spare (r-call c r) pre lent = spare-call c (spare r) pre lent
spare (r-cata {i = j} {v} {t₁ = t₁} now rm (go-on {u = u} ra)) {h} {r} pre lent =
  let (_ , le′ , sb′ , _) = free-step j (cnt v) h r (Pre.le1 pre) (Pre.sub pre)
      pre′ = pre-free {v′ = v} j pre le′ sb′
      (okm , eqm) = exchange-map rm pre′ lent
  in off-of pre j (own1 j (cnt v j))
     ∷ ++⁺ (spare-map rm pre′ lent) (spare ra (post-gen {v = v} {w = u} {t = t₁} {r = r} (mono-map rm) (below-map rm) pre′ okm eqm) lent)
spare (r-cata {i = j} {v} now rm stopped) {h} {r} pre lent =
  let (_ , le′ , sb′ , _) = free-step j (cnt v) h r (Pre.le1 pre) (Pre.sub pre)
  in off-of pre j (own1 j (cnt v j)) ∷ ++⁺ (spare-map rm (pre-free {v′ = v} j pre le′ sb′) lent) []
spare (r-cata {i = j} {v} {t₁ = t₁} late rm (go-on {u = u} {o = gives w n′} ra)) {h} {r} pre lent =
  let (okm , eqm) = exchange-map rm (pre-reuse pre) (lent-w (δ j) lent)
      pre₁ = post-gen {v = v} {w = u} {t = t₁} {r = λ i → δ j i + r i} (mono-map rm) (below-map rm) (pre-reuse pre) okm eqm
  in ++⁺ (++⁺ (spare-+ (δ j) (spare-map rm (pre-reuse pre) (lent-w (δ j) lent))) (spare-+ (δ j) (spare ra pre₁ (lent-w (δ j) lent))))
         (off-of pre j (own1 j (cnt v j)) ∷ [])
spare (r-cata {i = j} {v} {t₁ = t₁} late rm (go-on {u = u} {o = stop y} ra)) {h} {r} pre lent =
  let (okm , eqm) = exchange-map rm (pre-reuse pre) (lent-w (δ j) lent)
      pre₁ = post-gen {v = v} {w = u} {t = t₁} {r = λ i → δ j i + r i} (mono-map rm) (below-map rm) (pre-reuse pre) okm eqm
  in ++⁺ (++⁺ (spare-+ (δ j) (spare-map rm (pre-reuse pre) (lent-w (δ j) lent))) (spare-+ (δ j) (spare ra pre₁ (lent-w (δ j) lent)))) []
spare (r-cata {i = j} late rm stopped) pre lent =
  ++⁺ (++⁺ (spare-+ (δ j) (spare-map rm (pre-reuse pre) (lent-w (δ j) lent))) []) []
spare (r-cata-reuse {i = j} {v} {t₁ = t₁} rm (go-on {u = u} (fm-gives rg))) {h} {r} pre lent =
  let (okm , eqm) = exchange-map rm (pre-reuse pre) (lent-w (δ j) lent)
  in ++⁺ (spare-+ (δ j) (spare-map rm (pre-reuse pre) (lent-w (δ j) lent)))
         (spare-+ (δ j) (spare rg (post-gen {v = v} {w = u} {t = t₁} {r = λ i → δ j i + r i} (mono-map rm) (below-map rm) (pre-reuse pre) okm eqm) (lent-w (δ j) lent)))
spare (r-cata-reuse {i = j} {v} {t₁ = t₁} rm (go-on {u = u} (fm-stop rg))) {h} {r} pre lent =
  let (okm , eqm) = exchange-map rm (pre-reuse pre) (lent-w (δ j) lent)
  in ++⁺ (spare-+ (δ j) (spare-map rm (pre-reuse pre) (lent-w (δ j) lent)))
         (spare-+ (δ j) (spare rg (post-gen {v = v} {w = u} {t = t₁} {r = λ i → δ j i + r i} (mono-map rm) (below-map rm) (pre-reuse pre) okm eqm) (lent-w (δ j) lent)))
spare (r-cata-reuse {i = j} rm stopped) pre lent = ++⁺ (spare-+ (δ j) (spare-map rm (pre-reuse pre) (lent-w (δ j) lent))) []
spare (r-lend {e = e} {x} {a} (fm-gives r)) {h} {rf} pre lent =
  spare-+ (cnt x) (spare r {h} {λ i → cnt x i + rf i}
    record { le1 = Pre.le1 pre ; above = Pre.above pre ; sub = λ i → subst (_≤ h i) (sw (cnt x i) (cnt a i) (rf i)) (Pre.sub pre i) }
    (lent-pair e x lent))
  where sw : ∀ X A R → (X + A) + R ≡ A + (X + R)
        sw X A R = trans (+-assoc X A R) (trans (sym (+-assoc X A R)) (trans (cong (_+ R) (+-comm X A)) (+-assoc A X R)))
spare (r-lend {e = e} {x} {a} (fm-stop r)) {h} {rf} pre lent =
  spare-+ (cnt x) (spare r {h} {λ i → cnt x i + rf i}
    record { le1 = Pre.le1 pre ; above = Pre.above pre ; sub = λ i → subst (_≤ h i) (sw (cnt x i) (cnt a i) (rf i)) (Pre.sub pre i) }
    (lent-pair e x lent))
  where sw : ∀ X A R → (X + A) + R ≡ A + (X + R)
        sw X A R = trans (+-assoc X A R) (trans (sym (+-assoc X A R)) (trans (cong (_+ R) (+-comm X A)) (+-assoc A X R)))
spare (r-op p) pre lent = op-spare p
spare (r-opend p) pre lent = op-spare p
spare (r-iter r (go-on done)) pre lent = ++⁺ (spare r pre lent) []
spare (r-iter {a = a} {t₁ = t₁} r (go-on (again {a = a′} rn))) pre lent =
  let (ok₁ , eq₁) = exchange r pre lent
  in ++⁺ (spare r pre lent) (spare rn (post-gen {v = a} {w = a′} {t = t₁} (mono r) (below r) pre ok₁ eq₁) lent)
spare (r-iter r stopped) pre lent = ++⁺ (spare r pre lent) []
spare r-exh pre lent = []
spare (r-cut r q) pre lent = spare-≼ q (spare r pre lent)
spare (r-tmp r w p) pre lent = spare-weave w (spare r pre lent)

spare-map (m-id r) pre lent = spare r record { le1 = Pre.le1 pre ; above = Pre.above pre ; sub = Pre.sub pre } lent
spare-map m-one pre lent = []
spare-map m-b pre lent = []
spare-map m-μ pre lent = []
spare-map (m-inl (fm-gives r)) pre lent = spare-map r record { le1 = Pre.le1 pre ; above = Pre.above pre ; sub = Pre.sub pre } lent
spare-map (m-inl (fm-stop r)) pre lent = spare-map r record { le1 = Pre.le1 pre ; above = Pre.above pre ; sub = Pre.sub pre } lent
spare-map (m-inr (fm-gives r)) pre lent = spare-map r record { le1 = Pre.le1 pre ; above = Pre.above pre ; sub = Pre.sub pre } lent
spare-map (m-inr (fm-stop r)) pre lent = spare-map r record { le1 = Pre.le1 pre ; above = Pre.above pre ; sub = Pre.sub pre } lent
spare-map (m-pair {x = x} {x′} {t₁ = t₁} r (go-on {u = y} (fm-gives r′))) {h} {rf} pre lent =
  let (ok₁ , eq₁) = exchange-map r (pre-l pre) (lent-w (cnt x′) lent)
  in ++⁺ (spare-+ (cnt x′) (spare-map r (pre-l pre) (lent-w (cnt x′) lent)))
         (spare-+ (cnt y) (spare-map r′ (pre-r {a′ = y} {x′} {rf} (post-gen {v = x} {w = y} {t = t₁} {r = λ i → cnt x′ i + rf i} (mono-map r) (below-map r) (pre-l pre) ok₁ eq₁))
                                         (lent-w (cnt y) lent)))
spare-map (m-pair {x = x} {x′} {t₁ = t₁} r (go-on {u = y} (fm-stop r′))) {h} {rf} pre lent =
  let (ok₁ , eq₁) = exchange-map r (pre-l pre) (lent-w (cnt x′) lent)
  in ++⁺ (spare-+ (cnt x′) (spare-map r (pre-l pre) (lent-w (cnt x′) lent)))
         (spare-+ (cnt y) (spare-map r′ (pre-r {a′ = y} {x′} {rf} (post-gen {v = x} {w = y} {t = t₁} {r = λ i → cnt x′ i + rf i} (mono-map r) (below-map r) (pre-l pre) ok₁ eq₁))
                                         (lent-w (cnt y) lent)))
spare-map (m-pair {x′ = x′} r stopped) pre lent = ++⁺ (spare-+ (cnt x′) (spare-map r (pre-l pre) (lent-w (cnt x′) lent))) []
