-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VPRun — plan 0.159 R2b (D732): ★ A PRIM'S RUN, VIEWED. A
-- run that gives a value is a move, a leaf, one of those with the
-- lowering's temporaries woven in, or a run of a composite term (`Rest`).
-- `prun` views any run so, once, over a variable term; a prim's landing
-- then inverts the small view (a split of `Run` itself at a fixed prim
-- unifies against all its constructors: ~5–9 s per landing, D732's probe).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc)
open import Data.List using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product using (Σ; _×_; _,_)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Flat using (Base; Lit)

module Once.LinCore.VPRun
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core fmt using (Cx; Defs; Tm; One; _⊕t_; _⊗t_; Bt; μt; LF∙; _∘l_; _⊗l_; lcata; lend; lop; liter; linl; linr; lconst; lIn; lOutμ; lit)
open import Once.LinCore.Values fmt bw using (MV; mone; minl; minr; mbase; mmu; Id; Trace; tmp; alloc; szμ)
open import Once.LinCore.Events fmt ans bw
  using (Run; gives; Move; Leaf; View; Call;
         r-move; r-∘; r-⊗; r-leaf; r-view; r-call; r-cata; r-cata-reuse; r-bcata; r-lend; r-op; r-iter; r-tmp;
         mv-inl; mv-inr; mv-const; lf-In; lf-Outμ; play; play-weave; ios; ios-weave)
open import Once.LinCore.VBaseR fmt ans bw using (Mute)
open import Once.LinCore.Free using (Weave)
open import Once.LinCore.VBaseP fmt ans bw using (weave-na)

-- a composite term's run (its parts' runs are not a prim's step)
data Rest {Γ} (ds : Defs Γ) : ∀ {E A B} → Tm Γ E A B → MV E → MV A → Set where
  c-∘    : ∀ {E A B C} {f : Tm Γ E B C} {g : Tm Γ E A B} {e v} → Rest ds (f ∘l g) e v
  c-⊗    : ∀ {E A B C D} {f : Tm Γ E A B} {g : Tm Γ E C D} {e v} → Rest ds (f ⊗l g) e v
  c-cata : ∀ {F E E′ I A} {w} {alg} {e v} → Rest ds (lcata F {A} {E} {E′} {I} w alg) e v
  c-lend : ∀ {E X A B} {b : Tm Γ (E ⊗t X) A B} {e v} → Rest ds (lend b) e v
  c-op   : ∀ {E} {s} {e : MV E} {v} → Rest ds (lop s) e v
  c-iter : ∀ {E A B} {f : Tm Γ E A (B ⊕t A)} {φ} {e v} → Rest ds (liter f φ) e v
  c-view : ∀ {E A B E′ A′} {f : Tm Γ E A B} {g : Tm Γ E′ A′ B} {e v e′ v′ t₀} → View f e v g e′ v′ t₀ → Rest ds f e v
  c-call : ∀ {E A B Δ E′ A′} {f : Tm Γ E A B} {ds′ : Defs Δ} {g : Tm Δ E′ A′ B} {e v e′ v′ t₀}
         → Call ds f e v ds′ g e′ v′ t₀ → Rest ds f e v

-- ★ a run that gives a value, viewed
data PRun {Γ} (ds : Defs Γ) {E A B} (f : Tm Γ E A B) (e : MV E) (v : MV A) (n : ℕ) : MV B → ℕ → Trace → Set where
  p-move : ∀ {w} → Move f v w → PRun ds f e v n w n []
  p-leaf : ∀ {w n′ t} → Leaf ds f e v n w n′ t → PRun ds f e v n w n′ t
  p-tmp  : ∀ {w n′ t ts t′} → PRun ds f e v n w n′ t → Weave tmp t ts t′ → PRun ds f e v n w n′ t′
  p-rest : ∀ {w n′ t} → Rest ds f e v → PRun ds f e v n w n′ t

prun : ∀ {Γ} {ds : Defs Γ} {E A B} {f : Tm Γ E A B} {e v n w n′ t} → Run ds f e v n (gives w n′) t → PRun ds f e v n w n′ t
prun (r-move m)          = p-move m
prun (r-leaf l)          = p-leaf l
prun (r-tmp R wv _)      = p-tmp (prun R) wv
prun (r-∘ _ _)           = p-rest c-∘
prun (r-⊗ _ _)           = p-rest c-⊗
prun (r-view V _)        = p-rest (c-view V)
prun (r-call C _)        = p-rest (c-call C)
prun (r-cata _ _ _)      = p-rest c-cata
prun (r-cata-reuse _ _)  = p-rest c-cata
prun (r-bcata _ _)       = p-rest c-cata
prun (r-lend _)          = p-rest c-lend
prun (r-op _)            = p-rest c-op
prun (r-iter _ _)        = p-rest c-iter

------------------------------------------------------------------------
-- the prims' inversions: the value, the counter, the trace's events
------------------------------------------------------------------------

inl-inv : ∀ {Γ} {ds : Defs Γ} {A B} {a : MV A} {w : MV (A ⊕t B)} {n n′ t}
        → PRun ds (linl {A = A} {B = B} {E = One}) mone a n w n′ t → (w ≡ minl a) × (n′ ≡ n) × All Mute t
inl-inv (p-move mv-inl)       = refl , refl , []
inl-inv (p-tmp P wv)          = let (e₁ , e₂ , m) = inl-inv P in e₁ , e₂ , weave-na wv m
inl-inv (p-leaf ())
inl-inv (p-rest (c-view ()))
inl-inv (p-rest (c-call ()))

inr-inv : ∀ {Γ} {ds : Defs Γ} {A B} {b : MV B} {w : MV (A ⊕t B)} {n n′ t}
        → PRun ds (linr {A = A} {B = B} {E = One}) mone b n w n′ t → (w ≡ minr b) × (n′ ≡ n) × All Mute t
inr-inv (p-move mv-inr)       = refl , refl , []
inr-inv (p-tmp P wv)          = let (e₁ , e₂ , m) = inr-inv P in e₁ , e₂ , weave-na wv m
inr-inv (p-leaf ())
inr-inv (p-rest (c-view ()))
inr-inv (p-rest (c-call ()))

const-inv : ∀ {Γ} {ds : Defs Γ} {b} {lv : Lit b} {v : MV One} {w : MV (Bt b)} {n n′ t}
          → PRun ds (lconst {E = One} lv) mone v n w n′ t → (w ≡ mbase (lit lv)) × (n′ ≡ n) × All Mute t
const-inv (p-move mv-const)    = refl , refl , []
const-inv (p-tmp P wv)         = let (e₁ , e₂ , m) = const-inv P in e₁ , e₂ , weave-na wv m
const-inv (p-leaf ())
const-inv (p-rest (c-view ()))
const-inv (p-rest (c-call ()))

in-inv : ∀ {Γ} {ds : Defs Γ} {F} {v : MV (LF∙ F (μt F))} {w : MV (μt F)} {n n′ t}
       → PRun ds (lIn {F = F} {E = One}) mone v n w n′ t
       → (w ≡ mmu (szμ F , n) v) × (n′ ≡ suc n)
         × (∀ h → play t h ≡ play (alloc (szμ F , n) ∷ []) h) × (ios t ≡ ios (alloc (szμ F , n) ∷ []))
in-inv (p-leaf lf-In)         = refl , refl , (λ h → refl) , refl
in-inv (p-tmp P wv)           =
  let (e₁ , e₂ , pl , io) = in-inv P in e₁ , e₂ , (λ h → trans (play-weave wv h) (pl h)) , trans (ios-weave wv) io
in-inv (p-move ())
in-inv (p-rest (c-view ()))
in-inv (p-rest (c-call ()))

out-inv : ∀ {Γ} {ds : Defs Γ} {F} {x : MV (μt F)} {w : MV (LF∙ F (μt F))} {n n′ t}
        → PRun ds (lOutμ {F = F} {E = One}) mone x n w n′ t
        → Σ Id λ i → (x ≡ mmu i w) × (n′ ≡ n) × All Mute t
out-inv (p-leaf lf-Outμ)      = _ , refl , refl , tt ∷ []
out-inv (p-tmp P wv)          = let (i , e₁ , e₂ , m) = out-inv P in i , e₁ , e₂ , weave-na wv m
out-inv (p-move ())
out-inv (p-rest (c-view ()))
out-inv (p-rest (c-call ()))
