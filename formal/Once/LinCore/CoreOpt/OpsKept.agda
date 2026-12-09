-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.CoreOpt.OpsKept (was `CoreOptOps`, T4b) — plan 0.159, D745 item 1: THE OPTIMISED PROGRAM
-- CALLS NO OP THE ORIGINAL DOES NOT. Its universe's ops (`Image.Universe.ps` of its
-- collection) are among the original's, so every fact about the original's
-- ops (`FlatTop.ExprApexL.decl`: each declared) holds of the optimised one.
--
-- Why: the pass only moves terms. A known closure's body substituted for a
-- lent call (`sub`) came from the producer (`known?`), whose ops the original
-- composite already counts; the producer's residue (`p`) is part of it too.
--
-- Stated in the "⊆ Z" form (monotone, no list algebra): each lemma takes the
-- original's ops inside some `Z` to the optimised one's inside `Z`.
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)
open import Once.LinCore.Core.FlatTypes using (Base)
open import Data.Nat.Base using (ℕ)

module Once.LinCore.CoreOpt.OpsKept (fmt : TargetNum) (bw : Base → ℕ) where

open import Data.List.Base using (List; []; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻)
open import Data.List.Relation.Binary.Subset.Propositional using (_⊆_)
open import Data.Maybe.Base using (Maybe; just; nothing)
import Data.Bool
open import Data.Product.Base using (_×_; _,_)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.CoreOpt.Rewrite fmt using (m1; blk?; gd?; wordsOnly; KEnv; kid; kω; kωᶜ; k⊗; sub; go; subBev; subFst; subSnd; onlyId)
open import Once.LinCore.CoreOpt.Lifted fmt
open import Once.LinCore.CoreOpt.MaybeLaws fmt using (OkM; okTriv; m1-ok; m2-ok; bind-ok)
open import Once.LinCore.Image.Universe fmt bw using (ps; tmGot; defsGot; module Program; module Univ)

------------------------------------------------------------------------
-- Lists inside `Z`
------------------------------------------------------------------------

l⊆ : ∀ {xs ys Z : List Sig} → (xs ++ ys) ⊆ Z → xs ⊆ Z
l⊆ h m = h (∈-++⁺ˡ m)

r⊆ : ∀ {xs ys Z : List Sig} → (xs ++ ys) ⊆ Z → ys ⊆ Z
r⊆ {xs} h m = h (∈-++⁺ʳ xs m)

private
  ⊆-cases : ∀ {xs ys Z : List Sig} {s} → xs ⊆ Z → ys ⊆ Z → (s ∈ xs Data.Sum.⊎ s ∈ ys) → s ∈ Z
  ⊆-cases a b (inj₁ m) = a m
  ⊆-cases a b (inj₂ m) = b m

⊆++ : ∀ {xs ys Z : List Sig} → xs ⊆ Z → ys ⊆ Z → (xs ++ ys) ⊆ Z
⊆++ {xs} a b m = ⊆-cases a b (∈-++⁻ xs m)

⊆[] : ∀ {Z : List Sig} → [] ⊆ Z
⊆[] ()

------------------------------------------------------------------------
-- A term's ops; they do not depend on the table (only keys do)
------------------------------------------------------------------------

P : ∀ {Γ E A B} → Defs Γ → Tm Γ E A B → List Sig
P ds t = ps (tmGot ds t)

ps-ds : ∀ {Γ E A B} (ds ds′ : Defs Γ) (t : Tm Γ E A B) {Z} → P ds t ⊆ Z → P ds′ t ⊆ Z
ps-ds ds ds′ (f ∘l g) h     = ⊆++ (ps-ds ds ds′ f (l⊆ h)) (ps-ds ds ds′ g (r⊆ h))
ps-ds ds ds′ (f ⊗l g) h     = ⊆++ (ps-ds ds ds′ f (l⊆ h)) (ps-ds ds ds′ g (r⊆ h))
ps-ds ds ds′ (lcase f g) h  = ⊆++ (ps-ds ds ds′ f (l⊆ h)) (ps-ds ds ds′ g (r⊆ h))
ps-ds ds ds′ (bcaseE f g) h = ⊆++ (ps-ds ds ds′ f (l⊆ h)) (ps-ds ds ds′ g (r⊆ h))
ps-ds ds ds′ (lcata F owns alg) h        = ps-ds ds ds′ alg h
ps-ds ds ds′ (lcata F (borrows p) alg) h = ps-ds ds ds′ alg h
ps-ds ds ds′ (liter f φ) h  = ps-ds ds ds′ f h
ps-ds ds ds′ (lend b) h     = ps-ds ds ds′ b h
ps-ds ds ds′ (blift f) h    = ps-ds ds ds′ f h
ps-ds ds ds′ (bfst f) h     = ps-ds ds ds′ f h
ps-ds ds ds′ (bsnd f) h     = ps-ds ds ds′ f h
ps-ds ds ds′ (bout f) h     = ps-ds ds ds′ f h
ps-ds ds ds′ (llam b γ) h   = ps-ds ds ds′ b h
ps-ds ds ds′ (llamω b γ) h  = ⊆++ (ps-ds ds ds′ b (l⊆ h)) ⊆[]
ps-ds ds ds′ (llamωᶜ b γ) h = ⊆++ (ps-ds ds ds′ b (l⊆ h)) ⊆[]
ps-ds ds ds′ lid h          = h
ps-ds ds ds′ ρl h           = h
ps-ds ds ds′ ρl⁻ h          = h
ps-ds ds ds′ lul h          = h
ps-ds ds ds′ lul⁻ h         = h
ps-ds ds ds′ lassoc h       = h
ps-ds ds ds′ lassoc⁻ h      = h
ps-ds ds ds′ lswap h        = h
ps-ds ds ds′ dup h          = h
ps-ds ds ds′ drop h         = h
ps-ds ds ds′ linl h         = h
ps-ds ds ds′ linr h         = h
ps-ds ds ds′ lzero h        = h
ps-ds ds ds′ ldist h        = h
ps-ds ds ds′ lIn h          = h
ps-ds ds ds′ lOutμ h        = h
ps-ds ds ds′ (lclo F p) h   = h
ps-ds ds ds′ (lapp p) h     = h
ps-ds ds ds′ bcopy h        = h
ps-ds ds ds′ (bapp p) h     = h
ps-ds ds ds′ lev h          = h
ps-ds ds ds′ bev h          = h
ps-ds ds ds′ levω h         = h
ps-ds ds ds′ lunf h         = h
ps-ds ds ds′ lout h         = h
ps-ds ds ds′ (lconst v) h   = h
ps-ds ds ds′ (lop s) h      = h

------------------------------------------------------------------------
-- The substitution: the result's ops among the term's and the known bodies'
------------------------------------------------------------------------

-- the known bodies' ops
KP : ∀ {Γ Y X} → Defs Γ → KEnv {Γ} Y X → List Sig
KP ds kid         = []
KP ds (kω b)      = P ds b
KP ds (kωᶜ b₀)    = P ds b₀
KP ds (k⊗ k₁ k₂)  = KP ds k₁ ++ KP ds k₂

module _ {Γ} (ds : Defs Γ) {Z : List Sig} where
  onlyId-ok : ∀ {Y X A B} (k : KEnv {Γ} Y X) (t : Tm Γ Y A B) → P ds t ⊆ Z → OkM (λ t′ → P ds t′ ⊆ Z) (onlyId k t)
  onlyId-ok kid        t h = h
  onlyId-ok (kω b)     t h = tt
  onlyId-ok (kωᶜ b₀)   t h = tt
  onlyId-ok (k⊗ k₁ k₂) t h = tt

  subBev-ok : ∀ {g A B X} (k : KEnv {Γ} (Fn many g A B) X) → KP ds k ⊆ Z → OkM (λ t′ → P ds t′ ⊆ Z) (subBev k)
  subBev-ok kid      hk = ⊆[]
  subBev-ok (kω b)   hk = hk
  subBev-ok (kωᶜ b₀) hk = ⊆++ hk ⊆[]

  mutual
    go-ok : ∀ {Y X A B} (t : Tm Γ Y A B) (k : KEnv {Γ} Y X) → P ds t ⊆ Z → KP ds k ⊆ Z
          → OkM (λ t′ → P ds t′ ⊆ Z) (go t k)
    go-ok bev k h hk          = subBev-ok k hk
    go-ok (bfst f) k h hk     = subFst-ok k f h hk
    go-ok (bsnd f) k h hk     = subSnd-ok k f h hk
    go-ok lid k h hk          = h
    go-ok (f ∘l g) k h hk     = m2-ok {Q = λ t′ → P ds t′ ⊆ Z} (go f k) (go g k) (go-ok f k (l⊆ h) hk) (go-ok g k (r⊆ h) hk) (λ a b qa qb → ⊆++ qa qb)
    go-ok (f ⊗l g) k h hk     = m2-ok {Q = λ t′ → P ds t′ ⊆ Z} (go f k) (go g k) (go-ok f k (l⊆ h) hk) (go-ok g k (r⊆ h) hk) (λ a b qa qb → ⊆++ qa qb)
    go-ok ρl k h hk           = h
    go-ok ρl⁻ k h hk          = h
    go-ok lul k h hk          = h
    go-ok lul⁻ k h hk         = h
    go-ok lassoc k h hk       = h
    go-ok lassoc⁻ k h hk      = h
    go-ok lswap k h hk        = h
    go-ok dup k h hk          = h
    go-ok drop k h hk         = h
    go-ok linl k h hk         = h
    go-ok linr k h hk         = h
    go-ok (lcase f g) k h hk  = m2-ok {Q = λ t′ → P ds t′ ⊆ Z} (go f k) (go g k) (go-ok f k (l⊆ h) hk) (go-ok g k (r⊆ h) hk) (λ a b qa qb → ⊆++ qa qb)
    go-ok lzero k h hk        = h
    go-ok ldist k h hk        = h
    go-ok lIn k h hk          = h
    go-ok lOutμ k h hk        = h
    go-ok (lcata F owns alg) k h hk        = m1-ok {Q = λ t′ → P ds t′ ⊆ Z} (go alg k) (go-ok alg k h hk) (λ a q → q)
    go-ok (lcata F (borrows p) alg) k h hk = onlyId-ok k (lcata F (borrows p) alg) h
    go-ok (lclo F p) k h hk   = h
    go-ok (lapp p) k h hk     = h
    go-ok (lend b) k h hk     = m1-ok {Q = λ t′ → P ds t′ ⊆ Z} (go b (k⊗ k kid)) (go-ok b (k⊗ k kid) h (⊆++ hk ⊆[])) (λ a q → q)
    go-ok (blift f) k h hk    = h
    go-ok (bcaseE f g) k h hk = onlyId-ok k (bcaseE f g) h
    go-ok (bout f) k h hk     = onlyId-ok k (bout f) h
    go-ok bcopy k h hk        = onlyId-ok k bcopy h
    go-ok (bapp p) k h hk     = onlyId-ok k (bapp p) h
    go-ok (llam b γ) k h hk   = h
    go-ok (llamω b γ) k h hk  = h
    go-ok lev k h hk          = h
    go-ok (llamωᶜ b₀ γ) k h hk = h
    go-ok levω k h hk         = h
    go-ok lunf k h hk         = h
    go-ok lout k h hk         = h
    go-ok (lconst v) k h hk   = h
    go-ok (lop s) k h hk      = h
    go-ok (liter f β) k h hk  =
      bind-ok {Q₁ = λ t′ → P ds t′ ⊆ Z} {Q = λ t′ → P ds t′ ⊆ Z} (go f k) (λ f′ → m1 (liter f′) (blk? f′)) (go-ok f k h hk) (λ f′ q → m1-ok {Q = λ t′ → P ds t′ ⊆ Z} (blk? f′) (okTriv (blk? f′)) (λ β′ _ → q))

    subFst-ok : ∀ {E₁ E₂ A B X} (k : KEnv {Γ} (E₁ ⊗t E₂) X) (f : Tm Γ E₁ A B) → P ds f ⊆ Z → KP ds k ⊆ Z
              → OkM (λ t′ → P ds t′ ⊆ Z) (subFst k f)
    subFst-ok kid f h hk        = h
    subFst-ok (k⊗ k₁ k₂) f h hk = m1-ok {Q = λ t′ → P ds t′ ⊆ Z} (go f k₁) (go-ok f k₁ h (l⊆ hk)) (λ a q → q)

    subSnd-ok : ∀ {E₁ E₂ A B X} (k : KEnv {Γ} (E₁ ⊗t E₂) X) (f : Tm Γ E₂ A B) → P ds f ⊆ Z → KP ds k ⊆ Z
              → OkM (λ t′ → P ds t′ ⊆ Z) (subSnd k f)
    subSnd-ok kid f h hk        = h
    subSnd-ok (k⊗ k₁ k₂) f h hk = m1-ok {Q = λ t′ → P ds t′ ⊆ Z} (go f k₂) (go-ok f k₂ h (r⊆ {xs = KP ds k₁} hk)) (λ a q → q)

------------------------------------------------------------------------
-- A known producer: its bodies' and its residue's ops are its own
------------------------------------------------------------------------

KnownOps : ∀ {Γ E S Y} → Defs Γ → Tm Γ E S Y → Maybe (Known Γ E S Y) → Set
KnownOps ds q (just (X , k , p)) = (KP ds k ⊆ P ds q) × (P ds p ⊆ P ds q)
KnownOps ds q nothing            = ⊤

module _ {Γ} (ds : Defs Γ) where
  private
    wordsKnown-ok : ∀ {E g X A B} (b₀ : LTm Γ (X ⊗t A) B) (γ : Gd g b₀) (w : Data.Bool.Bool)
                  → KnownOps ds (llamωᶜ {E = E} b₀ γ) (wordsKnown b₀ w)
    wordsKnown-ok b₀ γ Data.Bool.true  = (λ m → ∈-++⁺ˡ m) , ⊆[]
    wordsKnown-ok b₀ γ Data.Bool.false = tt

    known⊗-ok : ∀ {E S₁ S₂ Y₁ Y₂} (f : Tm Γ E S₁ Y₁) (g : Tm Γ E S₂ Y₂) m n
              → KnownOps ds f m → KnownOps ds g n → KnownOps ds (f ⊗l g) (known⊗ m n)
    known⊗-ok f g (just (_ , k₁ , p₁)) (just (_ , k₂ , p₂)) (a₁ , b₁) (a₂ , b₂) =
      ⊆++ (λ m → ∈-++⁺ˡ (a₁ m)) (λ m → ∈-++⁺ʳ (P ds f) (a₂ m)) , ⊆++ (λ m → ∈-++⁺ˡ (b₁ m)) (λ m → ∈-++⁺ʳ (P ds f) (b₂ m))
    known⊗-ok f g (just _) nothing _ _ = tt
    known⊗-ok f g nothing  n       _ _ = tt

    knownAfter-ok : ∀ {E S T Y} (f : Tm Γ E T Y) (g : Tm Γ E S T) m → KnownOps ds f m → KnownOps ds (f ∘l g) (knownAfter m g)
    knownAfter-ok f g (just (_ , k , p)) (a , b) = (λ m → ∈-++⁺ˡ (a m)) , ⊆++ (λ m → ∈-++⁺ˡ (b m)) (λ m → ∈-++⁺ʳ (P ds f) m)
    knownAfter-ok f g nothing            _       = tt

  known-ok : ∀ {E S Y} (q : Tm Γ E S Y) → KnownOps ds q (known? q)
  known-ok (llamω b γ)    = (λ m → ∈-++⁺ˡ m) , ⊆[]
  known-ok (llamωᶜ {X = X} b₀ γ) = wordsKnown-ok b₀ γ (wordsOnly X)
  known-ok (f ⊗l g)       = known⊗-ok f g (known? f) (known? g) (known-ok f) (known-ok g)
  known-ok (f ∘l g)       = knownAfter-ok f g (known? f) (known-ok f)
  known-ok lid            = tt
  known-ok ρl             = tt
  known-ok ρl⁻            = tt
  known-ok lul            = tt
  known-ok lul⁻           = tt
  known-ok lassoc         = tt
  known-ok lassoc⁻        = tt
  known-ok lswap          = tt
  known-ok dup            = tt
  known-ok drop           = tt
  known-ok linl           = tt
  known-ok linr           = tt
  known-ok (lcase f g)    = tt
  known-ok lzero          = tt
  known-ok ldist          = tt
  known-ok lIn            = tt
  known-ok lOutμ          = tt
  known-ok (lcata F w alg) = tt
  known-ok (lclo F p)     = tt
  known-ok (lapp p)       = tt
  known-ok (lend b)       = tt
  known-ok (blift f)      = tt
  known-ok (bfst f)       = tt
  known-ok (bsnd f)       = tt
  known-ok (bcaseE f g)   = tt
  known-ok (bout f)       = tt
  known-ok bcopy          = tt
  known-ok (bapp p)       = tt
  known-ok (llam b γ)     = tt
  known-ok lev            = tt
  known-ok bev            = tt
  known-ok levω           = tt
  known-ok lunf           = tt
  known-ok lout           = tt
  known-ok (lconst v)     = tt
  known-ok (lop s)        = tt
  known-ok (liter f β)    = tt

------------------------------------------------------------------------
-- The pass: the optimised term's ops among the original's
------------------------------------------------------------------------

module _ {Γ} (ds : Defs Γ) {Z : List Sig} where
  private
    relamG-ok : ∀ {E S g X Y A B} (t : Tm Γ Y A B) (γ : Gd g t) (q : Tm Γ E S Y) (p : Tm Γ E S X) (t′ : Tm Γ X A B) m
              → P ds (llamω {E = E} t γ) ⊆ Z → P ds q ⊆ Z → P ds p ⊆ Z → P ds t′ ⊆ Z → P ds (relamG t γ q p t′ m) ⊆ Z
    relamG-ok t γ q p t′ (just γ′) hf hq hp ht = ⊆++ (⊆++ ht ⊆[]) hp
    relamG-ok t γ q p t′ nothing   hf hq hp ht = ⊆++ hf hq

    relamS-ok : ∀ {E S g X Y A B} (t : Tm Γ Y A B) (γ : Gd g t) (q : Tm Γ E S Y) (p : Tm Γ E S X) m
              → P ds (llamω {E = E} t γ) ⊆ Z → P ds q ⊆ Z → P ds p ⊆ Z → OkM (λ t′ → P ds t′ ⊆ Z) m
              → P ds (relamS t γ q p m) ⊆ Z
    relamS-ok {g = g} t γ q p (just t′) hf hq hp ht = relamG-ok t γ q p t′ (gd? g t′) hf hq hp ht
    relamS-ok t γ q p nothing hf hq hp ht = ⊆++ hf hq

    relamω-ok : ∀ {E S g Y A B} (t : Tm Γ Y A B) (γ : Gd g t) (q : Tm Γ E S Y) m → KnownOps ds q m
              → P ds (llamω {E = E} t γ) ⊆ Z → P ds q ⊆ Z → P ds (relamω t γ q m) ⊆ Z
    relamω-ok t γ q (just (X , k , p)) (kq , pq) hf hq =
      relamS-ok t γ q p (sub k t) hf hq (λ m → hq (pq m)) (go-ok ds t k (l⊆ hf) (λ m → hq (kq m)))
    relamω-ok t γ q nothing _ hf hq = ⊆++ hf hq

  -- a composite, at its optimised parts
  comp-ok : ∀ {E A B C} (f : Tm Γ E B C) (q : Tm Γ E A B) → P ds f ⊆ Z → P ds q ⊆ Z → P ds (optComp f q) ⊆ Z
  comp-ok (llamω t γ) q hf hq   = relamω-ok t γ q (known? q) (known-ok ds q) hf hq
  comp-ok lid q hf hq           = ⊆++ hf hq
  comp-ok (f ∘l g) q hf hq      = ⊆++ hf hq
  comp-ok (f ⊗l g) q hf hq      = ⊆++ hf hq
  comp-ok ρl q hf hq            = ⊆++ hf hq
  comp-ok ρl⁻ q hf hq           = ⊆++ hf hq
  comp-ok lul q hf hq           = ⊆++ hf hq
  comp-ok lul⁻ q hf hq          = ⊆++ hf hq
  comp-ok lassoc q hf hq        = ⊆++ hf hq
  comp-ok lassoc⁻ q hf hq       = ⊆++ hf hq
  comp-ok lswap q hf hq         = ⊆++ hf hq
  comp-ok dup q hf hq           = ⊆++ hf hq
  comp-ok drop q hf hq          = ⊆++ hf hq
  comp-ok linl q hf hq          = ⊆++ hf hq
  comp-ok linr q hf hq          = ⊆++ hf hq
  comp-ok (lcase f g) q hf hq   = ⊆++ hf hq
  comp-ok lzero q hf hq         = ⊆++ hf hq
  comp-ok ldist q hf hq         = ⊆++ hf hq
  comp-ok lIn q hf hq           = ⊆++ hf hq
  comp-ok lOutμ q hf hq         = ⊆++ hf hq
  comp-ok (lcata F w alg) q hf hq = ⊆++ hf hq
  comp-ok (lclo F p) q hf hq    = ⊆++ hf hq
  comp-ok (lapp p) q hf hq      = ⊆++ hf hq
  comp-ok (lend b) q hf hq      = ⊆++ hf hq
  comp-ok (blift f) q hf hq     = ⊆++ hf hq
  comp-ok (bfst f) q hf hq      = ⊆++ hf hq
  comp-ok (bsnd f) q hf hq      = ⊆++ hf hq
  comp-ok (bcaseE f g) q hf hq  = ⊆++ hf hq
  comp-ok (bout f) q hf hq      = ⊆++ hf hq
  comp-ok bcopy q hf hq         = ⊆++ hf hq
  comp-ok (bapp p) q hf hq      = ⊆++ hf hq
  comp-ok (llam b γ) q hf hq    = ⊆++ hf hq
  comp-ok lev q hf hq           = ⊆++ hf hq
  comp-ok bev q hf hq           = ⊆++ hf hq
  comp-ok (llamωᶜ b γ) q hf hq  = ⊆++ hf hq
  comp-ok levω q hf hq          = ⊆++ hf hq
  comp-ok lunf q hf hq          = ⊆++ hf hq
  comp-ok lout q hf hq          = ⊆++ hf hq
  comp-ok (lconst v) q hf hq    = ⊆++ hf hq
  comp-ok (lop s) q hf hq       = ⊆++ hf hq
  comp-ok (liter f β) q hf hq   = ⊆++ hf hq

-- ★ the optimised term's ops (at any table) among the original's
module _ {Γ} (ds ds′ : Defs Γ) where
  private
    lamP-ok : ∀ {E g X A B} (b : LTm Γ (X ⊗t A) B) (γ : Gd g b) (n : LTm Γ (X ⊗t A) B) m {Z}
            → P ds′ b ⊆ Z → P ds′ n ⊆ Z → P ds′ (lamP {E = E} b γ n m) ⊆ Z
    lamP-ok b γ n (just γ′) hb hn = hn
    lamP-ok b γ n nothing   hb hn = hb

    lamωP-ok : ∀ {E g X A B} (b : Tm Γ X A B) (γ : Gd g b) (n : Tm Γ X A B) m {Z}
             → P ds′ b ⊆ Z → P ds′ n ⊆ Z → P ds′ (lamωP {E = E} b γ n m) ⊆ Z
    lamωP-ok b γ n (just γ′) hb hn = ⊆++ hn ⊆[]
    lamωP-ok b γ n nothing   hb hn = ⊆++ hb ⊆[]

    lamωᶜP-ok : ∀ {E g X A B} (b : LTm Γ (X ⊗t A) B) (γ : Gd g b) (n : LTm Γ (X ⊗t A) B) m {Z}
              → P ds′ b ⊆ Z → P ds′ n ⊆ Z → P ds′ (lamωᶜP {E = E} b γ n m) ⊆ Z
    lamωᶜP-ok b γ n (just γ′) hb hn = ⊆++ hn ⊆[]
    lamωᶜP-ok b γ n nothing   hb hn = ⊆++ hb ⊆[]

    iterP-ok : ∀ {E A B} (f : Tm Γ E A (B ⊕t A)) (β : Blk f) (n : Tm Γ E A (B ⊕t A)) m {Z}
             → P ds′ f ⊆ Z → P ds′ n ⊆ Z → P ds′ (iterP f β n m) ⊆ Z
    iterP-ok f β n (just β′) hf hn = hn
    iterP-ok f β n nothing   hf hn = hf

  opt-ok : ∀ {E A B} (t : Tm Γ E A B) {Z} → P ds t ⊆ Z → P ds′ (opt t) ⊆ Z
  opt-ok (f ∘l g) h     = comp-ok ds′ (opt f) (opt g) (opt-ok f (l⊆ h)) (opt-ok g (r⊆ h))
  opt-ok (f ⊗l g) h     = ⊆++ (opt-ok f (l⊆ h)) (opt-ok g (r⊆ h))
  opt-ok (lcase f g) h  = ⊆++ (opt-ok f (l⊆ h)) (opt-ok g (r⊆ h))
  opt-ok (bcaseE f g) h = ⊆++ (opt-ok f (l⊆ h)) (opt-ok g (r⊆ h))
  opt-ok (lcata F owns alg) h        = opt-ok alg h
  opt-ok (lcata F (borrows p) alg) h = opt-ok alg h
  opt-ok (lend b) h     = opt-ok b h
  opt-ok (blift f) h    = opt-ok f h
  opt-ok (bfst f) h     = opt-ok f h
  opt-ok (bsnd f) h     = opt-ok f h
  opt-ok (bout f) h     = opt-ok f h
  opt-ok {E = E} (llam {g = g} b γ) h = lamP-ok {E = E} b γ (opt b) (gd? g (opt b)) (ps-ds ds ds′ b h) (opt-ok b h)
  opt-ok {E = E} (llamω {g = g} b γ) h = lamωP-ok {E = E} b γ (opt b) (gd? g (opt b)) (ps-ds ds ds′ b (l⊆ h)) (opt-ok b (l⊆ h))
  opt-ok {E = E} (llamωᶜ {g = g} b γ) h = lamωᶜP-ok {E = E} b γ (opt b) (gd? g (opt b)) (ps-ds ds ds′ b (l⊆ h)) (opt-ok b (l⊆ h))
  opt-ok (liter f β) h  = iterP-ok f β (opt f) (blk? (opt f)) (ps-ds ds ds′ f h) (opt-ok f h)
  opt-ok lid h          = h
  opt-ok ρl h           = h
  opt-ok ρl⁻ h          = h
  opt-ok lul h          = h
  opt-ok lul⁻ h         = h
  opt-ok lassoc h       = h
  opt-ok lassoc⁻ h      = h
  opt-ok lswap h        = h
  opt-ok dup h          = h
  opt-ok drop h         = h
  opt-ok linl h         = h
  opt-ok linr h         = h
  opt-ok lzero h        = h
  opt-ok ldist h        = h
  opt-ok lIn h          = h
  opt-ok lOutμ h        = h
  opt-ok (lclo F p) h   = h
  opt-ok (lapp p) h     = h
  opt-ok bcopy h        = h
  opt-ok (bapp p) h     = h
  opt-ok lev h          = h
  opt-ok bev h          = h
  opt-ok levω h         = h
  opt-ok lunf h         = h
  opt-ok lout h         = h
  opt-ok (lconst v) h   = h
  opt-ok (lop s) h      = h

------------------------------------------------------------------------
-- The table and the program
------------------------------------------------------------------------

private
  body1P-ok : ∀ {Γ g X A B} (D : Defs Γ) (b : LTm Γ (X ⊗t A) B) (γ : Gd g b) (n : LTm Γ (X ⊗t A) B) m {Z}
            → ps (defsGot D) ⊆ Z → P D b ⊆ Z → P D n ⊆ Z → ps (defsGot (D ▸ body1P b γ n m)) ⊆ Z
  body1P-ok D b γ n (just γ′) hD hb hn = ⊆++ hD hn
  body1P-ok D b γ n nothing   hD hb hn = ⊆++ hD hb

  bodyωP-ok : ∀ {Γ g X A B} (D : Defs Γ) (b : Tm Γ X A B) (γ : Gd g b) (n : Tm Γ X A B) m {Z}
            → ps (defsGot D) ⊆ Z → P D b ⊆ Z → P D n ⊆ Z → ps (defsGot (D ▸ bodyωP b γ n m)) ⊆ Z
  bodyωP-ok D b γ n (just γ′) hD hb hn = ⊆++ hD hn
  bodyωP-ok D b γ n nothing   hD hb hn = ⊆++ hD hb

defs-ok : ∀ {Γ} (ds : Defs Γ) {Z} → ps (defsGot ds) ⊆ Z → ps (defsGot (optDefs ds)) ⊆ Z
defs-ok ε h = h
defs-ok (ds ▸ b1 {g = g} b γ) h =
  body1P-ok (optDefs ds) b γ (opt b) (gd? g (opt b)) (defs-ok ds (l⊆ h)) (ps-ds ds (optDefs ds) b (r⊆ {xs = ps (defsGot ds)} h))
            (opt-ok ds (optDefs ds) b (r⊆ {xs = ps (defsGot ds)} h))
defs-ok (ds ▸ bω {g = g} b γ) h =
  bodyωP-ok (optDefs ds) b γ (opt b) (gd? g (opt b)) (defs-ok ds (l⊆ h)) (ps-ds ds (optDefs ds) b (r⊆ {xs = ps (defsGot ds)} h))
            (opt-ok ds (optDefs ds) b (r⊆ {xs = ps (defsGot ds)} h))

-- ★ D745 item 1: the optimised program's ops are among the original's
ops-opt : ∀ {Γ} (ds : Defs Γ) (f : LTm Γ One One)
        → Univ.ops (Program.U (optDefs ds) (opt f)) ⊆ Univ.ops (Program.U ds f)
ops-opt ds f = ⊆++ (defs-ok ds (l⊆ (λ m → m))) (opt-ok ds (optDefs ds) f (r⊆ {xs = ps (defsGot ds)} (λ m → m)))

-- ★ so whatever holds of every op of the original holds of every op of the optimised program
-- (`FlatTop.ExprApexL.decl`: each declared)
ops-transfer : ∀ {Γ} (ds : Defs Γ) (f : LTm Γ One One) {D : Sig → Set}
             → (∀ {s} → s ∈ Univ.ops (Program.U ds f) → D s)
             → ∀ {s} → s ∈ Univ.ops (Program.U (optDefs ds) (opt f)) → D s
ops-transfer ds f d m = d (ops-opt ds f m)
