-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Walk.CoreRun — plan 0.159 arm 3 (foldl) B: ★★ AN ACCUMULATOR WALK RUNS IN THE CORE, on any
-- list. `Arm.Monoid.ImageRun.foldRun`'s form, by structural induction on the list, where
-- `CoreOpt.Recognise.Accumulate.accum?` read the algebra (`WalkInv`: a list of words, the accumulator a word, nil's
-- closure the identity, a node's `\acc -> tail (between acc)`, `between` of the node's word and the accumulator). The
-- fold builds each layer's closure (`r-cata late`, the image's loop's schedule); the site calls the list's (owned). A
-- closure's two calls, owned (`levω`) and lent (`bev`), are `CoreOpt.NormaliseSound.normal-soundA` at its body, its
-- symbols standing for the node's word, the accumulator and — the tail's symbol — the TAIL'S CLOSURE up to its cells'
-- names (`σW`), whose calls the hypothesis gives (`appsW`). The value: the chain of accumulators (`WalkR`), each the
-- step's (`between`'s) on the one before, the last nil's — what the machine's loop computes.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Data.Bool.Base using (Bool; true; false; _∧_; not)
open import Data.Empty using (⊥)
open import Data.Unit.Base using (⊤; tt)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b)

module Once.LinCore.VCode.Arm.Walk.CoreRun
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; sv-unit; sv-pair; sv-inl; sv-inr; sv-var; sv-hidden; sv-lit; sv-op;
  sv-app; sv-lamω; sv-lamωᶜ; sv-cond; envOf; normal; pureSig)
open import Once.LinCore.CoreOpt.Recognise.MonoidInversion fmt using (LIST)
open import Once.LinCore.CoreOpt.Recognise.Accumulate fmt using (callSV; callL; wordy)
open import Once.LinCore.CoreOpt.NormaliseSound fmt ans bw using (Asg; asg; module Asg; erAsg; NoFn; RetN; Mt; m-unit; m-pair;
  m-inl; m-inr; m-var; m-hidden; m-lit; m-op; m-lam1; m-lamω; m-lamωᶜ; m-ct; m-in; m-condˡ; m-condʳ; m-app; er-~; Out; out;
  module Out; Apps; no-apps; normal-soundA; normal-sound; nio-++)
open import Once.LinCore.Core.Values fmt bw using (MV; mone; mpair; minl; minr; mbase; mmu; mfn; cω; cωᶜ; Trace)
open import Once.LinCore.Events.Semantics fmt ans bw using (Run; RB; b-ret; b-next; b-call; returns; gives; go-on; fm-gives;
  er; ios; ios-late; late; sound; r-cata; m-id; m-b; m-one; m-inl; m-inr; m-pair; r-bcata; b-id; b-b; b-one; b-inl; b-inr; b-pair; r-evω; r-evωᶜ; r-bev; r-bevᶜ; r-∘; r-⊗; r-id)
open import Once.LinCore.Events.Total fmt ans bw using (_~_; ~one; ~pair; ~inl; ~inr; ~base; ~mu; ~ct; ~fn; ~-refl; ~-trans)
open import Once.LinCore.Image.PlainRuns fmt ans bw using (Plain)
open import Once.LinCore.Events.Spends fmt ans bw using (rounds)
open import Once.LinCore.VCode.Arm.Monoid.ImageRun fmt ans bw using (elems; env-mt)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Syms; σS₀; σS; noS; atW)
open import Once.LinCore.VCode.Arm.Walk.Step fmt ans bw using (site; WalkOut; wout)

------------------------------------------------------------------------
-- 1. Symbols up to cells' names, and more symbols
------------------------------------------------------------------------

_⊆ₐ_ : Asg → Asg → Set
σ ⊆ₐ σ′ = ∀ {k A v} → Asg.at σ k A v → Asg.at σ′ k A v

-- ★ what a value stands for, a value the same up to its cells' names stands for
Mt-~ : ∀ {σ s A} {v v′ : MV A} → Mt σ s A v → v′ ~ v → Mt σ s A v′
Mt-~ m-unit ~one = m-unit
Mt-~ (m-pair a b) (~pair p q) = m-pair (Mt-~ a p) (Mt-~ b q)
Mt-~ (m-inl a) (~inl p) = m-inl (Mt-~ a p)
Mt-~ (m-inr b) (~inr p) = m-inr (Mt-~ b p)
Mt-~ {σ} (m-var q) p = m-var (Asg.cl σ p q)
Mt-~ m-hidden p = m-hidden
Mt-~ m-lit ~base = m-lit
Mt-~ (m-op eB mx ey q) p = m-op eB mx ey (trans (er-~ p) q)
Mt-~ (m-lam1 mx) (~fn p) = m-lam1 (Mt-~ mx p)
Mt-~ (m-lamω mx) (~fn p) = m-lamω (Mt-~ mx p)
Mt-~ (m-lamωᶜ mx) (~fn p) = m-lamωᶜ (Mt-~ mx p)
Mt-~ (m-ct mx) (~ct p) = m-ct (Mt-~ mx p)
Mt-~ (m-in mx) (~mu p) = m-in (Mt-~ mx p)
Mt-~ (m-condˡ mc ma) p = m-condˡ mc (Mt-~ ma p)
Mt-~ (m-condʳ mc mb) p = m-condʳ mc (Mt-~ mb p)
Mt-~ (m-app {g = g} {a = a} {fv = fv} f ma r) p = m-app f ma (subst (RetN g (er fv (er a))) (sym (er-~ p)) r)

-- ★ what a value stands for with some symbols, it stands for with more
Mt-mono : ∀ {σ σ′} → σ ⊆ₐ σ′ → ∀ {s A v} → Mt σ s A v → Mt σ′ s A v
Mt-mono i m-unit = m-unit
Mt-mono i (m-pair a b) = m-pair (Mt-mono i a) (Mt-mono i b)
Mt-mono i (m-inl a) = m-inl (Mt-mono i a)
Mt-mono i (m-inr b) = m-inr (Mt-mono i b)
Mt-mono i (m-var q) = m-var (i q)
Mt-mono i m-hidden = m-hidden
Mt-mono i m-lit = m-lit
Mt-mono i (m-op eB mx ey q) = m-op eB (Mt-mono i mx) ey q
Mt-mono i (m-lam1 mx) = m-lam1 (Mt-mono i mx)
Mt-mono i (m-lamω mx) = m-lamω (Mt-mono i mx)
Mt-mono i (m-lamωᶜ mx) = m-lamωᶜ (Mt-mono i mx)
Mt-mono i (m-ct mx) = m-ct (Mt-mono i mx)
Mt-mono i (m-in mx) = m-in (Mt-mono i mx)
Mt-mono i (m-condˡ mc ma) = m-condˡ (Mt-mono i mc) (Mt-mono i ma)
Mt-mono i (m-condʳ mc mb) = m-condʳ (Mt-mono i mc) (Mt-mono i mb)
Mt-mono i (m-app f ma r) = m-app (i f) (Mt-mono i ma) r

-- a computation returns one value
rb-det : ∀ {X : Set} {m} {p} {y y′ : X} → RB m p (returns y) → RB m p (returns y′) → y ≡ y′
rb-det b-ret b-ret = refl
rb-det (b-next r) (b-next r′) = rb-det r r′
rb-det (b-call r) (b-call r′) = rb-det r r′

------------------------------------------------------------------------
-- 2. The tail's symbol: its closure, up to its cells' names
------------------------------------------------------------------------

data Kid {T} (ft : MV T) : (A : LTy) → MV A → Set where
  kid : ∀ {v} → v ~ ft → Kid ft T v

-- the node's symbols: its words (`ss`), and `v 1` the tail's closure
σW : Syms → ∀ {T} → MV T → Asg
σW ss ft = asg (λ k A v → σS₀ ss k A (er v) ⊎ (k ≡ 1 × Kid ft A v)) cl
  where
    cl : ∀ {k A} {v v′ : MV A} → v′ ~ v → σS₀ ss k A (er v) ⊎ (k ≡ 1 × Kid ft A v) → σS₀ ss k A (er v′) ⊎ (k ≡ 1 × Kid ft A v′)
    cl {k} {A} p (inj₁ q) = inj₁ (subst (σS₀ ss k A) (sym (er-~ p)) q)
    cl p (inj₂ (e , kid q)) = inj₂ (e , kid (~-trans p q))

-- more words
σW-mono : ∀ {ss ss′ : Syms} → (∀ {x} → x ∈ ss → x ∈ ss′) → ∀ {T} (ft : MV T) → σW ss ft ⊆ₐ σW ss′ ft
σW-mono s ft (inj₁ (n , bh , m , a)) = inj₁ (n , bh , s m , a)
σW-mono s ft (inj₂ q) = inj₂ q

-- (no words: none)
σS-none : ∀ {σ′} → σS [] ⊆ₐ σ′
σS-none (_ , _ , () , _)

private
  ∧-l : ∀ a {b} → a ∧ b ≡ true → a ≡ true
  ∧-l true e = refl
  ∧-l false ()

  ∧-r : ∀ a {b} → a ∧ b ≡ true → b ≡ true
  ∧-r true e = e
  ∧-r false ()

-- ★ an expression of words alone stands, without the tail, for what it stood for
mt-wordy : ∀ {ss T} {ft : MV T} {e A v} → Mt (σW ss ft) e A v → wordy (1 ∷ []) e ≡ true → Mt (σS ss) e A v
mt-wordy (m-var (inj₁ q)) w = m-var q
mt-wordy (m-var (inj₂ (refl , _))) ()
mt-wordy m-lit w = m-lit
mt-wordy (m-op {s = s} eB mx ey q) w = m-op eB (mt-wordy mx (∧-r (pureSig s) w)) ey q
mt-wordy (m-pair {a = a} ma mb) w = m-pair (mt-wordy ma (∧-l (wordy (1 ∷ []) a) w)) (mt-wordy mb (∧-r (wordy (1 ∷ []) a) w))
mt-wordy m-unit ()
mt-wordy (m-inl _) ()
mt-wordy (m-inr _) ()
mt-wordy m-hidden ()
mt-wordy (m-lam1 _) ()
mt-wordy (m-lamω _) ()
mt-wordy (m-lamωᶜ _) ()
mt-wordy (m-ct _) ()
mt-wordy (m-in _) ()
mt-wordy (m-condˡ _ _) ()
mt-wordy (m-condʳ _ _) ()
mt-wordy (m-app _ _ _) ()

------------------------------------------------------------------------
-- 3. A closure's calls
------------------------------------------------------------------------

-- a call's run: nothing shown, plain, no round, its value as `Q` says
record COut {Γ} (ds : Defs Γ) {E A B} (f : Tm Γ E A B) (e : MV E) (v : MV A) (n : ℕ) (Q : MV B → Set) : Set where
  constructor cout
  field
    {w}  : MV B
    {n′} : ℕ
    {t}  : Trace
    run  : Run ds f e v n (gives w n′) t
    nio  : ios t ≡ []
    pl   : Plain run
    r0   : rounds run ≡ 0
    q    : Q w

-- what a call returns, its meaning's
ret-evω : ∀ {Γ} {ds : Defs Γ} {E g A B} {e : MV E} {fv : MV (Fn many g A B)} {a : MV A} {w n n′ t}
        → Run ds (levω {g = g}) e (mpair fv a) n (gives w n′) t → ios t ≡ [] → RetN g (er fv (er a)) (er w)
ret-evω r q = subst (λ p → RB _ p _) q (sound r)

ret-bev : ∀ {Γ} {ds : Defs Γ} {g A B} {fv : MV (Fn many g A B)} {a : MV A} {w n n′ t}
        → Run ds (bev {g = g}) fv a n (gives w n′) t → ios t ≡ [] → RetN g (er fv (er a)) (er w)
ret-bev r q = subst (λ p → RB _ p _) q (sound r)

-- ★ a closure a symbolic value stands for: its owned and its lent call, where the reader read them, are its body's
-- normal forms' (on any copy of it)
closureCalls : ∀ {σ σ′} → Apps σ′ → σ ⊆ₐ σ′ → ∀ {g A B} {fc} {w : MV (Fn many g A B)} → Mt σ fc (Fn many g A B) w
             → ∀ {fv} → fv ~ w → ∀ {sa} {a : MV A} → Mt σ′ sa A a
             → (∀ {c} → callSV fc sa ≡ just c → ∀ {Γ} {ds : Defs Γ} {E} (e : MV E) n → Out σ′ ds (levω {g = g}) e (mpair fv a) n c)
             × (∀ {c} → callL fc sa ≡ just c → ∀ {Γ} {ds : Defs Γ} n → Out σ′ ds (bev {g = g}) fv a n c)
closureCalls apps i (m-lamω {b = b} mx) (~fn p) ma =
  (λ q e n → let o = normal-soundA apps (ownω b) n q m-unit (m-pair (Mt-~ (Mt-mono i mx) p) ma)
             in out (r-evω (Out.run o)) (Out.mt o) (Out.nio o) (Out.pl o) (Out.r0 o))
  , (λ q n → let o = normal-soundA apps b n q (Mt-~ (Mt-mono i mx) p) ma
             in out (r-bev (Out.run o)) (Out.mt o) (Out.nio o) (Out.pl o) (Out.r0 o))
closureCalls apps i (m-lamωᶜ {b = b₀} mx) (~fn p) ma =
  (λ q e n → let o = normal-soundA apps b₀ n q m-unit (m-pair (Mt-~ (Mt-mono i mx) p) ma)
             in out (r-evωᶜ (Out.run o)) (Out.mt o) (Out.nio o) (Out.pl o) (Out.r0 o))
  , (λ q n → let o = normal-soundA apps (cin b₀) n q (Mt-~ (Mt-mono i mx) p) ma
             in out (r-bevᶜ (Out.run o)) (Out.mt o) (Out.nio o) (Out.pl o) (Out.r0 o))
closureCalls apps i (m-var _) p ma = (λ ()) , (λ ())
closureCalls apps i m-hidden p ma = (λ ()) , (λ ())
closureCalls apps i (m-op _ _ _ _) p ma = (λ ()) , (λ ())
closureCalls apps i (m-condˡ _ _) p ma = (λ ()) , (λ ())
closureCalls apps i (m-condʳ _ _) p ma = (λ ()) , (λ ())
closureCalls apps i (m-app _ _ _) p ma = (λ ()) , (λ ())

------------------------------------------------------------------------
-- 4. The walk's value: the chain of accumulators
------------------------------------------------------------------------

-- the step's symbols: the node's word `v 0`, the accumulator `v 2`
stepSyms : ∀ {b₁ b} → ⟦ b₁ ⟧b → ⟦ b ⟧b → Syms
stepSyms {b₁} {b} x h = (0 , (b₁ , x)) ∷ (2 , (b , h)) ∷ []

-- ★ from `h`, over the words `xs`, the walk ends at `w`: each step `between`'s
data WalkR (bx : SV) {b₁ b : Base} : List ⟦ b₁ ⟧b → ⟦ b ⟧b → ⟦ b ⟧b → Set where
  wr-nil  : ∀ {h} → WalkR bx [] h h
  wr-cons : ∀ {x xs h h′ w} → Mt (σS (stepSyms x h)) bx (Bt b) (mbase h′) → WalkR bx xs h′ w → WalkR bx (x ∷ xs) h w

-- ★ a closure's calls, on any copy and accumulator, owned and lent, end where the walk over `xs` does
Calls : (bx : SV) {b₁ b : Base} (g : Gr) → List ⟦ b₁ ⟧b → MV (Fn many g (Bt b) (Bt b)) → Set
Calls bx {b₁} {b} g xs ft = ∀ {fv} → fv ~ ft → ∀ (h : ⟦ b ⟧b)
  → (∀ {Γ} {ds : Defs Γ} {E} (e : MV E) n → COut ds (levω {g = g}) e (mpair fv (mbase h)) n (λ w → WalkR bx {b₁} xs h (er w)))
  × (∀ {Γ} {ds : Defs Γ} n → COut ds (bev {g = g}) fv (mbase h) n (λ w → WalkR bx {b₁} xs h (er w)))

-- ★ the tail's symbol called: its closure's calls
appsW : ∀ {bx b₁ b g xs} {ft : MV (Fn many g (Bt b) (Bt b))} (ss : Syms) → Calls bx {b₁} {b} g xs ft → Apps (σW ss ft)
appsW {b = b} {g = g} {ft = ft} ss calls = record { app-evω = ev ; app-bev = bv }
  where
    ev : ∀ {k g′ A B} {fv : MV (Fn many g′ A B)} → Asg.at (σW ss ft) k (Fn many g′ A B) fv → ∀ {sa} {a : MV A} → Mt (σW ss ft) sa A a
       → ∀ {Γ} {ds : Defs Γ} {E} (e : MV E) n → Out (σW ss ft) ds (levω {g = g′} {E = E}) e (mpair fv a) n (sv-app k sa)
    ev (inj₁ (_ , _ , _ , ())) ma e n
    ev (inj₂ (refl , kid p)) {a = mbase h} ma e n =
      let c = proj₁ (calls p h) e n
      in out (COut.run c) (m-app (inj₂ (refl , kid p)) ma (ret-evω (COut.run c) (COut.nio c))) (COut.nio c) (COut.pl c) (COut.r0 c)
    bv : ∀ {k g′ A B} {fv : MV (Fn many g′ A B)} → Asg.at (σW ss ft) k (Fn many g′ A B) fv → ∀ {sa} {a : MV A} → Mt (σW ss ft) sa A a
       → ∀ {Γ} {ds : Defs Γ} n → Out (σW ss ft) ds (bev {g = g′}) fv a n (sv-app k sa)
    bv (inj₁ (_ , _ , _ , ())) ma n
    bv (inj₂ (refl , kid p)) {a = mbase h} ma n =
      let c = proj₂ (calls p h) n
      in out (COut.run c) (m-app (inj₂ (refl , kid p)) ma (ret-bev (COut.run c) (COut.nio c))) (COut.nio c) (COut.pl c) (COut.r0 c)

------------------------------------------------------------------------
-- 5. The closures' calls
------------------------------------------------------------------------

-- the closures' calls, as the reader read them (`applied`'s): nil's the identity, a node's the step then its tail's
module Closures {Γ} (ds : Defs Γ) {b₁ b : Base} {g : Gr} {fz zl fc cl bx : SV}
                (nilL  : callL fz (sv-var 2) ≡ just zl)
                (nilO  : callSV fz (sv-var 2) ≡ just (sv-var 2))
                (consL : callL fc (sv-var 2) ≡ just cl)
                (consO : callSV fc (sv-var 2) ≡ just (sv-app 1 bx))
                (wy : wordy (1 ∷ []) bx ≡ true) where

  Clo : Set
  Clo = MV (Fn many g (Bt b) (Bt b))

  -- nil's call returns the accumulator
  nilW : ∀ {h} {w : MV (Bt b)} → Mt (σS ((2 , (b , h)) ∷ [])) (sv-var 2) (Bt b) w → WalkR bx {b₁} [] h (er w)
  nilW (m-var (_ , _ , here refl , refl)) = wr-nil
  nilW (m-var (_ , _ , there () , _))

  -- a node's call: the step on the accumulator, then the tail's closure's call on it
  stepW : ∀ {x xs h} {ft : Clo} → Calls bx {b₁} {b} g xs ft → ∀ {w : MV (Bt b)}
        → Mt (σW (stepSyms x h) ft) (sv-app 1 bx) (Bt b) w → WalkR bx (x ∷ xs) h (er w)
  stepW calls (m-app (inj₁ (_ , _ , _ , ())) ma r)
  stepW calls (m-app {a = mbase h″} (inj₂ (refl , kid p₁)) ma r) =
    let c = proj₁ (calls p₁ h″) {ds = ds} mone 0
    in wr-cons (mt-wordy ma wy) (subst (WalkR bx _ h″) (rb-det (ret-evω (COut.run c) (COut.nio c)) r) (COut.q c))

  -- the lent call ends where the owned one does: both the closure's meaning's
  lentW : ∀ {xs h} {fv : Clo} {Γ′} {ds′ : Defs Γ′} {wl : MV (Bt b)} {nl nl′ tl} (rl : Run ds′ (levω {g = g} {E = One}) mone (mpair fv (mbase h)) nl (gives wl nl′) tl)
        → ios tl ≡ [] → WalkR bx {b₁} xs h (er wl)
        → ∀ {Γ″} {ds″ : Defs Γ″} {w : MV (Bt b)} {n n′ t} (r : Run ds″ (bev {g = g}) fv (mbase h) n (gives w n′) t) → ios t ≡ []
        → WalkR bx {b₁} xs h (er w)
  lentW rl ql wl r q = subst (WalkR bx _ _) (rb-det (ret-evω rl ql) (ret-bev r q)) wl

  nilEv : ∀ {w₀ : Clo} → Mt (σS []) fz (Fn many g (Bt b) (Bt b)) w₀ → ∀ {fv} → fv ~ w₀ → ∀ h
        → ∀ {Γ′} {ds′ : Defs Γ′} {E′} (e′ : MV E′) n → COut ds′ (levω {g = g}) e′ (mpair fv (mbase h)) n (λ w → WalkR bx {b₁} [] h (er w))
  nilEv m p h e′ n =
    let o = proj₁ (closureCalls {σ′ = σS ((2 , (b , h)) ∷ [])} (no-apps (noS ((2 , (b , h)) ∷ []))) (λ {k} {A} {v} q → σS-none {σS ((2 , (b , h)) ∷ [])} {k} {A} {v} q) m p {a = mbase h} (m-var (0 , (b , h) , here refl , refl))) nilO e′ n
    in cout (Out.run o) (Out.nio o) (Out.pl o) (Out.r0 o) (nilW (Out.mt o))

  nilCalls : ∀ {w₀ : Clo} → Mt (σS []) fz (Fn many g (Bt b) (Bt b)) w₀ → Calls bx {b₁} {b} g [] w₀
  nilCalls m p h =
    nilEv m p h
    , λ n → let o = proj₂ (closureCalls {σ′ = σS ((2 , (b , h)) ∷ [])} (no-apps (noS ((2 , (b , h)) ∷ []))) (λ {k} {A} {v} q → σS-none {σS ((2 , (b , h)) ∷ [])} {k} {A} {v} q) m p {a = mbase h} (m-var (0 , (b , h) , here refl , refl))) nilL n
                l = nilEv m p h {ds′ = ds} mone 0
            in cout (Out.run o) (Out.nio o) (Out.pl o) (Out.r0 o) (lentW (COut.run l) (COut.nio l) (COut.q l) (Out.run o) (Out.nio o))

  consEv : ∀ {x xs} {ft : Clo} → Calls bx {b₁} {b} g xs ft → ∀ {w₀ : Clo} → Mt (σW ((0 , (b₁ , x)) ∷ []) ft) fc (Fn many g (Bt b) (Bt b)) w₀
         → ∀ {fv} → fv ~ w₀ → ∀ h
         → ∀ {Γ′} {ds′ : Defs Γ′} {E′} (e′ : MV E′) n → COut ds′ (levω {g = g}) e′ (mpair fv (mbase h)) n (λ w → WalkR bx {b₁} (x ∷ xs) h (er w))
  consEv {x} {ft = ft} calls m p h e′ n =
    let o = proj₁ (closureCalls (appsW (stepSyms x h) calls) (σW-mono (λ { (here q) → here q ; (there ()) }) ft) m p {a = mbase h}
                     (m-var (inj₁ (0 , (b , h) , there (here refl) , refl)))) consO e′ n
    in cout (Out.run o) (Out.nio o) (Out.pl o) (Out.r0 o) (stepW calls (Out.mt o))

  consCalls : ∀ {x xs} {ft : Clo} → Calls bx {b₁} {b} g xs ft → ∀ {w₀ : Clo} → Mt (σW ((0 , (b₁ , x)) ∷ []) ft) fc (Fn many g (Bt b) (Bt b)) w₀
            → Calls bx {b₁} {b} g (x ∷ xs) w₀
  consCalls {x} {ft = ft} calls m p h =
    consEv calls m p h
    , λ n → let o = proj₂ (closureCalls (appsW (stepSyms x h) calls) (σW-mono (λ { (here q) → here q ; (there ()) }) ft) m p {a = mbase h}
                           (m-var (inj₁ (0 , (b , h) , there (here refl) , refl)))) consL n
                l = consEv calls m p h {ds′ = ds} mone 0
            in cout (Out.run o) (Out.nio o) (Out.pl o) (Out.r0 o) (lentW (COut.run l) (COut.nio l) (COut.q l) (Out.run o) (Out.nio o))

------------------------------------------------------------------------
-- 6. ★★ The walk's fold, owned, by structural induction on the list
------------------------------------------------------------------------

module Induction {Γ} (ds : Defs Γ) {E b₁ b g} (pa : SrcPath)
                 (alg : Tm Γ E (LF∙ (LIST b₁) (Fn many g (Bt b) (Bt b))) (Fn many g (Bt b) (Bt b)))
                 {fz zl fc cl bx : SV}
                 (nilA  : normal ds alg (envOf E) (sv-inl sv-unit) ≡ just fz)
                 (nilL  : callL fz (sv-var 2) ≡ just zl)
                 (nilO  : callSV fz (sv-var 2) ≡ just (sv-var 2))
                 (consA : normal ds alg (envOf E) (sv-inr (sv-pair (sv-var 0) (sv-var 1))) ≡ just fc)
                 (consL : callL fc (sv-var 2) ≡ just cl)
                 (consO : callSV fc (sv-var 2) ≡ just (sv-app 1 bx))
                 (wy : wordy (1 ∷ []) bx ≡ true)
                 (e : MV E) where

  open Closures ds {b₁} {b} {g} {fz} {zl} {fc} {cl} {bx} nilL nilO consL consO wy

  -- the list's fold: each layer's closure, its calls the walk's over the list's words
  record FOut (v : MV (μt (LIST b₁))) (n : ℕ) : Set where
    constructor fout
    field
      {w}   : Clo
      {n′}  : ℕ
      {t}   : Trace
      run   : Run ds (lcata (LIST b₁) {at = pa} owns alg) e v n (gives w n′) t
      nio   : ios t ≡ []
      pl    : Plain run
      r0    : rounds run ≡ 0
      calls : Calls bx {b₁} {b} g (elems v) w

  -- ★★ the fold runs on any list, each layer's closure the walk's
  foldW : ∀ (v : MV (μt (LIST b₁))) n → FOut v n
  foldW (mmu i (minl mone)) n =
    let o = normal-sound {σS []} (noS []) alg n nilA (env-mt e) (m-inl m-unit)
    in fout (r-cata late (m-inl (fm-gives m-one)) (go-on (Out.run o)))
            (trans (ios-late (Out.t o) i (gives (Out.w o) (Out.n′ o))) (Out.nio o)) ((_ , refl) , (tt , Out.pl o)) (Out.r0 o)
            (nilCalls (Out.mt o))
  foldW (mmu i (minr (mpair (mbase x) tl))) n =
    let r = foldW tl n
        o = normal-soundA (appsW ((0 , (b₁ , x)) ∷ []) (FOut.calls r)) alg (FOut.n′ r) consA (env-mt e)
              (m-inr (m-pair (m-var (inj₁ (0 , (b₁ , x) , here refl , refl))) (m-var (inj₂ (refl , kid (~-refl (FOut.w r)))))))
    in fout (r-cata late (m-inr (fm-gives (m-pair m-b (go-on (fm-gives (m-id (FOut.run r))))))) (go-on (Out.run o)))
            (trans (ios-late (FOut.t r ++ Out.t o) i (gives (Out.w o) (Out.n′ o))) (nio-++ (FOut.t r) (Out.t o) (FOut.nio r) (Out.nio o)))
            ((_ , refl) , ((tt , FOut.pl r) , Out.pl o)) (cong₂ _+_ (FOut.r0 r) (Out.r0 o))
            (consCalls (FOut.calls r) (Out.mt o))

  -- ★★ the site's run: the fold, then the list's closure called owned on the accumulator; its value the walk's end
  record SiteOut (v : MV (μt (LIST b₁))) (h : ⟦ b ⟧b) (n : ℕ) : Set where
    constructor sout
    field
      wo : WalkOut ds pa owns alg e v (mbase h) n
      wr : WalkR bx {b₁} (elems v) h (er (WalkOut.w wo))

  siteRun : ∀ v h n → SiteOut v h n
  siteRun v h n =
    let r = foldW v n
        c = proj₁ (FOut.calls r (~-refl (FOut.w r)) h) e (FOut.n′ r)
    in sout (wout (r-∘ (r-⊗ (FOut.run r) (go-on (fm-gives r-id))) (go-on (COut.run c)))
                  (nio-++ (FOut.t r ++ []) (COut.t c) (nio-++ (FOut.t r) [] (FOut.nio r) refl) (COut.nio c))
                  ((FOut.pl r , tt) , COut.pl c) (cong₂ _+_ (cong₂ _+_ (FOut.r0 r) refl) (COut.r0 c)))
            (COut.q c)

------------------------------------------------------------------------
-- 7. ★★ The walk's fold, lent: as `Induction`'s, the node read where it lies beside the environment (`r-bcata`), the
-- tail folded lent, nothing freed
------------------------------------------------------------------------

module InductionB {Γ} (ds : Defs Γ) {E b₁ b g} (pa : SrcPath) {p : lentOn ≡ true}
                  (alg : Tm Γ (LF∙ (LIST b₁) (μt (LIST b₁)) ⊗t E) (LF∙ (shapeF (LIST b₁)) (Fn many g (Bt b) (Bt b))) (Fn many g (Bt b) (Bt b)))
                  {fz zl fc cl bx : SV}
                  (nilA  : normal ds alg (envOf (LF∙ (LIST b₁) (μt (LIST b₁)) ⊗t E)) (sv-inl sv-unit) ≡ just fz)
                  (nilL  : callL fz (sv-var 2) ≡ just zl)
                  (nilO  : callSV fz (sv-var 2) ≡ just (sv-var 2))
                  (consA : normal ds alg (envOf (LF∙ (LIST b₁) (μt (LIST b₁)) ⊗t E)) (sv-inr (sv-pair (sv-var 0) (sv-var 1))) ≡ just fc)
                  (consL : callL fc (sv-var 2) ≡ just cl)
                  (consO : callSV fc (sv-var 2) ≡ just (sv-app 1 bx))
                  (wy : wordy (1 ∷ []) bx ≡ true)
                  (e : MV E) where

  open Closures ds {b₁} {b} {g} {fz} {zl} {fc} {cl} {bx} nilL nilO consL consO wy

  record FOutB (v : MV (μt (LIST b₁))) (n : ℕ) : Set where
    constructor foutB
    field
      {w}   : Clo
      {n′}  : ℕ
      {t}   : Trace
      run   : Run ds (lcata (LIST b₁) {at = pa} (borrows p) alg) (mpair v e) mone n (gives w n′) t
      nio   : ios t ≡ []
      pl    : Plain run
      r0    : rounds run ≡ 0
      calls : Calls bx {b₁} {b} g (elems v) w

  -- ★★ the lent fold runs on any list, each layer's closure the walk's
  foldB : ∀ (v : MV (μt (LIST b₁))) n → FOutB v n
  foldB (mmu i (minl mone)) n =
    let o = normal-sound {σS []} (noS []) alg n nilA (env-mt (mpair (minl mone) e)) (m-inl m-unit)
    in foutB (r-bcata (b-inl (fm-gives b-one)) (go-on (Out.run o))) (Out.nio o) (tt , Out.pl o) (Out.r0 o) (nilCalls (Out.mt o))
  foldB (mmu i (minr (mpair (mbase x) tl))) n =
    let r = foldB tl n
        o = normal-soundA (appsW ((0 , (b₁ , x)) ∷ []) (FOutB.calls r)) alg (FOutB.n′ r) consA (env-mt (mpair (minr (mpair (mbase x) tl)) e))
              (m-inr (m-pair (m-var (inj₁ (0 , (b₁ , x) , here refl , refl))) (m-var (inj₂ (refl , kid (~-refl (FOutB.w r)))))))
    in foutB (r-bcata (b-inr (fm-gives (b-pair b-b (go-on (fm-gives (b-id (FOutB.run r))))))) (go-on (Out.run o)))
             (nio-++ (FOutB.t r) (Out.t o) (FOutB.nio r) (Out.nio o)) ((tt , FOutB.pl r) , Out.pl o) (cong₂ _+_ (FOutB.r0 r) (Out.r0 o))
             (consCalls (FOutB.calls r) (Out.mt o))

  -- ★★ the lent site's run: the lent fold, then the list's closure called owned on the accumulator
  record SiteOutB (v : MV (μt (LIST b₁))) (h : ⟦ b ⟧b) (n : ℕ) : Set where
    constructor soutB
    field
      wo : WalkOut ds pa (borrows p) alg (mpair v e) mone (mbase h) n
      wr : WalkR bx {b₁} (elems v) h (er (WalkOut.w wo))

  siteRunB : ∀ v h n → SiteOutB v h n
  siteRunB v h n =
    let r = foldB v n
        c = proj₁ (FOutB.calls r (~-refl (FOutB.w r)) h) (mpair v e) (FOutB.n′ r)
    in soutB (wout (r-∘ (r-⊗ (FOutB.run r) (go-on (fm-gives r-id))) (go-on (COut.run c)))
                   (nio-++ (FOutB.t r ++ []) (COut.t c) (nio-++ (FOutB.t r) [] (FOutB.nio r) refl) (COut.nio c))
                   ((FOutB.pl r , tt) , COut.pl c) (cong₂ _+_ (cong₂ _+_ (FOutB.r0 r) refl) (COut.r0 c)))
             (COut.q c)
