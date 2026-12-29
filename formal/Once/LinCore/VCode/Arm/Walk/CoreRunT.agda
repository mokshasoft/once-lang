-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Walk.CoreRunT — plan 0.159, the other tree walks, FLATTEN B F2: ★★ A TREE ACCUMULATOR WALK
-- RUNS IN THE CORE, on any tree. `Arm.Walk.CoreRun`'s form (its second instance: its chain `WalkS`, its calls `CallsS`,
-- its closures' calls `closureCalls`), at a tree's fold into an `Int`-list function whose node closure is flatten's
-- (`Arm.Walk.CoverTree.PushReadT`): `\acc -> first (cons word (second acc))`. The fold builds each node's closure
-- (`r-cata now`: a tree's layer, two children, is no loop's), the site calls the root's (owned). A node closure's call
-- is its body's normal form, its symbols standing for the left child's closure (`v 0`), the node's word (`v 1`), the
-- right child's closure (`v 2`) and the accumulator (`v 3`): the right child's chain from the accumulator, the cons, the
-- left child's chain (`stepT`). The value: the chain of conses over the tree's words right to left (`revIn`) — what the
-- machine's loop (the nodes still to visit pushed, bench/cata/hand/tree-flatten.s) computes.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit.Base using (⊤; tt)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe.Base using (just)
open import Data.Bool.Base using (true)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; int)

module Once.LinCore.VCode.Arm.Walk.CoreRunT
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; sv-unit; sv-pair; sv-inl; sv-inr; sv-var; sv-app; sv-in; envOf; normal)
open import Once.LinCore.CoreOpt.Recognise.MonoidInversion fmt using (LIST)
open import Once.LinCore.CoreOpt.Recognise.Accumulate fmt using (callSV; callL)
open import Once.LinCore.CoreOpt.NormaliseSound fmt ans bw using (Asg; Asg₀; asg; module Asg; erAsg; NoFn; Mt; m-unit; m-pair;
  m-inl; m-inr; m-var; m-in; m-app; er-~; Out; out; module Out; Apps; no-apps; normal-soundA; normal-sound; nio-++)
open import Once.LinCore.Core.Values fmt bw using (MV; mone; mpair; minl; minr; mbase; mmu; Trace)
open import Once.LinCore.Events.Semantics fmt ans bw using (Run; gives; go-on; fm-gives; er; ios; now; r-cata; m-id; m-one; m-b;
  m-inl; m-inr; m-pair; r-∘; r-⊗; r-id; r-bcata; b-id; b-one; b-b; b-inl; b-inr; b-pair)
open import Once.LinCore.Events.Total fmt ans bw using (_~_; ~-refl; ~-trans)
open import Once.LinCore.Image.PlainRuns fmt ans bw using (Plain)
open import Once.LinCore.Events.Spends fmt ans bw using (rounds)
open import Once.LinCore.VCode.Arm.Monoid.ImageRun fmt ans bw using (env-mt)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Syms; σS₀; σS; noS)
open import Once.LinCore.VCode.Arm.Walk.Step fmt ans bw using (site; WalkOut; wout)
open import Once.LinCore.VCode.Arm.Walk.CoreRun fmt ans bw using (_⊆ₐ_; WalkS; wr-nil; wr-cons; walkS-++; CallsS; COut; cout;
  module COut; closureCalls; ret-evω; ret-bev; rb-det; AccE; acc; Kid; kid; σS-none)
open import Once.LinCore.VCode.Arm.Walk.CoverTree fmt bw using (TREE; nodeX; pushT)
open import Once.LinCore.VCode.Arm.Walk.CorePush fmt ans bw using (elemsE; revOnto; walk-cons)

-- the accumulator: a list of words
L : LTy
L = μt (LIST int)

------------------------------------------------------------------------
-- 1. The symbols: the node's word `v 1`, the accumulator `v 3`, the children's closures `v 0` and `v 2`
------------------------------------------------------------------------

nodeSymsT : ⟦ int ⟧b → Syms
nodeSymsT x = (1 , (int , x)) ∷ []

σAT₀ : Syms → ⟦ L ⟧ → Asg₀
σAT₀ ss a k A d = σS₀ ss k A d ⊎ (k ≡ 3 × AccE L a A d)

σAT : Syms → ⟦ L ⟧ → Asg
σAT ss a = erAsg (σAT₀ ss a)

noAT : ∀ ss (a : ⟦ L ⟧) → NoFn (σAT ss a)
noAT ss a k (inj₁ (_ , _ , _ , ()))

-- the children's closures
KidT : ∀ {T} → MV T → MV T → ℕ → (A : LTy) → MV A → Set
KidT fl fr k A v = (k ≡ 0 × Kid fl A v) ⊎ (k ≡ 2 × Kid fr A v)

kidT-cl : ∀ {T} {fl fr : MV T} {k A} {v v′ : MV A} → v′ ~ v → KidT fl fr k A v → KidT fl fr k A v′
kidT-cl p (inj₁ (e , kid q)) = inj₁ (e , kid (~-trans p q))
kidT-cl p (inj₂ (e , kid q)) = inj₂ (e , kid (~-trans p q))

-- ★ a node closure's body's symbols: the word, the accumulator, the children's closures
σWT : Syms → ⟦ L ⟧ → ∀ {T} → MV T → MV T → Asg
σWT ss a fl fr = asg (λ k A v → σAT₀ ss a k A (er v) ⊎ KidT fl fr k A v) cl
  where
    cl : ∀ {k A} {v v′ : MV A} → v′ ~ v → σAT₀ ss a k A (er v) ⊎ KidT fl fr k A v → σAT₀ ss a k A (er v′) ⊎ KidT fl fr k A v′
    cl {k} {A} p (inj₁ q) = inj₁ (subst (σAT₀ ss a k A) (sym (er-~ p)) q)
    cl p (inj₂ q) = inj₂ (kidT-cl p q)

-- …at the node's fold, no accumulator named
σNT : Syms → ∀ {T} → MV T → MV T → Asg
σNT ss fl fr = asg (λ k A v → σS₀ ss k A (er v) ⊎ KidT fl fr k A v) cl
  where
    cl : ∀ {k A} {v v′ : MV A} → v′ ~ v → σS₀ ss k A (er v) ⊎ KidT fl fr k A v → σS₀ ss k A (er v′) ⊎ KidT fl fr k A v′
    cl {k} {A} p (inj₁ q) = inj₁ (subst (σS₀ ss k A) (sym (er-~ p)) q)
    cl p (inj₂ q) = inj₂ (kidT-cl p q)

σNT-W : ∀ (ss : Syms) (a : ⟦ L ⟧) {T} (fl fr : MV T) → σNT ss fl fr ⊆ₐ σWT ss a fl fr
σNT-W ss a fl fr (inj₁ q) = inj₁ (inj₁ q)
σNT-W ss a fl fr (inj₂ q) = inj₂ q

------------------------------------------------------------------------
-- 2. The step and the chain
------------------------------------------------------------------------

-- ★ the step: the node's word consed onto the accumulator
bxT : SV
bxT = sv-in (sv-inr (sv-pair (sv-var 1) (sv-var 3)))

StepT : ⟦ int ⟧b → ⟦ L ⟧ → MV L → Set
StepT x a v′ = Mt (σAT (nodeSymsT x) a) bxT L v′

CallsT : (g : Gr) → List ⟦ int ⟧b → MV (Fn many g L L) → Set
CallsT g = CallsS StepT g

-- ★ the children's symbols called: their closures' calls
appsWT : ∀ {g xl xr} {fl fr : MV (Fn many g L L)} (ss : Syms) (a₀ : ⟦ L ⟧) → CallsT g xl fl → CallsT g xr fr → Apps (σWT ss a₀ fl fr)
appsWT {g = g} {fl = fl} {fr} ss a₀ cl cr = record { app-evω = ev ; app-bev = bv }
  where
    ev : ∀ {k g′ A B} {fv : MV (Fn many g′ A B)} → Asg.at (σWT ss a₀ fl fr) k (Fn many g′ A B) fv → ∀ {sa} {a : MV A} → Mt (σWT ss a₀ fl fr) sa A a
       → ∀ {Γ} {ds : Defs Γ} {E} (e : MV E) n → Out (σWT ss a₀ fl fr) ds (levω {g = g′} {E = E}) e (mpair fv a) n (sv-app k sa)
    ev (inj₁ (inj₁ (_ , _ , _ , ()))) ma e n
    ev (inj₂ (inj₁ (refl , kid p))) {a = a} ma e n =
      let c = proj₁ (cl p a) e n
      in out (COut.run c) (m-app (inj₂ (inj₁ (refl , kid p))) ma (ret-evω (COut.run c) (COut.nio c))) (COut.nio c) (COut.pl c) (COut.r0 c)
    ev (inj₂ (inj₂ (refl , kid p))) {a = a} ma e n =
      let c = proj₁ (cr p a) e n
      in out (COut.run c) (m-app (inj₂ (inj₂ (refl , kid p))) ma (ret-evω (COut.run c) (COut.nio c))) (COut.nio c) (COut.pl c) (COut.r0 c)
    bv : ∀ {k g′ A B} {fv : MV (Fn many g′ A B)} → Asg.at (σWT ss a₀ fl fr) k (Fn many g′ A B) fv → ∀ {sa} {a : MV A} → Mt (σWT ss a₀ fl fr) sa A a
       → ∀ {Γ} {ds : Defs Γ} n → Out (σWT ss a₀ fl fr) ds (bev {g = g′}) fv a n (sv-app k sa)
    bv (inj₁ (inj₁ (_ , _ , _ , ()))) ma n
    bv (inj₂ (inj₁ (refl , kid p))) {a = a} ma n =
      let c = proj₂ (cl p a) n
      in out (COut.run c) (m-app (inj₂ (inj₁ (refl , kid p))) ma (ret-bev (COut.run c) (COut.nio c))) (COut.nio c) (COut.pl c) (COut.r0 c)
    bv (inj₂ (inj₂ (refl , kid p))) {a = a} ma n =
      let c = proj₂ (cr p a) n
      in out (COut.run c) (m-app (inj₂ (inj₂ (refl , kid p))) ma (ret-bev (COut.run c) (COut.nio c))) (COut.nio c) (COut.pl c) (COut.r0 c)

-- …at a node's fold
appsNT : ∀ {g xl xr} {fl fr : MV (Fn many g L L)} (ss : Syms) → CallsT g xl fl → CallsT g xr fr → Apps (σNT ss fl fr)
appsNT {g = g} {fl = fl} {fr} ss cl cr = record { app-evω = ev ; app-bev = bv }
  where
    ev : ∀ {k g′ A B} {fv : MV (Fn many g′ A B)} → Asg.at (σNT ss fl fr) k (Fn many g′ A B) fv → ∀ {sa} {a : MV A} → Mt (σNT ss fl fr) sa A a
       → ∀ {Γ} {ds : Defs Γ} {E} (e : MV E) n → Out (σNT ss fl fr) ds (levω {g = g′} {E = E}) e (mpair fv a) n (sv-app k sa)
    ev (inj₁ (_ , _ , _ , ())) ma e n
    ev (inj₂ (inj₁ (refl , kid p))) {a = a} ma e n =
      let c = proj₁ (cl p a) e n
      in out (COut.run c) (m-app (inj₂ (inj₁ (refl , kid p))) ma (ret-evω (COut.run c) (COut.nio c))) (COut.nio c) (COut.pl c) (COut.r0 c)
    ev (inj₂ (inj₂ (refl , kid p))) {a = a} ma e n =
      let c = proj₁ (cr p a) e n
      in out (COut.run c) (m-app (inj₂ (inj₂ (refl , kid p))) ma (ret-evω (COut.run c) (COut.nio c))) (COut.nio c) (COut.pl c) (COut.r0 c)
    bv : ∀ {k g′ A B} {fv : MV (Fn many g′ A B)} → Asg.at (σNT ss fl fr) k (Fn many g′ A B) fv → ∀ {sa} {a : MV A} → Mt (σNT ss fl fr) sa A a
       → ∀ {Γ} {ds : Defs Γ} n → Out (σNT ss fl fr) ds (bev {g = g′}) fv a n (sv-app k sa)
    bv (inj₁ (_ , _ , _ , ())) ma n
    bv (inj₂ (inj₁ (refl , kid p))) {a = a} ma n =
      let c = proj₂ (cl p a) n
      in out (COut.run c) (m-app (inj₂ (inj₁ (refl , kid p))) ma (ret-bev (COut.run c) (COut.nio c))) (COut.nio c) (COut.pl c) (COut.r0 c)
    bv (inj₂ (inj₂ (refl , kid p))) {a = a} ma n =
      let c = proj₂ (cr p a) n
      in out (COut.run c) (m-app (inj₂ (inj₂ (refl , kid p))) ma (ret-bev (COut.run c) (COut.nio c))) (COut.nio c) (COut.pl c) (COut.r0 c)

------------------------------------------------------------------------
-- 3. The closures' calls
------------------------------------------------------------------------

module ClosuresT {Γ} (ds : Defs Γ) {g : Gr} {fz zl fc cl : SV}
                 (nilL  : callL fz (sv-var 3) ≡ just zl)
                 (nilO  : callSV fz (sv-var 3) ≡ just (sv-var 3))
                 (consL : callL fc (sv-var 3) ≡ just cl)
                 (consO : callSV fc (sv-var 3) ≡ just pushT) where

  Clo : Set
  Clo = MV (Fn many g L L)

  -- nil's call returns the accumulator
  nilW : ∀ {a₀ : ⟦ L ⟧} {w : MV L} → Mt (σAT [] a₀) (sv-var 3) L w → WalkS StepT [] a₀ (er w)
  nilW (m-var (inj₁ (_ , _ , () , _)))
  nilW (m-var (inj₂ (refl , acc))) = wr-nil

  -- (the word's symbol, without the closures)
  wordT : ∀ {x} {a₀ : ⟦ L ⟧} {fl fr : Clo} {a₁ : ⟦ L ⟧} {y : MV (Bt int)} → Mt (σWT (nodeSymsT x) a₀ fl fr) (sv-var 1) (Bt int) y
        → Mt (σAT (nodeSymsT x) a₁) (sv-var 1) (Bt int) y
  wordT (m-var (inj₁ (inj₁ q))) = m-var (inj₁ q)
  wordT (m-var (inj₁ (inj₂ (() , _))))
  wordT (m-var (inj₂ (inj₁ (() , _))))
  wordT (m-var (inj₂ (inj₂ (() , _))))

  -- ★ a node's call: the right child's chain from the accumulator, the cons, the left child's chain
  stepT : ∀ {x xl xr} {a₀ : ⟦ L ⟧} {fl fr : Clo} → CallsT g xl fl → CallsT g xr fr → ∀ {w : MV L}
        → Mt (σWT (nodeSymsT x) a₀ fl fr) pushT L w → WalkS StepT (xr ++ x ∷ xl) a₀ (er w)
  stepT cL cR (m-app (inj₁ (inj₁ (_ , _ , _ , ()))) ma r)
  stepT cL cR (m-app (inj₂ (inj₂ (() , _))) ma r)
  stepT {x} cL cR (m-app {a = a″} (inj₂ (inj₁ (refl , kid p₀)))
                     (m-in {i = j} (m-inr (m-pair m1 (m-app {a = a′} {w = y₂} (inj₂ (inj₂ (refl , kid p₂))) (m-var (inj₁ (inj₂ (refl , acc)))) r₂)))) r) =
    let cr′ = proj₁ (cR p₂ a′) {ds = ds} mone 0
        wR  = subst (WalkS StepT _ (er a′)) (rb-det (ret-evω (COut.run cr′) (COut.nio cr′)) r₂) (COut.q cr′)
        cl′ = proj₁ (cL p₀ a″) {ds = ds} mone 0
        wL  = subst (WalkS StepT _ (er a″)) (rb-det (ret-evω (COut.run cl′) (COut.nio cl′)) r) (COut.q cl′)
    in walkS-++ wR (wr-cons (m-in {i = j} (m-inr (m-pair (wordT {a₁ = er y₂} m1) (m-var {v = y₂} (inj₂ (refl , acc)))))) wL)
  stepT cL cR (m-app (inj₂ (inj₁ (refl , kid p₀))) (m-in (m-inr (m-pair m1 (m-app (inj₁ (inj₁ (_ , _ , _ , ()))) m3 r₂)))) r)
  stepT cL cR (m-app (inj₂ (inj₁ (refl , kid p₀))) (m-in (m-inr (m-pair m1 (m-app (inj₂ (inj₁ (() , _))) m3 r₂)))) r)
  stepT cL cR (m-app (inj₂ (inj₁ (refl , kid p₀))) (m-in (m-inr (m-pair m1 (m-app (inj₂ (inj₂ (refl , kid p₂))) (m-var (inj₁ (inj₁ (_ , _ , here () , _)))) r₂)))) r)
  stepT cL cR (m-app (inj₂ (inj₁ (refl , kid p₀))) (m-in (m-inr (m-pair m1 (m-app (inj₂ (inj₂ (refl , kid p₂))) (m-var (inj₁ (inj₁ (_ , _ , there () , _)))) r₂)))) r)
  stepT cL cR (m-app (inj₂ (inj₁ (refl , kid p₀))) (m-in (m-inr (m-pair m1 (m-app (inj₂ (inj₂ (refl , kid p₂))) (m-var (inj₂ (inj₁ (() , _)))) r₂)))) r)
  stepT cL cR (m-app (inj₂ (inj₁ (refl , kid p₀))) (m-in (m-inr (m-pair m1 (m-app (inj₂ (inj₂ (refl , kid p₂))) (m-var (inj₂ (inj₂ (() , _)))) r₂)))) r)

  -- the lent call ends where the owned one does: both the closure's meaning's
  lentW : ∀ {xs} {a : MV L} {fv : Clo} {Γ′} {ds′ : Defs Γ′} {wl : MV L} {nl nl′ tl} (rl : Run ds′ (levω {g = g} {E = One}) mone (mpair fv a) nl (gives wl nl′) tl)
        → ios tl ≡ [] → WalkS StepT xs (er a) (er wl)
        → ∀ {Γ″} {ds″ : Defs Γ″} {w : MV L} {n n′ t} (r : Run ds″ (bev {g = g}) fv a n (gives w n′) t) → ios t ≡ []
        → WalkS StepT xs (er a) (er w)
  lentW rl ql wl r q = subst (WalkS StepT _ _) (rb-det (ret-evω rl ql) (ret-bev r q)) wl

  nilEv : ∀ {w₀ : Clo} → Mt (σS []) fz (Fn many g L L) w₀ → ∀ {fv} → fv ~ w₀ → ∀ (a : MV L)
        → ∀ {Γ′} {ds′ : Defs Γ′} {E′} (e′ : MV E′) n → COut ds′ (levω {g = g}) e′ (mpair fv a) n (λ w → WalkS StepT [] (er a) (er w))
  nilEv m p a e′ n =
    let o = proj₁ (closureCalls {σ′ = σAT [] (er a)} (no-apps (noAT [] (er a))) (λ {k} {A} {v} q → σS-none {σAT [] (er a)} {k} {A} {v} q) m p {a = a} (m-var (inj₂ (refl , acc)))) nilO e′ n
    in cout (Out.run o) (Out.nio o) (Out.pl o) (Out.r0 o) (nilW (Out.mt o))

  nilCalls : ∀ {w₀ : Clo} → Mt (σS []) fz (Fn many g L L) w₀ → CallsT g [] w₀
  nilCalls m p a =
    nilEv m p a
    , λ n → let o = proj₂ (closureCalls {σ′ = σAT [] (er a)} (no-apps (noAT [] (er a))) (λ {k} {A} {v} q → σS-none {σAT [] (er a)} {k} {A} {v} q) m p {a = a} (m-var (inj₂ (refl , acc)))) nilL n
                l = nilEv m p a {ds′ = ds} mone 0
            in cout (Out.run o) (Out.nio o) (Out.pl o) (Out.r0 o) (lentW (COut.run l) (COut.nio l) (COut.q l) (Out.run o) (Out.nio o))

  nodeEv : ∀ {x xl xr} {fl fr : Clo} → CallsT g xl fl → CallsT g xr fr → ∀ {w₀ : Clo} → Mt (σNT (nodeSymsT x) fl fr) fc (Fn many g L L) w₀
         → ∀ {fv} → fv ~ w₀ → ∀ (a : MV L)
         → ∀ {Γ′} {ds′ : Defs Γ′} {E′} (e′ : MV E′) n → COut ds′ (levω {g = g}) e′ (mpair fv a) n (λ w → WalkS StepT (xr ++ x ∷ xl) (er a) (er w))
  nodeEv {x} {fl = fl} {fr} cL cR m p a e′ n =
    let o = proj₁ (closureCalls (appsWT (nodeSymsT x) (er a) cL cR) (σNT-W (nodeSymsT x) (er a) fl fr) m p {a = a}
                     (m-var (inj₁ (inj₂ (refl , acc))))) consO e′ n
    in cout (Out.run o) (Out.nio o) (Out.pl o) (Out.r0 o) (stepT cL cR (Out.mt o))

  nodeCalls : ∀ {x xl xr} {fl fr : Clo} → CallsT g xl fl → CallsT g xr fr → ∀ {w₀ : Clo} → Mt (σNT (nodeSymsT x) fl fr) fc (Fn many g L L) w₀
            → CallsT g (xr ++ x ∷ xl) w₀
  nodeCalls {x} {fl = fl} {fr} cL cR m p a =
    nodeEv cL cR m p a
    , λ n → let o = proj₂ (closureCalls (appsWT (nodeSymsT x) (er a) cL cR) (σNT-W (nodeSymsT x) (er a) fl fr) m p {a = a}
                           (m-var (inj₁ (inj₂ (refl , acc))))) consL n
                l = nodeEv cL cR m p a {ds′ = ds} mone 0
            in cout (Out.run o) (Out.nio o) (Out.pl o) (Out.r0 o) (lentW (COut.run l) (COut.nio l) (COut.q l) (Out.run o) (Out.nio o))

------------------------------------------------------------------------
-- 4. ★★ The walk's fold, owned, by structural induction on the tree
------------------------------------------------------------------------

-- ★ a tree's words right to left: the order the walk takes them
revIn : MV (μt (TREE int)) → List ⟦ int ⟧b
revIn (mmu i (minl mone)) = []
revIn (mmu i (minr (mpair l (mpair (mbase x) r)))) = revIn r ++ x ∷ revIn l

module InductionT {Γ} (ds : Defs Γ) {E g} (pa : SrcPath)
                  (alg : Tm Γ E (LF∙ (TREE int) (Fn many g L L)) (Fn many g L L))
                  {fz zl fc cl : SV}
                  (nilA  : normal ds alg (envOf E) (sv-inl sv-unit) ≡ just fz)
                  (nilL  : callL fz (sv-var 3) ≡ just zl)
                  (nilO  : callSV fz (sv-var 3) ≡ just (sv-var 3))
                  (consA : normal ds alg (envOf E) (sv-inr nodeX) ≡ just fc)
                  (consL : callL fc (sv-var 3) ≡ just cl)
                  (consO : callSV fc (sv-var 3) ≡ just pushT)
                  (e : MV E) where

  open ClosuresT ds {g} {fz} {zl} {fc} {cl} nilL nilO consL consO

  -- the tree's fold: each node's closure, its calls the chain over the tree's words right to left
  record FOut (v : MV (μt (TREE int))) (n : ℕ) : Set where
    constructor fout
    field
      {w}   : Clo
      {n′}  : ℕ
      {t}   : Trace
      run   : Run ds (lcata (TREE int) {at = pa} owns alg) e v n (gives w n′) t
      nio   : ios t ≡ []
      pl    : Plain run
      r0    : rounds run ≡ 0
      calls : CallsT g (revIn v) w

  -- ★★ the fold runs on any tree, each node's closure the walk's
  foldT : ∀ (v : MV (μt (TREE int))) n → FOut v n
  foldT (mmu i (minl mone)) n =
    let o = normal-sound {σS []} (noS []) alg n nilA (env-mt e) (m-inl m-unit)
    in fout (r-cata now (m-inl (fm-gives m-one)) (go-on (Out.run o))) (Out.nio o) (refl , tt , Out.pl o) (Out.r0 o)
            (nilCalls (Out.mt o))
  foldT (mmu i (minr (mpair l (mpair (mbase x) r)))) n =
    let rl = foldT l n
        rr = foldT r (FOut.n′ rl)
        o  = normal-soundA (appsNT (nodeSymsT x) (FOut.calls rl) (FOut.calls rr)) alg (FOut.n′ rr) consA (env-mt e)
               (m-inr (m-pair (m-var (inj₂ (inj₁ (refl , kid (~-refl (FOut.w rl))))))
                              (m-pair (m-var (inj₁ (0 , (int , x) , here refl , refl))) (m-var (inj₂ (inj₂ (refl , kid (~-refl (FOut.w rr)))))))))
    in fout (r-cata now (m-inr (fm-gives (m-pair (m-id (FOut.run rl)) (go-on (fm-gives (m-pair m-b (go-on (fm-gives (m-id (FOut.run rr)))))))))) (go-on (Out.run o)))
            (nio-++ (FOut.t rl ++ FOut.t rr) (Out.t o) (nio-++ (FOut.t rl) (FOut.t rr) (FOut.nio rl) (FOut.nio rr)) (Out.nio o))
            (refl , (FOut.pl rl , (tt , FOut.pl rr)) , Out.pl o)
            (cong₂ _+_ (cong₂ _+_ (FOut.r0 rl) (FOut.r0 rr)) (Out.r0 o))
            (nodeCalls (FOut.calls rl) (FOut.calls rr) (Out.mt o))

  -- ★★ the site's run: the fold, then the root's closure called owned on the accumulator; its value the chain's end
  record SiteOut (v : MV (μt (TREE int))) (a : MV L) (n : ℕ) : Set where
    constructor sout
    field
      wo : WalkOut ds pa owns alg e v a n
      wr : WalkS StepT (revIn v) (er a) (er (WalkOut.w wo))

  siteRun : ∀ v a n → SiteOut v a n
  siteRun v a n =
    let r = foldT v n
        c = proj₁ (FOut.calls r (~-refl (FOut.w r)) a) e (FOut.n′ r)
    in sout (wout (r-∘ (r-⊗ (FOut.run r) (go-on (fm-gives r-id))) (go-on (COut.run c)))
                  (nio-++ (FOut.t r ++ []) (COut.t c) (nio-++ (FOut.t r) [] (FOut.nio r) refl) (COut.nio c))
                  ((FOut.pl r , tt) , COut.pl c) (cong₂ _+_ (cong₂ _+_ (FOut.r0 r) refl) (COut.r0 c)))
            (COut.q c)

------------------------------------------------------------------------
-- 5. ★★ The walk's fold, lent: as `InductionT`'s, the node read where it lies beside the environment (`r-bcata`), the
-- children folded lent, nothing freed
------------------------------------------------------------------------

module InductionBT {Γ} (ds : Defs Γ) {E g} (pa : SrcPath) {p : lentOn ≡ true}
                   (alg : Tm Γ (LF∙ (TREE int) (μt (TREE int)) ⊗t E) (LF∙ (shapeF (TREE int)) (Fn many g L L)) (Fn many g L L))
                   {fz zl fc cl : SV}
                   (nilA  : normal ds alg (envOf (LF∙ (TREE int) (μt (TREE int)) ⊗t E)) (sv-inl sv-unit) ≡ just fz)
                   (nilL  : callL fz (sv-var 3) ≡ just zl)
                   (nilO  : callSV fz (sv-var 3) ≡ just (sv-var 3))
                   (consA : normal ds alg (envOf (LF∙ (TREE int) (μt (TREE int)) ⊗t E)) (sv-inr nodeX) ≡ just fc)
                   (consL : callL fc (sv-var 3) ≡ just cl)
                   (consO : callSV fc (sv-var 3) ≡ just pushT)
                   (e : MV E) where

  open ClosuresT ds {g} {fz} {zl} {fc} {cl} nilL nilO consL consO

  record FOutB (v : MV (μt (TREE int))) (n : ℕ) : Set where
    constructor foutB
    field
      {w}   : Clo
      {n′}  : ℕ
      {t}   : Trace
      run   : Run ds (lcata (TREE int) {at = pa} (borrows p) alg) (mpair v e) mone n (gives w n′) t
      nio   : ios t ≡ []
      pl    : Plain run
      r0    : rounds run ≡ 0
      calls : CallsT g (revIn v) w

  -- ★★ the lent fold runs on any tree, each node's closure the walk's
  foldB : ∀ (v : MV (μt (TREE int))) n → FOutB v n
  foldB (mmu i (minl mone)) n =
    let o = normal-sound {σS []} (noS []) alg n nilA (env-mt (mpair (minl mone) e)) (m-inl m-unit)
    in foutB (r-bcata (b-inl (fm-gives b-one)) (go-on (Out.run o))) (Out.nio o) (tt , Out.pl o) (Out.r0 o) (nilCalls (Out.mt o))
  foldB (mmu i (minr (mpair l (mpair (mbase x) r)))) n =
    let rl = foldB l n
        rr = foldB r (FOutB.n′ rl)
        o  = normal-soundA (appsNT (nodeSymsT x) (FOutB.calls rl) (FOutB.calls rr)) alg (FOutB.n′ rr) consA
               (env-mt (mpair (minr (mpair l (mpair (mbase x) r))) e))
               (m-inr (m-pair (m-var (inj₂ (inj₁ (refl , kid (~-refl (FOutB.w rl))))))
                              (m-pair (m-var (inj₁ (0 , (int , x) , here refl , refl))) (m-var (inj₂ (inj₂ (refl , kid (~-refl (FOutB.w rr)))))))))
    in foutB (r-bcata (b-inr (fm-gives (b-pair (b-id (FOutB.run rl)) (go-on (fm-gives (b-pair b-b (go-on (fm-gives (b-id (FOutB.run rr)))))))))) (go-on (Out.run o)))
             (nio-++ (FOutB.t rl ++ FOutB.t rr) (Out.t o) (nio-++ (FOutB.t rl) (FOutB.t rr) (FOutB.nio rl) (FOutB.nio rr)) (Out.nio o))
             ((FOutB.pl rl , (tt , FOutB.pl rr)) , Out.pl o)
             (cong₂ _+_ (cong₂ _+_ (FOutB.r0 rl) (FOutB.r0 rr)) (Out.r0 o))
             (nodeCalls (FOutB.calls rl) (FOutB.calls rr) (Out.mt o))

  -- ★★ the lent site's run: the lent fold, then the root's closure called owned on the accumulator
  record SiteOutB (v : MV (μt (TREE int))) (a : MV L) (n : ℕ) : Set where
    constructor soutB
    field
      wo : WalkOut ds pa (borrows p) alg (mpair v e) mone a n
      wr : WalkS StepT (revIn v) (er a) (er (WalkOut.w wo))

  siteRunB : ∀ v a n → SiteOutB v a n
  siteRunB v a n =
    let r = foldB v n
        c = proj₁ (FOutB.calls r (~-refl (FOutB.w r)) a) (mpair v e) (FOutB.n′ r)
    in soutB (wout (r-∘ (r-⊗ (FOutB.run r) (go-on (fm-gives r-id))) (go-on (COut.run c)))
                   (nio-++ (FOutB.t r ++ []) (COut.t c) (nio-++ (FOutB.t r) [] (FOutB.nio r) refl) (COut.nio c))
                   ((FOutB.pl r , tt) , COut.pl c) (cong₂ _+_ (cong₂ _+_ (FOutB.r0 r) refl) (COut.r0 c)))
             (COut.q c)

------------------------------------------------------------------------
-- 6. ★ The chain's value: the words, right to left, reversed onto the accumulator's
------------------------------------------------------------------------

-- the step stands for the cell of the node's word and the accumulator
pushT-mt : ∀ {x : ⟦ int ⟧b} {a₀ : ⟦ L ⟧} {v′ : MV L} → StepT x a₀ v′ → elemsE (er v′) ≡ x ∷ elemsE a₀
pushT-mt {x} {a₀} (m-in (m-inr (m-pair (m-var p1) (m-var p3)))) = cong₂ _∷_ (hd p1) (tl p3)
  where
    hd : ∀ {d} → σAT₀ (nodeSymsT x) a₀ 1 (Bt int) d → d ≡ x
    hd (inj₁ (_ , _ , here refl , refl)) = refl
    hd (inj₁ (_ , _ , there () , _))
    hd (inj₂ (() , _))
    tl : ∀ {d} → σAT₀ (nodeSymsT x) a₀ 3 L d → elemsE d ≡ elemsE a₀
    tl (inj₁ (_ , _ , here () , _))
    tl (inj₁ (_ , _ , there () , _))
    tl (inj₂ (refl , acc)) = refl

-- ★★ the tree walk's chain: the tree's words, right to left, reversed onto the accumulator's
walk-pushT : ∀ {xs : List ⟦ int ⟧b} {a₀ w : ⟦ L ⟧} → WalkS StepT xs a₀ w → elemsE w ≡ revOnto xs (elemsE a₀)
walk-pushT = walk-cons pushT-mt
