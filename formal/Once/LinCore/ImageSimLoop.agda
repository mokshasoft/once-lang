-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.ImageSimLoop — plan 0.157 D507: the image runs a list's fold
-- loop (`Image.loopᴵ`) as the late-free rule (`r-cata late`) runs the fold.
-- DOWN, each round rewires a node (`xchg`) and steps on; BACK, each round is
-- the node's algebra step and its free. Split from `ImageSimRun` (the module
-- time cap): the algebra's runs come in simulated (`ImageSimRun`'s `simI`),
-- here they are only composed.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_; _≤_; z≤n)
open import Data.List using (List; []; _∷_; _++_)
open import Data.List.Relation.Unary.All using ([]; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Relation.Binary.PropositionalEquality using (sym; cong)
open import Data.Nat.Properties using (≤-trans; +-identityʳ)
open import Data.List.Properties using (++-identityʳ)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Data.Unit using (tt)
open import Data.Product using (_×_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Flat using (Base; ⟦_⟧b)

module Once.LinCore.ImageSimLoop
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core fmt using (Defs; LF; LoopL; l-list; l-nat; LF∙; LTy; One; Tm; ε; _⊗t_; _⊕t_; μt; Kone; Kb; Idf; _⊕f_; _⊗f_)
open import Once.LinCore.Events fmt ans bw using (Outcome; Why; lateFree; gives; stop; halted; exhausted; r-λ; r-α; r-inl; r-inr; r-Outμ)
open import Once.LinCore.Values fmt bw using (MV; mpair; minl; minr; mmu; mone; mbase; Trace; free)
open import Once.LinCore.Temps fmt ans bw using (k-free)
open import Once.LinCore.Code fmt bw using (Sh; _∣_; Stk; []ˢ; _∷ˢ_; Slots; []ᵉ; vw; see; Cfg; _∥_)
open import Once.LinCore.Image fmt bw using (Codeᴵ; compᴵ; _⨾_; end; case; loop; downᴵ; backᴵ; backKᴵ; baseᴵ; baseKᴵ; loopᴵ)
open import Once.LinCore.ImageRun fmt ans bw using (Ret; frm; _∷ⁱ_; xg;
  i-unpair; i-pair; i-swap; i-unit; i-prim; i-case₁; i-case₂; i-reti; i-xchg)
open import Once.LinCore.ImageSim fmt ans bw using (OutI; SimRI; PausedI; paused; HaltIf; pre; preH; preR; preL; preLH; preLR; leaf; then; thenR; doneO; wkO)

------------------------------------------------------------------------
-- 0. WHAT A SIMULATION STARTS FROM (moved here from `ImageSimRun`, which uses it)
------------------------------------------------------------------------

-- what a simulation starts from, beside the run: the environment (its view the run's), the
-- stack under the operand, the code after, the returns. One argument: the termination
-- checker compares every argument of every call, and these nine, passed on in ever other
-- combinations, made its call graph the module's cost (72 s of 137).
record Ctx {E : LTy} (e : MV E) (B : LTy) : Set where
  constructor ctx
  field
    {Es S} : List LTy
    {Tr U} : Sh
    es : Slots (E ∷ Es)
    eq : see es ≡ e
    os : Stk S
    k  : Codeᴵ (E ∷ Es ∣ B ∷ S) U
    ρ  : Ret U Tr

-- a simulation from a context, of a code over the code after
SimK : ∀ {E A B} {e : MV E} → Outcome B → (∀ {Es S U} → Codeᴵ (E ∷ Es ∣ B ∷ S) U → Codeᴵ (E ∷ Es ∣ A ∷ S) U)
     → MV A → ℕ → Trace → ℕ → Ctx e B → Set
SimK o c v n t j κ = SimRI o (c (Ctx.k κ)) (Ctx.ρ κ) (Ctx.es κ ∥ v ∷ˢ Ctx.os κ) n t (Ctx.k κ) (Ctx.ρ κ) (Ctx.es κ) (Ctx.os κ) j

-- fewer loop entries claimed, for either outcome
wkR : ∀ {T sh U Es B S V} (o : Outcome B) {c : Codeᴵ sh U} {r : Ret U T} {m n t} {k : Codeᴵ (Es ∣ B ∷ S) V} {ρ : Ret V T} {es os j}
    → SimRI o c r m n t k ρ es os j → SimRI o c r m n t k ρ es os 0
wkR (gives _ _) s = wkO z≤n s
wkR (stop halted) (paused c′ r′ m′ n′ ts mt t₀ st w p cl l lp , (hc , ht)) = paused c′ r′ m′ n′ ts mt t₀ st w p cl l z≤n , (hc , ht)
wkR (stop exhausted) (paused c′ r′ m′ n′ ts mt t₀ st w p cl l lp , ht) = paused c′ r′ m′ n′ ts mt t₀ st w p cl l z≤n , ht

-- the same trace, written differently
simT : ∀ {T sh U Es B S V} {o : Outcome B} {c : Codeᴵ sh U} {r : Ret U T} {m n t t′} {k : Codeᴵ (Es ∣ B ∷ S) V} {ρ : Ret V T} {es os j}
     → t ≡ t′ → SimRI o c r m n t k ρ es os j → SimRI o c r m n t′ k ρ es os j
simT refl s = s

-- the same loop entries, written differently
simJ : ∀ {T sh U Es B S V} (o : Outcome B) {c : Codeᴵ sh U} {r : Ret U T} {m n t} {k : Codeᴵ (Es ∣ B ∷ S) V} {ρ : Ret V T} {es os j j′}
     → j ≡ j′ → SimRI o c r m n t k ρ es os j → SimRI o c r m n t k ρ es os j′
simJ o refl s = s

-- fewer loop entries claimed
wkS : ∀ {T sh U Es B S V} (o : Outcome B) {c : Codeᴵ sh U} {r : Ret U T} {m n t} {k : Codeᴵ (Es ∣ B ∷ S) V} {ρ : Ret V T} {es os j j′}
    → j′ ≤ j → SimRI o c r m n t k ρ es os j → SimRI o c r m n t k ρ es os j′
wkS (gives _ _) le s = wkO le s
wkS (stop halted) le (paused c′ r′ m′ n′ ts mt t₀ st w p cl l lp , h) = paused c′ r′ m′ n′ ts mt t₀ st w p cl l (≤-trans le lp) , h
wkS (stop exhausted) le (paused c′ r′ m′ n′ ts mt t₀ st w p cl l lp , h) = paused c′ r′ m′ n′ ts mt t₀ st w p cl l (≤-trans le lp) , h

------------------------------------------------------------------------
-- 1. ★ THE ROUNDS, each its silent steps (the base's and the back's exits
-- included); the next round, or what follows the loop, given — for either
-- outcome of what follows.
------------------------------------------------------------------------

module Rounds {Γ} (ds : Defs Γ) {G : LF} (l : LoopL (Kone ⊕f G)) {E A : LTy} (alg : Tm Γ E (LF∙ (Kone ⊕f G) A) A)
              {T : Sh} (ρ₀ : Ret (E ∷ [] ∣ A ∷ []) T) (es₀ : Slots (E ∷ [])) where
  Fl = Kone ⊕f G
  Ll = LF∙ Fl (μt Fl)
  -- the back loop's frame: its round returns into the case that ends or repeats it
  ρb = case end (loop (backᴵ l ds alg) ⨾ end) ∷ⁱ ρ₀

  -- ★ the DOWN loop's last round, at the base node: it takes the carried layer, the loop ends
  downNil : ∀ (of : Outcome A) {t j} {i} {cr : MV Ll} {n}
          → SimRI of (baseᴵ l ds alg) ρ₀ (es₀ ∥ mmu i cr ∷ˢ []ˢ) n t end ρ₀ es₀ []ˢ j
          → SimRI of (loop (downᴵ l) ⨾ baseᴵ l ds alg) ρ₀ (es₀ ∥ mpair (mmu i (minl mone)) cr ∷ˢ []ˢ) n t end ρ₀ es₀ []ˢ (suc j)
  downNil of s =
    preLR of (preR of i-unpair (preR of (i-xchg xg) (preR of i-swap (preR of i-case₁ (preR of i-pair (preR of (i-prim r-λ)
      (preR of (i-prim r-inl) (preR of i-reti (preR of i-case₁ s)))))))))

  -- ★ the BACK loop's last round: the first node's carried layer `inl unit` ends it
  backExit : ∀ {a : MV A} {n} → OutI (loop (backᴵ l ds alg) ⨾ end) ρ₀ (es₀ ∥ mpair a (minl mone) ∷ˢ []ˢ) n [] end ρ₀ (es₀ ∥ a ∷ˢ []ˢ) n 1
  backExit = preL (pre i-unpair (pre i-swap (pre i-case₁ (pre i-pair (pre (i-prim r-λ) (pre (i-prim r-inl)
               (pre i-reti (pre i-case₁ doneO))))))))

  -- ★ after the DOWN loop: the base's algebra step on `inl unit` (its simulation given, the
  -- base node under it), the base node opened — freed — and the BACK loop entered
  baseStep : ∀ (of : Outcome A) {t j j₁ t₂} {i} {cr : MV Ll} {w : MV A} {n n′}
           → OutI (compᴵ ds alg (baseKᴵ l ds alg)) ρ₀ (es₀ ∥ minl mone ∷ˢ mmu i cr ∷ˢ []ˢ) n t₂ (baseKᴵ l ds alg) ρ₀ (es₀ ∥ w ∷ˢ mmu i cr ∷ˢ []ˢ) n′ j₁
           → SimRI of (loop (backᴵ l ds alg) ⨾ end) ρ₀ (es₀ ∥ mpair w cr ∷ˢ []ˢ) n′ t end ρ₀ es₀ []ˢ j
           → SimRI of (baseᴵ l ds alg) ρ₀ (es₀ ∥ mmu i cr ∷ˢ []ˢ) n (t₂ ++ ((free i ∷ []) ++ t)) end ρ₀ es₀ []ˢ (j₁ + (0 + j))
  baseStep of sa s =
    preR of i-unit (preR of (i-prim r-inl) (thenR of sa (preR of i-swap (thenR of (leaf (i-prim r-Outμ) (k-free ∷ [])) (preR of i-swap (preR of i-pair s))))))

  baseStepH : ∀ (y : Why) {t₂ j₁} {i} {cr : MV Ll} {n}
            → Σ (PausedI (compᴵ ds alg (baseKᴵ l ds alg)) ρ₀ (es₀ ∥ minl mone ∷ˢ mmu i cr ∷ˢ []ˢ) n t₂ j₁) (HaltIf y)
            → Σ (PausedI (baseᴵ l ds alg) ρ₀ (es₀ ∥ mmu i cr ∷ˢ []ˢ) n t₂ j₁) (HaltIf y)
  baseStepH y sa = preH y i-unit (preH y (i-prim r-inl) sa)

  ------------------------------------------------------------------------
  -- 2. ★ WHAT FOLLOWS A NODE'S FOLD (D507): the loop runs a node's whole fold
  -- from the DOWN state (the node, a carried layer `cr`) to the BACK state (its
  -- result, the same `cr`); what follows is the BACK loop from there — or, if
  -- the fold stopped, nothing (the run stopped there too).
  ------------------------------------------------------------------------

  BackK : (of : Outcome A) → MV Ll → Outcome A → Trace → ℕ → Set
  BackK of cr (gives w n′) t j = SimRI of (loop (backᴵ l ds alg) ⨾ end) ρ₀ (es₀ ∥ mpair w cr ∷ˢ []ˢ) n′ t end ρ₀ es₀ []ˢ j
  BackK of cr (stop y)     t j = (of ≡ stop y) × ((t ≡ []) × (j ≡ 0))

  -- the first node's carried layer `inl unit`: the BACK loop's exit
  exitJ : Outcome A → ℕ
  exitJ (gives _ _) = 1
  exitJ (stop _)    = 0

  exitK : ∀ o → BackK o (minl mone) o [] (exitJ o)
  exitK (gives _ _) = backExit
  exitK (stop _)    = refl , (refl , refl)

  -- ★ the base node: its layer `inl unit` taken, its algebra step (its
  -- simulation given), its free, the BACK loop entered
  nilL : ∀ (of o : Outcome A) {t₂ t j j₁} {i} {cr : MV Ll} {n}
       → SimRI o (compᴵ ds alg (baseKᴵ l ds alg)) ρ₀ (es₀ ∥ minl mone ∷ˢ mmu i cr ∷ˢ []ˢ) n t₂ (baseKᴵ l ds alg) ρ₀ es₀ (mmu i cr ∷ˢ []ˢ) j₁
       → BackK of cr o t j
       → SimRI of (loop (downᴵ l) ⨾ baseᴵ l ds alg) ρ₀ (es₀ ∥ mpair (mmu i (minl mone)) cr ∷ˢ []ˢ) n (t₂ ++ (lateFree i o ++ t)) end ρ₀ es₀ []ˢ (suc (j₁ + j))
  nilL of (gives _ _) sa s = downNil of (baseStep of sa s)
  nilL .(stop y) (stop y) {t₂} {j₁ = j₁} sa (refl , (refl , refl)) =
    simT {o = stop y} {k = end} {ρ = ρ₀} {es = es₀} {os = []ˢ} (sym (++-identityʳ t₂))
      (simJ (stop y) {k = end} {ρ = ρ₀} {es = es₀} {os = []ˢ} (sym (cong suc (+-identityʳ j₁))) (downNil (stop y) (baseStepH y sa)))

------------------------------------------------------------------------
-- 3. ★ A LAYER'S OWN ROUNDS (D511): the cons rounds, by the layer's `inr`
-- branches (`Image.downInrᴵ`, `backInrᴵ`). A LIST: the node's layer `inr (x , next)`.
------------------------------------------------------------------------

module ListRounds {Γ} (ds : Defs Γ) {b : Base} {E A : LTy} (alg : Tm Γ E (LF∙ (Kone ⊕f (Kb b ⊗f Idf)) A) A)
                  {T : Sh} (ρ₀ : Ret (E ∷ [] ∣ A ∷ []) T) (es₀ : Slots (E ∷ [])) where
  open Rounds ds l-list alg ρ₀ es₀

  -- ★ a DOWN round at a cons node: the node takes the carried layer, the next state
  -- is its child and `inr (x , node)`
  downCons : ∀ (of : Outcome A) {t j} {i} {x : ⟦ b ⟧b} {tl : MV (μt Fl)} {cr : MV Ll} {n}
           → SimRI of (loop (downᴵ l-list) ⨾ baseᴵ l-list ds alg) ρ₀ (es₀ ∥ mpair tl (minr (mpair (mbase x) (mmu i cr))) ∷ˢ []ˢ) n t end ρ₀ es₀ []ˢ j
           → SimRI of (loop (downᴵ l-list) ⨾ baseᴵ l-list ds alg) ρ₀ (es₀ ∥ mpair (mmu i (minr (mpair (mbase x) tl))) cr ∷ˢ []ˢ) n t end ρ₀ es₀ []ˢ (suc j)
  downCons of s =
    preLR of (preR of i-unpair (preR of (i-xchg xg) (preR of i-swap (preR of i-case₂ (preR of i-unpair (preR of i-swap (preR of i-pair
      (preR of i-pair (preR of (i-prim r-α) (preR of i-unpair (preR of i-swap (preR of (i-prim r-inr) (preR of i-swap (preR of i-pair
      (preR of (i-prim r-inr) (preR of i-reti (preR of i-case₂ s)))))))))))))))))

  -- ★ a BACK round at a cons carry `inr (x , node)`: the algebra on `inr (x , acc)` (its
  -- simulation given, the node under it), then the node opened — freed — and its layer
  -- carried on to the next round
  backCons : ∀ (of : Outcome A) {t j j₁ t₂} {i} {x : ⟦ b ⟧b} {cr : MV Ll} {a w : MV A} {n n′}
           → OutI (compᴵ ds alg (backKᴵ {G = Kb b ⊗f Idf} ds)) ρb (es₀ ∥ minr (mpair (mbase x) a) ∷ˢ mmu i cr ∷ˢ []ˢ) n t₂ (backKᴵ {G = Kb b ⊗f Idf} ds) ρb (es₀ ∥ w ∷ˢ mmu i cr ∷ˢ []ˢ) n′ j₁
           → SimRI of (loop (backᴵ l-list ds alg) ⨾ end) ρ₀ (es₀ ∥ mpair w cr ∷ˢ []ˢ) n′ t end ρ₀ es₀ []ˢ j
           → SimRI of (loop (backᴵ l-list ds alg) ⨾ end) ρ₀ (es₀ ∥ mpair a (minr (mpair (mbase x) (mmu i cr))) ∷ˢ []ˢ) n (t₂ ++ ((free i ∷ []) ++ t)) end ρ₀ es₀ []ˢ (suc (j₁ + (0 + j)))
  backCons of sa s =
    preLR of (preR of i-unpair (preR of i-swap (preR of i-case₂ (preR of i-unpair (preR of i-swap (preR of i-pair (preR of i-pair
      (preR of (i-prim r-α) (preR of i-unpair (preR of i-swap (preR of (i-prim r-inr)
      (thenR of sa (preR of i-swap (thenR of (leaf (i-prim r-Outμ) (k-free ∷ []))
        (preR of i-swap (preR of i-pair (preR of (i-prim r-inr) (preR of i-reti (preR of i-case₂ s)))))))))))))))))))

  backConsH : ∀ (y : Why) {t₂ j₁} {i} {x : ⟦ b ⟧b} {cr : MV Ll} {a : MV A} {n}
            → Σ (PausedI (compᴵ ds alg (backKᴵ {G = Kb b ⊗f Idf} ds)) ρb (es₀ ∥ minr (mpair (mbase x) a) ∷ˢ mmu i cr ∷ˢ []ˢ) n t₂ j₁) (HaltIf y)
            → Σ (PausedI (loop (backᴵ l-list ds alg) ⨾ end) ρ₀ (es₀ ∥ mpair a (minr (mpair (mbase x) (mmu i cr))) ∷ˢ []ˢ) n t₂ (suc j₁)) (HaltIf y)
  backConsH y sa =
    preLH y (preH y i-unpair (preH y i-swap (preH y i-case₂ (preH y i-unpair (preH y i-swap (preH y i-pair (preH y i-pair
      (preH y (i-prim r-α) (preH y i-unpair (preH y i-swap (preH y (i-prim r-inr) sa)))))))))))

  -- ★ a node's algebra step on the way BACK (its simulation given), then its
  -- free: what follows the child's fold
  backL : ∀ (of o : Outcome A) {t₂ t j j₁} {i} {x : ⟦ b ⟧b} {cr : MV Ll} {a : MV A} {n}
        → SimRI o (compᴵ ds alg (backKᴵ {G = Kb b ⊗f Idf} ds)) ρb (es₀ ∥ minr (mpair (mbase x) a) ∷ˢ mmu i cr ∷ˢ []ˢ) n t₂ (backKᴵ {G = Kb b ⊗f Idf} ds) ρb es₀ (mmu i cr ∷ˢ []ˢ) j₁
        → BackK of cr o t j
        → BackK of (minr (mpair (mbase x) (mmu i cr))) (gives a n) (t₂ ++ (lateFree i o ++ t)) (suc (j₁ + j))
  backL of (gives _ _) sa s = backCons of sa s
  backL .(stop y) (stop y) {t₂} {j₁ = j₁} sa (refl , (refl , refl)) =
    simT {o = stop y} {k = end} {ρ = ρ₀} {es = es₀} {os = []ˢ} (sym (++-identityʳ t₂))
      (simJ (stop y) {k = end} {ρ = ρ₀} {es = es₀} {os = []ˢ} (sym (cong suc (+-identityʳ j₁))) (backConsH y sa))


------------------------------------------------------------------------
-- A COUNTER: the node's layer `inr next`, its carried layer `inr node`.
------------------------------------------------------------------------

module NatRounds {Γ} (ds : Defs Γ) {E A : LTy} (alg : Tm Γ E (LF∙ (Kone ⊕f Idf) A) A)
                 {T : Sh} (ρ₀ : Ret (E ∷ [] ∣ A ∷ []) T) (es₀ : Slots (E ∷ [])) where
  open Rounds ds l-nat alg ρ₀ es₀

  -- ★ a DOWN round at a successor node: the node takes the carried layer, the next state
  -- is its child and `inr node`
  downCons : ∀ (of : Outcome A) {t j} {i} {tl : MV (μt Fl)} {cr : MV Ll} {n}
           → SimRI of (loop (downᴵ l-nat) ⨾ baseᴵ l-nat ds alg) ρ₀ (es₀ ∥ mpair tl (minr (mmu i cr)) ∷ˢ []ˢ) n t end ρ₀ es₀ []ˢ j
           → SimRI of (loop (downᴵ l-nat) ⨾ baseᴵ l-nat ds alg) ρ₀ (es₀ ∥ mpair (mmu i (minr tl)) cr ∷ˢ []ˢ) n t end ρ₀ es₀ []ˢ (suc j)
  downCons of s =
    preLR of (preR of i-unpair (preR of (i-xchg xg) (preR of i-swap (preR of i-case₂ (preR of i-swap (preR of (i-prim r-inr)
      (preR of i-swap (preR of i-pair (preR of (i-prim r-inr) (preR of i-reti (preR of i-case₂ s)))))))))))

  -- ★ a BACK round at a carry `inr node`: the algebra on `inr acc` (its simulation given,
  -- the node under it), then the node opened — freed — and its layer carried on
  backCons : ∀ (of : Outcome A) {t j j₁ t₂} {i} {cr : MV Ll} {a w : MV A} {n n′}
           → OutI (compᴵ ds alg (backKᴵ {G = Idf} ds)) ρb (es₀ ∥ minr a ∷ˢ mmu i cr ∷ˢ []ˢ) n t₂ (backKᴵ {G = Idf} ds) ρb (es₀ ∥ w ∷ˢ mmu i cr ∷ˢ []ˢ) n′ j₁
           → SimRI of (loop (backᴵ l-nat ds alg) ⨾ end) ρ₀ (es₀ ∥ mpair w cr ∷ˢ []ˢ) n′ t end ρ₀ es₀ []ˢ j
           → SimRI of (loop (backᴵ l-nat ds alg) ⨾ end) ρ₀ (es₀ ∥ mpair a (minr (mmu i cr)) ∷ˢ []ˢ) n (t₂ ++ ((free i ∷ []) ++ t)) end ρ₀ es₀ []ˢ (suc (j₁ + (0 + j)))
  backCons of sa s =
    preLR of (preR of i-unpair (preR of i-swap (preR of i-case₂ (preR of i-swap (preR of (i-prim r-inr)
      (thenR of sa (preR of i-swap (thenR of (leaf (i-prim r-Outμ) (k-free ∷ []))
        (preR of i-swap (preR of i-pair (preR of (i-prim r-inr) (preR of i-reti (preR of i-case₂ s)))))))))))))

  backConsH : ∀ (y : Why) {t₂ j₁} {i} {cr : MV Ll} {a : MV A} {n}
            → Σ (PausedI (compᴵ ds alg (backKᴵ {G = Idf} ds)) ρb (es₀ ∥ minr a ∷ˢ mmu i cr ∷ˢ []ˢ) n t₂ j₁) (HaltIf y)
            → Σ (PausedI (loop (backᴵ l-nat ds alg) ⨾ end) ρ₀ (es₀ ∥ mpair a (minr (mmu i cr)) ∷ˢ []ˢ) n t₂ (suc j₁)) (HaltIf y)
  backConsH y sa =
    preLH y (preH y i-unpair (preH y i-swap (preH y i-case₂ (preH y i-swap (preH y (i-prim r-inr) sa)))))

  -- ★ a node's algebra step on the way BACK (its simulation given), then its free
  backL : ∀ (of o : Outcome A) {t₂ t j j₁} {i} {cr : MV Ll} {a : MV A} {n}
        → SimRI o (compᴵ ds alg (backKᴵ {G = Idf} ds)) ρb (es₀ ∥ minr a ∷ˢ mmu i cr ∷ˢ []ˢ) n t₂ (backKᴵ {G = Idf} ds) ρb es₀ (mmu i cr ∷ˢ []ˢ) j₁
        → BackK of cr o t j
        → BackK of (minr (mmu i cr)) (gives a n) (t₂ ++ (lateFree i o ++ t)) (suc (j₁ + j))
  backL of (gives _ _) sa s = backCons of sa s
  backL .(stop y) (stop y) {t₂} {j₁ = j₁} sa (refl , (refl , refl)) =
    simT {o = stop y} {k = end} {ρ = ρ₀} {es = es₀} {os = []ˢ} (sym (++-identityʳ t₂))
      (simJ (stop y) {k = end} {ρ = ρ₀} {es = es₀} {os = []ˢ} (sym (cong suc (+-identityʳ j₁))) (backConsH y sa))
