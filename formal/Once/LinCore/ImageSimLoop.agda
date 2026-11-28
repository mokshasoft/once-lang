-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.ImageSimLoop — plan 0.157 D507: the image runs a list's fold
-- loop (`Image.loopᴵ`) as the late-free rule (`r-cata-late`) runs the fold.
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

open import Once.LinCore.Core fmt using (Defs; LF; LF∙; LTy; One; Tm; ε; _⊗t_; _⊕t_; μt; Kone; Kb; Idf; _⊕f_; _⊗f_)
open import Once.LinCore.Events fmt ans bw using (Outcome; Why; gives; stop; r-λ; r-α; r-inl; r-inr; r-Outμ)
open import Once.LinCore.Values fmt bw using (MV; mpair; minl; minr; mmu; mone; mbase; Trace; free)
open import Once.LinCore.Temps fmt ans bw using (k-free)
open import Once.LinCore.Code fmt bw using (Sh; _∣_; Stk; []ˢ; _∷ˢ_; Slots; []ᵉ; vw; see; Cfg; _∥_)
open import Once.LinCore.Image fmt bw using (Codeᴵ; compᴵ; _⨾_; end; case; loop; downᴵ; backᴵ; backKᴵ; baseᴵ; baseKᴵ; loopᴵ)
open import Once.LinCore.ImageRun fmt ans bw using (Ret; frm; _∷ⁱ_; xg;
  i-unpair; i-pair; i-swap; i-unit; i-prim; i-case₁; i-case₂; i-reti; i-xchg)
open import Once.LinCore.ImageSim fmt ans bw using (OutI; SimRI; PausedI; HaltIf; pre; preH; preL; preLH; leaf; then; doneO)

------------------------------------------------------------------------
-- 1. ★ THE ROUNDS, each its silent steps (the base's and the back's exits
-- included); the next round, or what follows the loop, given.
------------------------------------------------------------------------

module Rounds {Γ} (ds : Defs Γ) {b : Base} {E A : LTy} (alg : Tm Γ E (LF∙ (Kone ⊕f (Kb b ⊗f Idf)) A) A)
              {T : Sh} (ρ₀ : Ret (E ∷ [] ∣ A ∷ []) T) (es₀ : Slots (E ∷ [])) where
  private
    Fl = Kone ⊕f (Kb b ⊗f Idf)
    Ll = LF∙ Fl (μt Fl)
    -- the loops' frames: the round returns into the case that ends or repeats it
    ρd = case (baseᴵ ds alg) (loop (downᴵ {b}) ⨾ baseᴵ ds alg) ∷ⁱ ρ₀
    ρb = case end (loop (backᴵ ds alg) ⨾ end) ∷ⁱ ρ₀

  -- ★ a DOWN round at a cons node: the node takes the carried layer, the next state
  -- is its child and `inr (x , node)`
  downCons : ∀ {sh″ U″} {c″ : Codeᴵ sh″ U″} {r″ : Ret U″ T} {m″ n″ t j} {i} {x : ⟦ b ⟧b} {tl : MV (μt Fl)} {cr : MV Ll} {n}
           → OutI (loop (downᴵ {b}) ⨾ baseᴵ ds alg) ρ₀ (es₀ ∥ mpair tl (minr (mpair (mbase x) (mmu i cr))) ∷ˢ []ˢ) n t c″ r″ m″ n″ j
           → OutI (loop (downᴵ {b}) ⨾ baseᴵ ds alg) ρ₀ (es₀ ∥ mpair (mmu i (minr (mpair (mbase x) tl))) cr ∷ˢ []ˢ) n t c″ r″ m″ n″ (suc j)
  downCons s =
    preL (pre i-unpair (pre (i-xchg xg) (pre i-swap (pre i-case₂ (pre i-unpair (pre i-swap (pre i-pair (pre i-pair
      (pre (i-prim r-α) (pre i-unpair (pre i-swap (pre (i-prim r-inr) (pre i-swap (pre i-pair (pre (i-prim r-inr)
      (pre i-reti (pre i-case₂ s)))))))))))))))))

  -- ★ the DOWN loop's last round, at the base node: it takes the carried layer, the loop ends
  downNil : ∀ {sh″ U″} {c″ : Codeᴵ sh″ U″} {r″ : Ret U″ T} {m″ n″ t j} {i} {cr : MV Ll} {n}
          → OutI (baseᴵ ds alg) ρ₀ (es₀ ∥ mmu i cr ∷ˢ []ˢ) n t c″ r″ m″ n″ j
          → OutI (loop (downᴵ {b}) ⨾ baseᴵ ds alg) ρ₀ (es₀ ∥ mpair (mmu i (minl mone)) cr ∷ˢ []ˢ) n t c″ r″ m″ n″ (suc j)
  downNil s =
    preL (pre i-unpair (pre (i-xchg xg) (pre i-swap (pre i-case₁ (pre i-pair (pre (i-prim r-λ) (pre (i-prim r-inl)
      (pre i-reti (pre i-case₁ s)))))))))

  -- ★ the BACK loop's last round: the first node's carried layer `inl unit` ends it
  backExit : ∀ {a : MV A} {n} → OutI (loop (backᴵ ds alg) ⨾ end) ρ₀ (es₀ ∥ mpair a (minl mone) ∷ˢ []ˢ) n [] end ρ₀ (es₀ ∥ a ∷ˢ []ˢ) n 1
  backExit = preL (pre i-unpair (pre i-swap (pre i-case₁ (pre i-pair (pre (i-prim r-λ) (pre (i-prim r-inl)
               (pre i-reti (pre i-case₁ doneO))))))))

  -- ★ a BACK round at a cons carry `inr (x , node)`: the algebra on `inr (x , acc)` (its
  -- simulation given, the node under it), then the node opened — freed — and its layer
  -- carried on to the next round
  backCons : ∀ {sh″ U″} {c″ : Codeᴵ sh″ U″} {r″ : Ret U″ T} {m″ n″ t j j₁ t₂} {i} {x : ⟦ b ⟧b} {cr : MV Ll} {a w : MV A} {n n′}
           → OutI (compᴵ ds alg (backKᴵ ds)) ρb (es₀ ∥ minr (mpair (mbase x) a) ∷ˢ mmu i cr ∷ˢ []ˢ) n t₂ (backKᴵ ds) ρb (es₀ ∥ w ∷ˢ mmu i cr ∷ˢ []ˢ) n′ j₁
           → OutI (loop (backᴵ ds alg) ⨾ end) ρ₀ (es₀ ∥ mpair w cr ∷ˢ []ˢ) n′ t c″ r″ m″ n″ j
           → OutI (loop (backᴵ ds alg) ⨾ end) ρ₀ (es₀ ∥ mpair a (minr (mpair (mbase x) (mmu i cr))) ∷ˢ []ˢ) n (t₂ ++ ((free i ∷ []) ++ t)) c″ r″ m″ n″ (suc (j₁ + (0 + j)))
  backCons sa s =
    preL (pre i-unpair (pre i-swap (pre i-case₂ (pre i-unpair (pre i-swap (pre i-pair (pre i-pair (pre (i-prim r-α)
      (pre i-unpair (pre i-swap (pre (i-prim r-inr)
      (then sa (pre i-swap (then (leaf (i-prim r-Outμ) (k-free ∷ []))
        (pre i-swap (pre i-pair (pre (i-prim r-inr) (pre i-reti (pre i-case₂ s)))))))))))))))))))

  backConsH : ∀ (y : Why) {t₂ j₁} {i} {x : ⟦ b ⟧b} {cr : MV Ll} {a : MV A} {n}
            → Σ (PausedI (compᴵ ds alg (backKᴵ ds)) ρb (es₀ ∥ minr (mpair (mbase x) a) ∷ˢ mmu i cr ∷ˢ []ˢ) n t₂ j₁) (HaltIf y)
            → Σ (PausedI (loop (backᴵ ds alg) ⨾ end) ρ₀ (es₀ ∥ mpair a (minr (mpair (mbase x) (mmu i cr))) ∷ˢ []ˢ) n t₂ (suc j₁)) (HaltIf y)
  backConsH y sa =
    preLH y (preH y i-unpair (preH y i-swap (preH y i-case₂ (preH y i-unpair (preH y i-swap (preH y i-pair (preH y i-pair
      (preH y (i-prim r-α) (preH y i-unpair (preH y i-swap (preH y (i-prim r-inr) sa)))))))))))

  -- ★ after the DOWN loop: the base's algebra step on `inl unit` (its simulation given, the
  -- base node under it), the base node opened — freed — and the BACK loop entered
  baseStep : ∀ {sh″ U″} {c″ : Codeᴵ sh″ U″} {r″ : Ret U″ T} {m″ n″ t j j₁ t₂} {i} {cr : MV Ll} {w : MV A} {n n′}
           → OutI (compᴵ ds alg (baseKᴵ ds alg)) ρ₀ (es₀ ∥ minl mone ∷ˢ mmu i cr ∷ˢ []ˢ) n t₂ (baseKᴵ ds alg) ρ₀ (es₀ ∥ w ∷ˢ mmu i cr ∷ˢ []ˢ) n′ j₁
           → OutI (loop (backᴵ ds alg) ⨾ end) ρ₀ (es₀ ∥ mpair w cr ∷ˢ []ˢ) n′ t c″ r″ m″ n″ j
           → OutI (baseᴵ ds alg) ρ₀ (es₀ ∥ mmu i cr ∷ˢ []ˢ) n (t₂ ++ ((free i ∷ []) ++ t)) c″ r″ m″ n″ (j₁ + (0 + j))
  baseStep sa s =
    pre i-unit (pre (i-prim r-inl) (then sa (pre i-swap (then (leaf (i-prim r-Outμ) (k-free ∷ [])) (pre i-swap (pre i-pair s))))))

  baseStepH : ∀ (y : Why) {t₂ j₁} {i} {cr : MV Ll} {n}
            → Σ (PausedI (compᴵ ds alg (baseKᴵ ds alg)) ρ₀ (es₀ ∥ minl mone ∷ˢ mmu i cr ∷ˢ []ˢ) n t₂ j₁) (HaltIf y)
            → Σ (PausedI (baseᴵ ds alg) ρ₀ (es₀ ∥ mmu i cr ∷ˢ []ˢ) n t₂ j₁) (HaltIf y)
  baseStepH y sa = preH y i-unit (preH y (i-prim r-inl) sa)
