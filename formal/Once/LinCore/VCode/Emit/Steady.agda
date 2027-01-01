-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.Steady — plan 0.159 step 4a (3b) (x86-32's tree walks): ★ THE STEPS OF A CHAIN THAT MOVE THE
-- FRAMES. A call, an entry, a return, a push, a pop change which frame is the current one; every other instruction keeps it.
-- `shifts` counts them in a chain; it is at most the chain's control steps, so a straight run's has none (`straight-steady`).
-- A jump's and a branch's chain takes a control step and moves no frame (`Turn`), put together of pieces that move none (`Still`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; z≤n; s≤s)
open import Data.Nat.Properties using (+-assoc; +-mono-≤; n≤0⇒n≡0; ≤-trans; m≤n+m)
open import Data.Bool.Base using (false)
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open import Once.Adequacy.FlatEvents using (module FlatEventTrace)

module Once.LinCore.VCode.Emit.Steady {FS : FrameSemantics} where

open FlatStepsAPI {FS} using (FlatSteps; FlatSteps-++; []; _∷_)
open FlatEventTrace {FS} using (ctrl-of; chain-ctrls; chain-ctrls-++)
open FlatMachine {FS} using (FlatState; module FlatState; flat-exec-instr; fetch)
open FlatState using (floc; fpc)
open LocState using (halted)

shift-of : AbstractInstr → ℕ
shift-of (instr-ctrl (c-label _))           = 0
shift-of (instr-ctrl (c-jmp _))             = 0
shift-of (instr-ctrl (c-branch-tag-zero _)) = 0
shift-of (instr-ctrl (c-branch-reg _ _ _))  = 0
{-# CATCHALL #-}
shift-of (instr-ctrl _)                     = 1
{-# CATCHALL #-}
shift-of _                                  = 0

shifts : ∀ {prog k fs fs′} → FlatSteps prog k fs fs′ → ℕ
shifts []                   = 0
shifts (_∷_ {i = i} _ rest) = shift-of i + shifts rest

shifts-++ : ∀ {prog k₁ k₂ fs₁ fs₂ fs₃} (xs : FlatSteps prog k₁ fs₁ fs₂) (ys : FlatSteps prog k₂ fs₂ fs₃)
          → shifts (FlatSteps-++ xs ys) ≡ shifts xs + shifts ys
shifts-++ []                   ys = refl
shifts-++ (_∷_ {i = i} _ xs) ys =
  trans (cong (shift-of i +_) (shifts-++ xs ys)) (sym (+-assoc (shift-of i) (shifts xs) (shifts ys)))

-- two that move none, one after the other
steady-++ : ∀ {prog k₁ k₂ fs₁ fs₂ fs₃} (xs : FlatSteps prog k₁ fs₁ fs₂) (ys : FlatSteps prog k₂ fs₂ fs₃)
          → shifts xs ≡ 0 → shifts ys ≡ 0 → shifts (FlatSteps-++ xs ys) ≡ 0
steady-++ xs ys p q = trans (shifts-++ xs ys) (cong₂ _+_ p q)

shift-≤ : ∀ i → shift-of i ≤ ctrl-of i
shift-≤ (instr-load _ _)                     = z≤n
shift-≤ (instr-store _ _)                    = z≤n
shift-≤ instr-call-closure                   = z≤n
shift-≤ (instr-sigop _)                      = z≤n
shift-≤ instr-save-closure-reg               = z≤n
shift-≤ (instr-alloc-heap _ _)               = z≤n
shift-≤ (instr-reg-op _)                     = z≤n
shift-≤ (instr-free-heap _)                  = z≤n
shift-≤ (instr-free-chain _ _ _)             = z≤n
shift-≤ (instr-room _)                       = z≤n
shift-≤ (instr-list _)                       = z≤n
shift-≤ (instr-ctrl (c-label _))             = z≤n
shift-≤ (instr-ctrl (c-jmp _))               = z≤n
shift-≤ (instr-ctrl (c-branch-tag-zero _))   = z≤n
shift-≤ (instr-ctrl (c-branch-reg _ _ _))    = z≤n
shift-≤ (instr-ctrl (c-entry _ _))           = s≤s z≤n
shift-≤ (instr-ctrl (c-start _ _))           = s≤s z≤n
shift-≤ (instr-ctrl c-leave)                 = s≤s z≤n
shift-≤ (instr-ctrl (c-call-fn _))           = s≤s z≤n
shift-≤ (instr-ctrl (c-ret _))               = s≤s z≤n
shift-≤ (instr-ctrl (c-push _))              = s≤s z≤n
shift-≤ (instr-ctrl (c-pop _))               = s≤s z≤n
shift-≤ (instr-ctrl (c-push-at _ _))         = s≤s z≤n
shift-≤ (instr-ctrl (c-keep _))              = s≤s z≤n
shift-≤ (instr-ctrl (c-call-top _))          = s≤s z≤n

shifts-≤ : ∀ {prog k fs fs′} (ch : FlatSteps prog k fs fs′) → shifts ch ≤ chain-ctrls ch
shifts-≤ []                   = z≤n
shifts-≤ (_∷_ {i = i} _ rest) = +-mono-≤ (shift-≤ i) (shifts-≤ rest)

-- ★ a run with no control step moves none
straight-steady : ∀ {prog k fs fs′} (ch : FlatSteps prog k fs fs′) → chain-ctrls ch ≡ 0 → shifts ch ≡ 0
straight-steady ch z = n≤0⇒n≡0 (subst (shifts ch ≤_) z (shifts-≤ ch))

-- ★ a chain that moves no frame
Still : AbstractTrace → ℕ → FlatState → FlatState → Set
Still prog n a b = Σ (FlatSteps prog n a b) λ ch → shifts ch ≡ 0

still-++ : ∀ {prog n m a b c} → Still prog n a b → Still prog m b c → Still prog (n + m) a c
still-++ (xs , p) (ys , q) = FlatSteps-++ xs ys , steady-++ xs ys p q

-- one step, its end given
still-step : ∀ {prog a b i} → halted (floc a) ≡ false → fetch prog (fpc a) ≡ just i → shift-of i ≡ 0
           → flat-exec-instr i prog a ≡ b → Still prog 1 a b
still-step h f z refl = (h , f) ∷ [] , trans (cong (_+ 0) z) refl

-- ★ … that takes a control step (a jump's, a branch's)
Turn : ∀ {prog n a b} → FlatSteps prog n a b → Set
Turn ch = (1 ≤ chain-ctrls ch) × (shifts ch ≡ 0)

turn-++ : ∀ {prog n m a b c} (s : Still prog n a b) {ys : FlatSteps prog m b c} → Turn ys → Turn (FlatSteps-++ (proj₁ s) ys)
turn-++ (xs , p) {ys} (le , q) =
  subst (1 ≤_) (sym (chain-ctrls-++ xs ys)) (≤-trans le (m≤n+m (chain-ctrls ys) (chain-ctrls xs))) , steady-++ xs ys p q
