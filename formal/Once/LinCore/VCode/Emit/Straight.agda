-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.Straight (was `EmitFlat`, T4b) — plan 0.159 R4 (g) (D544): ★ A STRAIGHT-LINE
-- STRETCH OF THE IMAGE RUNS AS ITS INSTRUCTIONS SAY.
--
-- The emission writes each straight-line VCode instruction as a list of
-- flat instructions (`VCode.Compile.Emit.InFun.insC`). Where such a list lies in the
-- image at the pc (`At image pc t`) and each of its instructions steps as
-- `flat-step-straight` and is no control step (`Straight`), the flat machine
-- runs it: `runS t` (each instruction in turn, stopping at a halt — a fault
-- halts) is reached by a `FlatSteps` chain with no control steps. R4's step
-- for such an instruction is then about `runS` alone.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Data.Nat.Properties using (+-suc; +-identityʳ; +-assoc)
open import Data.Bool using (true; false; if_then_else_)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (Σ; _,_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (AbstractTrace; AbstractInstr; LocState)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open import Once.Adequacy.FlatEvents using (module FlatEventTrace)

module Once.LinCore.VCode.Emit.Straight {FS : FrameSemantics} where

open FlatMachine {FS} using (FlatState; module FlatState; fetch; flat-exec-instr; flat-step-straight; straight-at; gate-ok)
open FlatState using (floc; falloc; fpc)
open FlatStepsAPI {FS} using (FlatSteps)
open FlatEventTrace {FS} using (chain-ctrls; ctrl-of; chain-ctrls-subst-start)

-- the list `t` lies in the image from `pc`
At : AbstractTrace → ℕ → AbstractTrace → Set
At image pc t = ∀ j i → fetch t j ≡ just i → fetch image (pc + j) ≡ just i

-- its parts
fetch-++ˡ : ∀ (t₁ t₂ : AbstractTrace) j i → fetch t₁ j ≡ just i → fetch (t₁ ++ t₂) j ≡ just i
fetch-++ˡ (x ∷ t₁) t₂ zero    i e = e
fetch-++ˡ (x ∷ t₁) t₂ (suc j) i e = fetch-++ˡ t₁ t₂ j i e

fetch-++ʳ : ∀ (t₁ t₂ : AbstractTrace) j i → fetch t₂ j ≡ just i → fetch (t₁ ++ t₂) (length t₁ + j) ≡ just i
fetch-++ʳ []       t₂ j i e = e
fetch-++ʳ (x ∷ t₁) t₂ j i e = fetch-++ʳ t₁ t₂ j i e

At-++ˡ : ∀ image pc t₁ t₂ → At image pc (t₁ ++ t₂) → At image pc t₁
At-++ˡ image pc t₁ t₂ a j i e = a j i (fetch-++ˡ t₁ t₂ j i e)

At-++ʳ : ∀ image pc t₁ t₂ → At image pc (t₁ ++ t₂) → At image (pc + length t₁) t₂
At-++ʳ image pc t₁ t₂ a j i e =
  subst (λ p → fetch image p ≡ just i) (sym (+-assoc pc (length t₁) j)) (a (length t₁ + j) i (fetch-++ʳ t₁ t₂ j i e))

-- the tail of a list at the next pc
At-∷ : ∀ image pc x t → At image pc (x ∷ t) → At image (suc pc) t
At-∷ image pc x t a j i e = subst (λ p → fetch image p ≡ just i) (+-suc pc j) (a (suc j) i e)

-- ★ an instruction the flat machine steps as a straight one, and no control step
record Straight (i : AbstractInstr) : Set where
  field
    s-exec : ∀ prog fs → flat-exec-instr i prog fs ≡ flat-step-straight i fs
    s-ctrl : ctrl-of i ≡ 0

-- ★ a list of instructions run in turn, stopping at a halt
runS : AbstractTrace → FlatState → FlatState
runS []      fs = fs
runS (i ∷ t) fs = if LocState.halted (floc fs) then fs else runS t (flat-step-straight i fs)

-- a straight step that did not halt moved the pc by one
pc-step : ∀ i fs → LocState.halted (floc (flat-step-straight i fs)) ≡ false → fpc (flat-step-straight i fs) ≡ suc (fpc fs)
pc-step i fs h = go (gate-ok i (floc fs) (falloc fs)) refl h
  where
    go : ∀ b → gate-ok i (floc fs) (falloc fs) ≡ b → LocState.halted (floc (straight-at b i fs)) ≡ false → fpc (straight-at b i fs) ≡ suc (fpc fs)
    go true  e h′ = refl
    go false e ()

-- a chain's control steps, its end moved along an equation
ctrls-end : ∀ {prog k fs z z′} (q : z ≡ z′) (ch : FlatSteps prog k fs z)
          → chain-ctrls (subst (λ y → FlatSteps prog k fs y) q ch) ≡ chain-ctrls ch
ctrls-end refl ch = refl

-- ★★ THE STRETCH RUNS: from a state with the list at its pc (when it runs), a chain to `runS t`,
-- with no control step
run-straight : ∀ image t fs → (LocState.halted (floc fs) ≡ false → At image (fpc fs) t) → All Straight t
             → Σ ℕ λ M → Σ (FlatSteps image M fs (runS t fs)) λ ch → chain-ctrls ch ≡ 0
run-straight image []      fs a ss       = 0 , FlatStepsAPI.[] , refl
run-straight image (i ∷ t) fs a (s ∷ ss) = go (LocState.halted (floc fs)) refl
  where
    fs₁ = flat-step-straight i fs
    go : ∀ b → LocState.halted (floc fs) ≡ b
       → Σ ℕ λ M → Σ (FlatSteps image M fs (runS (i ∷ t) fs)) λ ch → chain-ctrls ch ≡ 0
    go true  h = 0 , subst (λ z → FlatSteps image 0 fs z) (sym (cong (λ b → if b then fs else runS t fs₁) h)) FlatStepsAPI.[] , refl′
      where
        refl′ : chain-ctrls (subst (λ z → FlatSteps image 0 fs z) (sym (cong (λ b → if b then fs else runS t fs₁) h)) FlatStepsAPI.[]) ≡ 0
        refl′ = sub0 (sym (cong (λ b → if b then fs else runS t fs₁) h))
          where
            sub0 : ∀ {z} (q : fs ≡ z) → chain-ctrls (subst (λ z′ → FlatSteps image 0 fs z′) q FlatStepsAPI.[]) ≡ 0
            sub0 refl = refl
    go false h =
      let (M , ch , c) = run-straight image t fs₁ (λ h₁ → subst (λ p → At image p t) (sym (pc-step i fs h₁)) (At-∷ image (fpc fs) i t (a h))) ss
          f₀ : fetch image (fpc fs) ≡ just i
          f₀ = subst (λ p → fetch image p ≡ just i) (+-identityʳ (fpc fs)) (a h 0 i refl)
          ch′ : FlatSteps image M (flat-exec-instr i image fs) (runS t fs₁)
          ch′ = subst (λ z → FlatSteps image M z (runS t fs₁)) (sym (Straight.s-exec s image fs)) ch
      in suc M , subst (λ z → FlatSteps image (suc M) fs z) (sym (cong (λ b → if b then fs else runS t fs₁) h))
                       (FlatStepsAPI._∷_ (h , f₀) ch′)
         , trans (ctrls-end (sym (cong (λ b → if b then fs else runS t fs₁) h)) (FlatStepsAPI._∷_ (h , f₀) ch′))
                 (cong₂ _+_ (Straight.s-ctrl s) (trans (chain-ctrls-subst-start (sym (Straight.s-exec s image fs)) ch) c))

-- a halted state runs no further
runS-halted : ∀ t fs → LocState.halted (floc fs) ≡ true → runS t fs ≡ fs
runS-halted []      fs h = refl
runS-halted (i ∷ t) fs h = cong (λ b → if b then fs else runS t (flat-step-straight i fs)) h

-- ★ a stretch in two parts runs as the parts in turn
runS-++ : ∀ t₁ t₂ fs → runS (t₁ ++ t₂) fs ≡ runS t₂ (runS t₁ fs)
runS-++ []       t₂ fs = refl
runS-++ (i ∷ t₁) t₂ fs = go (LocState.halted (floc fs)) refl
  where
    fs₁ = flat-step-straight i fs
    go : ∀ b → LocState.halted (floc fs) ≡ b
       → (if LocState.halted (floc fs) then fs else runS (t₁ ++ t₂) fs₁) ≡ runS t₂ (if LocState.halted (floc fs) then fs else runS t₁ fs₁)
    go true  h = subst (λ b → (if b then fs else runS (t₁ ++ t₂) fs₁) ≡ runS t₂ (if b then fs else runS t₁ fs₁)) (sym h) (sym (runS-halted t₂ fs h))
    go false h = subst (λ b → (if b then fs else runS (t₁ ++ t₂) fs₁) ≡ runS t₂ (if b then fs else runS t₁ fs₁)) (sym h) (runS-++ t₁ t₂ fs₁)

------------------------------------------------------------------------
-- ★ the straight forms the emission's straight-line code uses
------------------------------------------------------------------------

open import Once.CCC.Machine.SMCore using (instr-load; instr-store; instr-alloc-heap; instr-free-heap; instr-free-chain; instr-sigop; instr-reg-op; out-z; Src; AbstractReg; Place)
open import Once.SigOp.Info using (SigOpInfo)
open import Once.Spec.Type using (Type)

st-load : ∀ (s : Src) (r : AbstractReg) → Straight (instr-load s r)
st-load s r = record { s-exec = λ _ _ → refl ; s-ctrl = refl }

st-store : ∀ (r : AbstractReg) (p : Place) → Straight (instr-store r p)
st-store r p = record { s-exec = λ _ _ → refl ; s-ctrl = refl }

st-alloc : ∀ {ar} n → Straight (instr-alloc-heap ar n)
st-alloc n = record { s-exec = λ _ _ → refl ; s-ctrl = refl }

st-free : ∀ n → Straight (instr-free-heap n)
st-free n = record { s-exec = λ _ _ → refl ; s-ctrl = refl }

st-free-chain : ∀ n {cf cl} → Straight (instr-free-chain n cf cl)
st-free-chain n = record { s-exec = λ _ _ → refl ; s-ctrl = refl }

st-sigop : ∀ {A B : Type} (si : SigOpInfo A B) → Straight (instr-sigop si)
st-sigop si = record { s-exec = λ _ _ → refl ; s-ctrl = refl }

-- (plan 0.159) `out-z` steps straight, its domain in its gate
st-out-z : Straight (instr-reg-op out-z)
st-out-z = record { s-exec = λ _ _ → refl ; s-ctrl = refl }
