-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.StepMoves — plan 0.159 step 4a (3e): a step is a call's, a return's, or stays in its function (`moves`): the
-- kinds of step (`StepKind.Kind`) against `Placed.Stays`. And where the run is after it, by that (`RunningFunction`): a step that
-- is no call goes on in the function or returns to a caller (`next`); any number of those that move no frame, in the function
-- (`follow`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; zero; suc; _<_; s≤s; z≤n)
open import Data.List.Base using (List; length)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.LinCore.Core.FlatTypes using (Base; Lit)
import Once.LinCore.VCode.Syntax

module Once.LinCore.VCode.Emit.StepMoves (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) {FS : FrameSemantics}
  (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : Once.LinCore.VCode.Syntax.VFun fmt ℕ → ℕ) (VP : List (Once.LinCore.VCode.Syntax.VFun fmt ℕ)) where

import Data.Nat
open import Data.Bool.Base using (true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit.Base using (tt)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; cong)
open Once.LinCore.VCode.Syntax fmt
open import Once.LinCore.VCode.Emit.StepSimulation fmt ans bw using (kindC)
open import Once.LinCore.VCode.Emit.StepKind using (still; into)
import Once.LinCore.VCode.Emit.Placed
import Once.LinCore.VCode.Emit.RunningFunction
open Once.LinCore.VCode.Emit.Placed.Placed fmt {FS} {ℕ} Data.Nat._≟_ ldConst fr VP using (Stays)
open import Once.LinCore.VCode.Emit.RunningFunction fmt {FS} ldConst fr VP using (RunsAt; stay; back)
module RF = Once.LinCore.VCode.Emit.RunningFunction fmt {FS} ldConst fr VP using (into)
open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; stepsS)

moves : ∀ c → Stays c ⊎ (kindC c ≡ into) ⊎ Σ (List ℕ) λ xs → c ≡ ret xs
moves (vmov _ _ ⨾ _) = inj₁ tt
moves (vld _ _ _ ⨾ _) = inj₁ tt
moves (vst _ _ _ ⨾ _) = inj₁ tt
moves (vaddr _ _ _ ⨾ _) = inj₁ tt
moves (valloc _ _ ⨾ _) = inj₁ tt
moves (vfree _ _ ⨾ _) = inj₁ tt
moves (vlit _ _ ⨾ _) = inj₁ tt
moves (vtag _ _ ⨾ _) = inj₁ tt
moves (vcode _ _ ⨾ _) = inj₁ tt
moves (vop _ _ _ ⨾ _) = inj₁ tt
moves (vnz _ _ ⨾ _) = inj₁ tt
moves (vz _ _ ⨾ _) = inj₁ tt
moves (vfreec _ _ _ ⨾ _) = inj₁ tt
moves (vpush _ ⨾ _) = inj₁ tt
moves (vpop _ ⨾ _) = inj₁ tt
moves (vpushz _ _ ⨾ _) = inj₁ tt
moves (vtake _ _ ⨾ _) = inj₁ tt
moves (vgive _ _ ⨾ _) = inj₁ tt
moves (vbump _ _ ⨾ _) = inj₁ tt
moves (vbumpt _ _ ⨾ _) = inj₁ tt
moves (vfits ⨾ _) = inj₁ tt
moves (vroom _ ⨾ _) = inj₁ tt
moves (vkeep _ ⨾ _) = inj₁ tt
moves (vcall _ _ _ ⨾ _) = inj₂ (inj₁ refl)
moves (vcallt _ _ _ ⨾ _) = inj₂ (inj₁ refl)
moves (vcallc _ _ _ _ ⨾ _) = inj₂ (inj₁ refl)
moves (jmp _ _) = inj₁ tt
moves (brt _ _ _ _ _) = inj₁ tt
moves (ret xs) = inj₂ (inj₂ (xs , refl))
moves leave = inj₁ tt

still-stays : ∀ c → kindC c ≡ still → Stays c
still-stays c q = by (moves c) q
  where
    by : ∀ {c} → Stays c ⊎ (kindC c ≡ into) ⊎ (Σ (List ℕ) λ xs → c ≡ ret xs) → kindC c ≡ still → Stays c
    by (inj₁ s)                 _ = s
    by (inj₂ (inj₁ i))          q = ⊥-elim (no i q)
      where
        no : ∀ {u} → u ≡ into → u ≡ still → ⊥
        no refl ()
    by (inj₂ (inj₂ (_ , refl))) ()

module _ (G : VFun ℕ → Set) where

  -- ★ steps that move no frame
  follow : ∀ n {F σ} → RunsAt G F σ → (∀ j → j < n → kindC (VState.code (stepsS VP j σ)) ≡ still) → RunsAt G F (stepsS VP n σ)
  follow zero    R q = R
  follow (suc n) {F} {σ} R q = follow n (stay G {F} {σ} R (still-stays (VState.code σ) (q 0 (s≤s z≤n)))) (λ j l → q (suc j) (s≤s l))

  -- ★ a step that is no call, of a function that may call
  next : ∀ {F σ} → G F → RunsAt G F σ → (kindC (VState.code σ) ≡ into → ⊥) → Σ (VFun ℕ) λ F′ → G F′ × RunsAt G F′ (stepS VP σ)
  next {F} {σ} g R n = by (moves (VState.code σ))
    where
      ret-at : ∀ {σ xs} → VState.code σ ≡ ret xs → RunsAt G F σ → Σ (VFun ℕ) λ F′ → G F′ × RunsAt G F′ (stepS VP σ)
      ret-at {vstate frm bl .(ret _) e m st} refl R = to (back G R)
        where
          to : _ → _
          to (F′ , R′ , inj₁ (g′ , _))   = F′ , g′ , R′
          to (F′ , R′ , inj₂ (refl , _)) = F′ , g , R′
      by : Stays (VState.code σ) ⊎ (kindC (VState.code σ) ≡ into) ⊎ (Σ (List ℕ) λ xs → VState.code σ ≡ ret xs) → Σ (VFun ℕ) λ F′ → G F′ × RunsAt G F′ (stepS VP σ)
      by (inj₁ s)                = F , g , stay G {F} {σ} R s
      by (inj₂ (inj₁ i))         = ⊥-elim (n i)
      by (inj₂ (inj₂ (_ , q))) = ret-at {σ} q R

  -- ★ any step of one: some function runs, its callers such functions
  onward : ∀ {F σ} → G F → RunsAt G F σ → Σ (VFun ℕ) λ F′ → RunsAt G F′ (stepS VP σ)
  onward {F} {vstate frm bl (i ⨾ c) e m st} g R = by (RF.into G g R)
    where
      by : _ → _
      by (inj₁ R′)            = F , R′
      by (inj₂ (F′ , R′ , _)) = F′ , R′
  onward {F} {σ@(vstate frm bl (jmp _ _) e m st)}         g R = F , stay G {F} {σ} R tt
  onward {F} {σ@(vstate frm bl (brt _ _ _ _ _) e m st)} g R = F , stay G {F} {σ} R tt
  onward {F} {σ@(vstate frm bl leave e m st)}             g R = F , stay G {F} {σ} R tt
  onward {F} {vstate frm bl (ret xs) e m st}              g R = let (F′ , R′ , _) = back G R in F′ , R′

  -- ★ a return that runs on: in a caller, one fewer suspended
  gone : ∀ {F frm bl xs e m st} → RunsAt G F (vstate frm bl (ret xs) e m st) → let σ′ = stepS VP (vstate frm bl (ret xs) e m st) in
         LocState.halted (Step.Mem.loc (VState.vmem σ′)) ≡ false
       → Σ (VFun ℕ) λ F′ → G F′ × RunsAt G F′ σ′ × (suc (length (VState.stack σ′)) ≡ length st)
  gone R h = by (back G R)
    where
      no : ∀ {b} {X : Set} → b ≡ true → b ≡ false → X
      no refl ()
      by : _ → _
      by (F′ , R′ , inj₁ (g , _ , q)) = F′ , g , R′ , sym (cong length q)
      by (_ , _ , inj₂ (_ , t))        = no t h
