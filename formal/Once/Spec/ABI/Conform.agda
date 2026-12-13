{-# OPTIONS --safe #-}
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Spec.ABI.Conform — AN INTERPRETATION'S MACHINE HALF (plan 0.111 S1, D767).
--
-- SPEC. An Interpretation of Σ (`Spec.Observation.Interp`) says what each
-- declaration MEANS. On a target it is also code: one callee per declaration.
-- The code CONFORMS to the meaning when every callee tracks its declaration's
-- meaning (`Spec.ABI.Call.Tracks`):
--   * an operation, at the world's answer for the history so far (the
--     world is a function of the history: the state-passing reading of
--     `Spec.Observation`); its callee may depend on the history the same way;
--   * a value function, at the model's function (an argument used zero times
--     is not passed: `argAt`);
--   * a constant, at the model's value, called with no argument.
-- Stated over any machine, convention and target numbers; the target layer
-- supplies them per architecture.
--
-- This is the obligation of code Once CALLS (FFI out). The dual, Once's own
-- export as the callee (FFI in), is the same `Tracks` with the compiled
-- export as `c`; it is not stated here (plan 0.137).
------------------------------------------------------------------------

open import Once.Spec.Signature using (Signature)

module Once.Spec.ABI.Conform (Σ : Signature) where

open import Data.List.Membership.Propositional using (_∈_)
open import Once.Spec.Signature using (Op; arg; argAt; _∶_; value; constant; unit)
import Once.Spec.Signature as S
open import Once.Spec.Numerics using (TargetNum)
open import Once.Spec.Observation Σ using (History; Interp; World; Model)
open import Once.Spec.ABI using (Machine; Convention; module Call)
open import Once.Spec.Name using (CanonicalName)
open import Data.Nat.Base using (ℕ; _≤_)

module _ {Reg : Set} (M : Machine Reg) (κ : Convention Reg) (tn : TargetNum) where
  open Call M κ tn using (Callee; module Callee; Tracks)

  -- one callee per declaration
  record Callees : Set where
    field
      op    : History → Op Σ → Callee
      fun   : ∀ {c a q b} → (c ∶ value a q b) ∈ Σ → Callee
      const : ∀ {c b} → (c ∶ constant b) ∈ Σ → Callee

  -- THE OBLIGATION: every callee tracks its declaration's meaning in I
  record Conforms (I : Interp) (cs : Callees) : Set where
    field
      ops    : ∀ h (o : Op Σ) →
               Tracks (arg o) (S.Op.ans o) (λ v p → World.answer (Interp.world I) o h v p) (Callees.op cs h o)
      funs   : ∀ {c a q b} (d : (c ∶ value a q b) ∈ Σ) →
               Tracks (argAt q a) b (λ v _ → Model.valueᵐ (Interp.model I) d v) (Callees.fun cs d)
      consts : ∀ {c b} (d : (c ∶ constant b) ∈ Σ) →
               Tracks unit b (λ _ _ → Model.constantᵐ (Interp.model I) d) (Callees.const cs d)

  -- THE STACK EACH CALLEE IS GIVEN (D776): the words its declaration's name is
  -- declared to need on this target (`needs`, data the compiler reads: D061),
  -- which its window holds. That a callee keeps to them is its author's premise,
  -- as conformance is.
  record Within (cs : Callees) (needs : CanonicalName → ℕ) : Set where
    field
      ops    : ∀ h (o : Op Σ) → Callee.stack (Callees.op cs h o) ≤ needs (S.Op.opName o)
      funs   : ∀ {c a q b} (d : (c ∶ value a q b) ∈ Σ) → Callee.stack (Callees.fun cs d) ≤ needs c
      consts : ∀ {c b} (d : (c ∶ constant b) ∈ Σ) → Callee.stack (Callees.const cs d) ≤ needs c
