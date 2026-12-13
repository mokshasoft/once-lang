-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.ArchCorrectness.FlatCore.ExternalMeant (plan 0.111 S4 (c))
--
-- THE DECLARATION'S HALF of an external call: the callee reached is the
-- declared one and tracks its meaning, and the abstract machine's answer is
-- that meaning, as the target reads it. (The caller's half: `ExternalCaller`.)
------------------------------------------------------------------------

open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.Spec.ABI using (Machine; Convention; module Machine; module Call)
open import Once.Spec.Numerics using (TargetNum)

module Once.Adequacy.ArchCorrectness.FlatCore.ExternalMeant
  (FS : FrameSemantics) {Reg : Set} (M : Machine Reg) (κ : Convention Reg) (tn : TargetNum) where

open import Data.Bool.Base using (true; false)
open import Data.Maybe.Base using (Maybe; just)
open import Data.Product.Base using (_×_)
open import Relation.Nullary.Decidable.Core using (yes)
open import Relation.Nullary.Negation.Core using (¬_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
open import Once.Adequacy.SpecInterp using (fromB)
open import Once.CCC.Machine.SMCore using (LocState; SV-Lit; module AbstractExec)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.IR.Semantics.Event using (baseOf; valOf)
open import Once.Semantics.Machine using (module Value)
open Value using (⟦_⟧)
open import Once.SigOp.Info using (SigOpInfo; module SigOpInfo)
open SigOpInfo using (baseA)
open import Once.Spec.ABI using (place; by-ref)
open import Once.Spec.Boundary using (readAt)
import Once.Spec.Signature as S
open S using (BTy; ⟦_⟧ᵇ; NotEmpty; notEmpty?)
open import Once.Type using (FitsInReg)
open AbstractExec {FS} using (exec-sigop-output; exec-sigop-halts; sigop-answer)
open Machine M using (State)
open Call M κ tn using (F; Asks; Post; Callee; module Callee)
open import Data.Nat.Base using (_+_; _≤_)
open import Once.CCC.FrameSemantics using (module FrameSemantics)

-- at the SigOp `si`, its argument `x`, the CPU at `s₁` reaching the callee `reached`
record Meant (ls : LocState FS) (s₁ : State) {X} (b : BTy) (si : SigOpInfo X (S.⌜_⌝ {0} b)) (reached : Maybe Callee) (x : ⟦ X ⟧) : Set₁ where
  field
    -- it is declared: its callee is reached, and tracks its meaning
    meaning : NotEmpty b → ⟦ b ⟧ᵇ
    callee  : Callee
    found   : reached ≡ just callee
    tracked : Asks (baseOf X (baseA si)) b (Callee.stack callee) s₁ (valOf F X (baseA si) x) → Post b (Callee.stack callee) s₁ meaning (Callee.run callee s₁)
    -- …within the room the code keeps for it (its name's)
    fits    : Convention.call-words κ + Callee.stack callee ≤ FrameSemantics.fs-rooms FS (SigOpInfo.name si)
    -- the abstract machine answers that meaning, as the target reads it
    scalar  : ∀ p → notEmpty? b ≡ yes p → (f : FitsInReg (S.⌜_⌝ {0} b)) → exec-sigop-output si ls ≡ SV-Lit f (fromB tn b (readAt tn b (meaning p)))
    answer  : ∀ p → notEmpty? b ≡ yes p → place b ≡ by-ref → sigop-answer si ls ≡ just (fromB tn b (readAt tn b (meaning p)))
    -- …or halts, when there is no answer
    runs    : NotEmpty b → exec-sigop-halts si ls ≡ false
    halts   : ¬ NotEmpty b → (b ≡ S.void) × (exec-sigop-halts si ls ≡ true)
