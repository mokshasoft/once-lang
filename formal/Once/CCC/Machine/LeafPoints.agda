-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Machine.LeafPoints — WHAT AN IMAGE OWES FOR ITS FRAMES TO BE
-- ALIGNED (plan 0.111 S4, D772). An external call needs the stack pointer at a
-- multiple of `suc A` words (`Spec.ABI.Convention.sp-align-words`).
--
-- Only an external call needs it. So only the frames of code from which an
-- external call is reachable are rounded (`LinCore.VCode.Compile.FrameSize`):
-- at a point inside one the stack pointer is aligned. The other points are the
-- LEAF points: the code of a function that reaches no external call (its frame
-- is not rounded), and the allocation routines (`AllocExpand.outline`, which
-- reserve nothing). No external call and no closure call (whose code is not
-- known) is at a leaf point, a direct call there goes to a leaf point, and a
-- step that is no call and no return stays among them. A word is pushed and popped
-- (plan 0.159) at leaf points only: while one is pushed the stack pointer is off.
------------------------------------------------------------------------

open import Once.CCC.FrameSemantics using (FrameSemantics)

module Once.CCC.Machine.LeafPoints {FS : FrameSemantics} where

open import Data.Bool.Base using (Bool; true; false)
open import Data.Maybe.Base using (just)
open import Data.Nat.Base using (ℕ; suc; _*_)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Relation.Nullary.Negation.Core using (¬_)
open import Once.SigOp.Info using (SigOpInfo; module SigOpInfo; External)
open import Once.CCC.Codegen.LabelSeg using (once-label-of)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.FnCall using (FnCall)
open import Once.CCC.Machine.FrameStep {FS} using (Pushes)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open FlatMachine {FS} using (fetch; find-label; find-fn)

-- a multiple of `m`
Multiple : ℕ → ℕ → Set
Multiple m n = Σ ℕ (λ k → n ≡ k * m)

-- a step past the instruction is a step to the next point
Falls : AbstractInstr → Set
Falls i = (∀ l → ¬ i ≡ instr-ctrl (c-jmp l)) × (∀ b → ¬ i ≡ instr-ctrl (c-ret b)) × ¬ i ≡ instr-ctrl c-leave

-- a push or a pop of a word
data Words (i : AbstractInstr) : Set where
  wd-push : Pushes i → Words i
  wd-pop  : ∀ r → i ≡ instr-ctrl (c-pop r) → Words i

record Leaves (A : ℕ) (prog : AbstractTrace) : Set where
  field
    leaf     : ℕ → Bool
    -- an entry off the leaf points is rounded (its call's return word counted), and so is the start
    lf-entry : ∀ k m b → fetch prog k ≡ just (instr-ctrl (c-entry m b)) → leaf k ≡ false → Multiple (suc A) (suc b)
    lf-start : ∀ k b r → fetch prog k ≡ just (instr-ctrl (c-start b r)) → (leaf k ≡ false) × Multiple (suc A) b
    -- no closure and no external code is called at a leaf point, and a direct call there goes to one
    lf-clos  : ∀ k → fetch prog k ≡ just instr-call-closure → leaf k ≡ false
    lf-fn    : ∀ k i f j → fetch prog k ≡ just i → FnCall i f → leaf k ≡ true → find-fn prog f ≡ just j → leaf j ≡ true
    lf-sigop : ∀ k {X Y} (si : SigOpInfo X Y) → External (SigOpInfo.sem si) → fetch prog k ≡ just (instr-sigop si) → leaf k ≡ false
    -- a word is pushed or popped at a leaf point
    lf-words : ∀ k i → fetch prog k ≡ just i → Words i → leaf k ≡ true
    -- and no step that is no return goes in or out
    lf-fall  : ∀ k i → fetch prog k ≡ just i → Falls i → leaf (suc k) ≡ leaf k
    lf-jump  : ∀ k i l j → fetch prog k ≡ just i → once-label-of i ≡ just l → find-label prog l ≡ just j → leaf j ≡ leaf k
