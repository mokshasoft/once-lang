-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Machine.LeafPoints — WHAT AN IMAGE OWES FOR ITS FRAMES TO BE
-- ALIGNED (plan 0.111 S4, D772). An external call needs the stack pointer at a
-- multiple of `suc A` words (`Spec.ABI.Convention.sp-align-words`).
--
-- Every function's frame is rounded (`LinCore.VCode.Compile.FrameSize`), so at
-- a point inside one the stack pointer is aligned. The allocation routines
-- (`AllocExpand.outline`) reserve nothing, so inside one it is a return word
-- off; but a routine calls nothing. Its points are the LEAF points: no call is
-- there, and a step that is no return stays among them.
------------------------------------------------------------------------

open import Once.CCC.FrameSemantics using (FrameSemantics)

module Once.CCC.Machine.LeafPoints {FS : FrameSemantics} where

open import Data.Bool.Base using (Bool; true; false)
open import Data.Maybe.Base using (just)
open import Data.Nat.Base using (ℕ; suc; _*_)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Relation.Nullary.Negation.Core using (¬_)
open import Once.SigOp.Info using (SigOpInfo)
open import Once.CCC.Codegen.LabelSeg using (once-label-of)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open FlatMachine {FS} using (fetch; find-label)

-- a multiple of `m`
Multiple : ℕ → ℕ → Set
Multiple m n = Σ ℕ (λ k → n ≡ k * m)

-- a step past the instruction is a step to the next point
Falls : AbstractInstr → Set
Falls i = (∀ l → ¬ i ≡ instr-ctrl (c-jmp l)) × (∀ b → ¬ i ≡ instr-ctrl (c-ret b))

record Leaves (A : ℕ) (prog : AbstractTrace) : Set where
  field
    leaf     : ℕ → Bool
    -- an entry off the leaf points is rounded (its call's return word counted), and so is the start
    lf-entry : ∀ k m b → fetch prog k ≡ just (instr-ctrl (c-entry m b)) → leaf k ≡ false → Multiple (suc A) (suc b)
    lf-start : ∀ k b r → fetch prog k ≡ just (instr-ctrl (c-start b r)) → (leaf k ≡ false) × Multiple (suc A) b
    -- nothing is called at a leaf point
    lf-call  : ∀ k i → fetch prog k ≡ just i → CallI i → leaf k ≡ false
    lf-sigop : ∀ k {X Y} (si : SigOpInfo X Y) → fetch prog k ≡ just (instr-sigop si) → leaf k ≡ false
    -- and no step that is no return goes in or out
    lf-fall  : ∀ k i → fetch prog k ≡ just i → Falls i → leaf (suc k) ≡ leaf k
    lf-jump  : ∀ k i l j → fetch prog k ≡ just i → once-label-of i ≡ just l → find-label prog l ≡ just j → leaf j ≡ leaf k

-- an image every entry of which is rounded, and the start: no leaf point
record Rounded (A : ℕ) (prog : AbstractTrace) : Set where
  field
    r-entry : ∀ k m b → fetch prog k ≡ just (instr-ctrl (c-entry m b)) → Multiple (suc A) (suc b)
    r-start : ∀ k b r → fetch prog k ≡ just (instr-ctrl (c-start b r)) → Multiple (suc A) b

rounded-leaves : ∀ {A prog} → Rounded A prog → Leaves A prog
rounded-leaves R = record
  { leaf = λ _ → false ; lf-entry = λ k m b e _ → Rounded.r-entry R k m b e ; lf-start = λ k b r e → refl , Rounded.r-start R k b r e
  ; lf-call = λ _ _ _ _ → refl ; lf-sigop = λ _ _ _ → refl ; lf-fall = λ _ _ _ _ → refl ; lf-jump = λ _ _ _ _ _ _ _ → refl }
