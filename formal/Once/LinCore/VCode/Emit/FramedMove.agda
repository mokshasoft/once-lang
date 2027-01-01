-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.FramedMove — plan 0.159 step 4a (3e): THE PUSH AND THE POP AS THE TWO MACHINES STEP THEM, the pushed
-- frames on. The emitted program's flat `c-push`, `c-keep` and `c-pop` from `onto A fs` (`push-flat`, `keep-flat`,
-- `push-at-flat`, `pop-flat`),
-- and the VCode machine's own push and pop of a memory with the frames on (`pushM-onto`, `popM-onto`): one frame more on, or one
-- less, over the states `FramedJoint` relates.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.LinCore.Core.FlatTypes using (Lit)

module Once.LinCore.VCode.Emit.FramedMove (fmt : TargetNum) {FS : FrameSemantics} (ldConst : ∀ {b} → Lit b → AbstractInstr) where

import Data.Nat
open import Data.Nat.Base using (ℕ; suc)
open import Data.Bool.Base using (true; false; _∧_)
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; cong₂; subst)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open import Once.LinCore.VCode.Syntax fmt using (module Step)
open import Once.LinCore.VCode.Emit.FramedStep fmt {FS} using (Frames; module Frames; onto)
open import Once.LinCore.VCode.Emit.FramedPush fmt {FS} using (over; pushed; popped)
open import Once.LinCore.VCode.Emit.FramedMem fmt {FS} ldConst using (ontoM)
open import Once.LinCore.VCode.Emit.FramedGate fmt {FS} using (Above; test-up)
open FrameSemantics FS using (shift-frame)
open FlatMachine {FS} using (FlatState; module FlatState; fetch; flat-exec-instr; push-if; pop-at; pop-mem; reg-test)
open FlatState using (floc; falloc; fpc)
open FlatStepsAPI {FS} using (FlatSteps; []; _∷_)
open MemOps {FS} using (writeLocToStack)
open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; mem; pushM; popM)

module _ (R : AbstractTrace) (A : Frames) where

  private
    one : ∀ I fs {fs′} → LocState.halted (floc fs) ≡ false → fetch R (fpc fs) ≡ just I → flat-exec-instr I R fs ≡ fs′ → FlatSteps R 1 fs fs′
    one I fs h f e = (h , f) ∷ subst (λ g → FlatSteps R 0 (flat-exec-instr I R fs) g) e []

  push-flat : ∀ r x fs → LocState.halted (floc fs) ≡ false → fetch R (fpc fs) ≡ just (instr-ctrl (c-push r)) → opndWord (floc fs) (ro-reg r) ≡ just x
            → FlatSteps R 1 (onto A fs) (onto (over A) (pushed A x fs))
  push-flat r x fs h f w = one _ (onto A fs) h f (cong (λ o → push-if (just false) o (onto A fs)) w)

  keep-flat : ∀ r x fs → LocState.halted (floc fs) ≡ false → fetch R (fpc fs) ≡ just (instr-ctrl (c-keep r)) → opndWord (floc fs) (ro-reg r) ≡ just x
            → FlatSteps R 1 (onto A fs) (onto (over A) (pushed A x fs))
  keep-flat r x fs h f w = one _ (onto A fs) h f (cong (λ o → push-if (just false) o (onto A fs)) w)

  -- a word in memory, tested alike with the frames on (`FramedGate.test-up`): pushed, or null and past
  push-at-flat : ∀ r j x fs → Above A (falloc fs) → LocState.halted (floc fs) ≡ false → fetch R (fpc fs) ≡ just (instr-ctrl (c-push-at r j))
               → reg-test (falloc fs) (floc fs) (cd-mem r j) ≡ just false → opndWord (floc fs) (ro-at r j) ≡ just x
               → FlatSteps R 1 (onto A fs) (onto (over A) (pushed A x fs))
  push-at-flat r j x fs up h f t w = one _ (onto A fs) h f
    (cong₂ (λ b o → push-if b o (onto A fs)) (test-up up (floc fs) (cd-mem r j) t) w)

  skip-at-flat : ∀ r j fs → Above A (falloc fs) → LocState.halted (floc fs) ≡ false → fetch R (fpc fs) ≡ just (instr-ctrl (c-push-at r j))
               → reg-test (falloc fs) (floc fs) (cd-mem r j) ≡ just true
               → FlatSteps R 1 (onto A fs) (onto A (record fs { fpc = suc (fpc fs) }))
  skip-at-flat r j fs up h f t = one _ (onto A fs) h f
    (cong (λ b → push-if b (opndWord (floc fs) (ro-at r j)) (onto A fs)) (test-up up (floc fs) (cd-mem r j) t))

  pop-flat : ∀ r fs → LocState.halted (floc fs) ≡ false → fetch R (fpc fs) ≡ just (instr-ctrl (c-pop r)) → regIn FS r ≡ true
           → FlatSteps R 1 (onto (over A) fs) (onto A (popped A r fs))
  pop-flat r fs h f g = one _ (onto (over A) fs) h f (cong (λ b → pop-at (b ∧ true) r (onto (over A) fs)) g)

-- the VCode machine's push, one frame more on
pushM-onto : ∀ A x s al → pushM x (ontoM A (mem s al)) ≡ ontoM (over A) (mem (writeLocToStack s (shift-frame (Frames.cur A) 1) 0 x) al)
pushM-onto A x s al = refl

-- … and its pop, one less
popM-onto : ∀ A s al → popM (ontoM (over A) (mem s al)) ≡ ontoM A (mem (pop-mem Output (LocState.stackMem s (shift-frame (Frames.cur A) 1) 0) s) al)
popM-onto A s al = refl
