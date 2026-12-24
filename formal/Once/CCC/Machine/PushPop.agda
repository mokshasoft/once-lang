-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Machine.PushPop — plan 0.159 P1: THE OUTCOMES OF A PUSH AND A POP (`Flat.push-if`, `Flat.pop-at`), as
-- `Flat.straight-keeps` states a straight step's: a property of the state after holds when it holds after each
-- outcome. A push at a word in memory pushes it, goes on past a null, or faults; a pop reads its frame's one word
-- and leaves the frame, or faults.
------------------------------------------------------------------------

open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics)

module Once.CCC.Machine.PushPop {FS : FrameSemantics} where

open import Data.Nat.Base using (ℕ; suc; _≡ᵇ_)
open import Data.Bool.Base using (Bool; true; false; _∧_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open FlatMachine {FS}
open FlatState using (floc; falloc; fpc)
open AllocState using (current-frame; frame-slots)
open LocState using (stackMem)

push-if-keeps : ∀ (P : FlatState → Set) t w fs → (∀ v → w ≡ just v → P (push-word v fs))
              → P (record fs { fpc = suc (fpc fs) }) → P (flat-fault fs) → P (push-if t w fs)
push-if-keeps P (just true)  w        fs pw ps pf = ps
push-if-keeps P (just false) (just v) fs pw ps pf = pw v refl
push-if-keeps P (just false) nothing  fs pw ps pf = pf
push-if-keeps P nothing      w        fs pw ps pf = pf

-- a register's word pushed
push-keeps : ∀ (P : FlatState → Set) r fs → (∀ v → opndWord (floc fs) (ro-reg r) ≡ just v → P (push-word v fs)) → P (flat-fault fs)
           → P (do-push r fs)
push-keeps P r fs = go (opndWord (floc fs) (ro-reg r))
  where
    go : ∀ w → (∀ v → w ≡ just v → P (push-word v fs)) → P (flat-fault fs) → P (push-if (just false) w fs)
    go (just v) pw pf = pw v refl
    go nothing  pw pf = pf

push-at-keeps : ∀ (P : FlatState → Set) r k fs → (∀ v → opndWord (floc fs) (ro-at r k) ≡ just v → P (push-word v fs))
              → P (record fs { fpc = suc (fpc fs) }) → P (flat-fault fs) → P (do-push-at r k fs)
push-at-keeps P r k fs = push-if-keeps P (reg-test (falloc fs) (floc fs) (cd-mem r k)) (opndWord (floc fs) (ro-at r k)) fs

-- the state after a pop that read its frame's word
popped : AbstractReg → FlatState → FlatState
popped r fs = record fs { floc = pop-mem r (stackMem (floc fs) (current-frame (falloc fs)) 0) (floc fs)
                        ; falloc = leave-frame (falloc fs) ; fpc = suc (fpc fs) }

pop-at-keeps : ∀ (P : FlatState → Set) b r fs → (b ≡ true → P (popped r fs)) → P (flat-fault fs) → P (pop-at b r fs)
pop-at-keeps P true  r fs pp pf = pp refl
pop-at-keeps P false r fs pp pf = pf

pop-keeps : ∀ (P : FlatState → Set) r fs → (pop-ok r (falloc fs) ≡ true → P (popped r fs)) → P (flat-fault fs)
          → P (do-pop r fs)
pop-keeps P r fs = pop-at-keeps P (pop-ok r (falloc fs)) r fs

-- a reading of the state that reads neither the registers nor the halt is the same after the word is read
pop-mem-keeps : ∀ {X : Set} (F : LocState FS → X) → (∀ s r → F (record s { regs = r }) ≡ F s)
              → (∀ s → F (record s { halted = true ; faulted = true }) ≡ F s) → ∀ r mv s → F (pop-mem r mv s) ≡ F s
pop-mem-keeps F fr ff r (just v) s = fr s _
pop-mem-keeps F fr ff r nothing  s = ff s
