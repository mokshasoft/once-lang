-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.Moves — plan 0.146 B1.4b, `LowerSim` layer (1): what the
-- lowering's word moves do on the flat machine.
--
-- `Seg prog pc tr`: the trace `tr` sits in `prog` at `pc`. A move of `n`
-- words is `2n` steps, each a `flat-step-straight` (the program is not
-- consulted): a load into `Output`, a store from it. Its end state has the
-- words moved and every other slot, every other frame, the heap, `Input1`
-- and the control state as before.
--
-- Here: one load and one store of the current frame, by computation, and
-- what a store leaves in each slot.
------------------------------------------------------------------------

open import Data.Nat using (ℕ; suc; _≟_; _<_)
open import Data.List.Base using (List; []; _∷_)
open import Data.Maybe.Base using (Maybe; just)
open import Data.Product using (_×_)
open import Data.Unit.Base using (⊤)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no; ¬_; Dec)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics)
open import Once.CCC.Machine.Locations using (AtStack)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Machine.InstrSlot using (slot-of)

module Once.LinCore.Moves {FS : FrameSemantics} where

open FlatMachine {FS}
open FlatState
open FrameSemantics FS using (_≟F_)
open MemOps {FS}
open LocState
open AllocState using (current-frame)

------------------------------------------------------------------------
-- 1. A TRACE AT A PC.
------------------------------------------------------------------------

Seg : AbstractTrace → ℕ → AbstractTrace → Set
Seg prog pc []       = ⊤
Seg prog pc (i ∷ is) = fetch prog pc ≡ just i × Seg prog (suc pc) is

------------------------------------------------------------------------
-- 2. ONE LOAD, ONE STORE of the current frame.
------------------------------------------------------------------------

-- the current frame's slot
slot : FlatState → ℕ → Maybe (StoredValue FS)
slot fs k = stackMem (floc fs) (current-frame (falloc fs)) k

-- B1.7b (D458): each slot step proves the machine's slot gate (`Flat.slot-ok-in`):
-- the slot is inside the current frame
private
  gate : ∀ i (fs : FlatState) {k} → slot-of i ≡ just k → k < AllocState.frame-slots (falloc fs)
       → flat-step-straight i fs ≡ straight-go i fs
  gate i fs sk lt = straight-pass i fs (slot-ok-in i (floc fs) (falloc fs) sk lt)

-- what a store to the current frame leaves: the slot written, the rest as before
private
  ws-same : ∀ (mem : StackMem FS) f k v → writeStackMem mem f k v f k ≡ just v
  ws-same mem f k v = go (f ≟F f) (k ≟ k)
    where
      go : (d₁ : Dec (f ≡ f)) (d₂ : Dec (k ≡ k)) → writeStackMem-aux d₁ d₂ (mem f k) v ≡ just v
      go (yes _) (yes _) = refl
      go (yes _) (no ne) = ⊥-elim (ne refl)
      go (no ne) _       = ⊥-elim (ne refl)

  ws-other : ∀ (mem : StackMem FS) f k v k′ → ¬ k ≡ k′ → writeStackMem mem f k v f k′ ≡ mem f k′
  ws-other mem f k v k′ ne = go (f ≟F f) (k ≟ k′)
    where
      go : (d₁ : Dec (f ≡ f)) (d₂ : Dec (k ≡ k′)) → writeStackMem-aux d₁ d₂ (mem f k′) v ≡ mem f k′
      go (yes _) (yes e) = ⊥-elim (ne e)
      go (yes _) (no _)  = refl
      go (no _)  _       = refl

  ws-frame : ∀ (mem : StackMem FS) f k v f′ k′ → ¬ f ≡ f′ → writeStackMem mem f k v f′ k′ ≡ mem f′ k′
  ws-frame mem f k v f′ k′ ne = go (f ≟F f′)
    where
      go : (d₁ : Dec (f ≡ f′)) → writeStackMem-aux d₁ (k ≟ k′) (mem f′ k′) v ≡ mem f′ k′
      go (yes e) = ⊥-elim (ne e)
      go (no _)  = refl

store-same : ∀ (s : LocState FS) f k v → stackMem (writeLoc s (AtStack f k) v) f k ≡ just v
store-same s f k v = ws-same (stackMem s) f k v

store-other : ∀ (s : LocState FS) f k v k′ → ¬ k ≡ k′ → stackMem (writeLoc s (AtStack f k) v) f k′ ≡ stackMem s f k′
store-other s f k v k′ ne = ws-other (stackMem s) f k v k′ ne

store-frame : ∀ (s : LocState FS) f k v f′ k′ → ¬ f ≡ f′ → stackMem (writeLoc s (AtStack f k) v) f′ k′ ≡ stackMem s f′ k′
store-frame s f k v f′ k′ ne = ws-frame (stackMem s) f k v f′ k′ ne
