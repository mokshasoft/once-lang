-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Machine.SavedFrames — plan 0.159 P1: ★ THE SAVED FRAMES WITH THEIR MARKS. The allocator's record keeps
-- the frames to come back to and, beside them, how each frame above one was entered (a call's, or a pushed word's):
-- two lists, read as one here. A run that keeps the one keeps the other.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics)

module Once.CCC.Machine.SavedFrames {FS : FrameSemantics} where

open import Data.Nat.Base using (ℕ)
open import Data.Bool.Base using (Bool; true; false)
open import Data.List.Base using (List; _∷_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; cong)
open import Once.CCC.Machine.SMCore using (AllocState; module AllocState)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open FrameSemantics FS using (Frame)
open FlatMachine {FS} using (leave-frame; by-call)

Saved : Set
Saved = List (Frame × ℕ) × List Bool

savedOf : AllocState {FS} → Saved
savedOf al = AllocState.saved-frames al , AllocState.marks al

-- a frame entered by a call above the saved ones
callOver : Frame → ℕ → Saved → Saved
callOver f sl (sv , ms) = (f , sl) ∷ sv , true ∷ ms

-- (plan 0.159 arm 2) a frame entered by a push (`enter-frame`: marked not a call) above the saved ones
pushOver : Frame → ℕ → Saved → Saved
pushOver f sl (sv , ms) = (f , sl) ∷ sv , false ∷ ms

-- the frame left: the saved one on top the current
leave-called : ∀ (al : AllocState {FS}) f sl (S : Saved) → savedOf al ≡ callOver f sl S
        → leave-frame al ≡ record al { current-frame = f ; frame-slots = sl ; saved-frames = proj₁ S ; marks = proj₂ S }
leave-called al f sl (sv , ms) e = cong (λ S → at S) e
  where
    at : Saved → AllocState {FS}
    at (svs , mks) = FlatMachine.leave-frame-aux {FS} svs (record al { saved-frames = svs ; marks = mks })

-- …and it was a call's
called : ∀ (al : AllocState {FS}) f sl (S : Saved) → savedOf al ≡ callOver f sl S → by-call (AllocState.marks al) ≡ true
called al f sl S e = cong (λ T → by-call (proj₂ T)) e
