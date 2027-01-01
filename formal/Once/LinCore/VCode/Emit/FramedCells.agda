-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.FramedCells — plan 0.159 step 4a (3e): THE PUSHED WORDS. With the pushed frames off, their words are in
-- no live frame, and the relation of the two machines keeps them itself (`Cells`): each pushed frame's one word there on both
-- sides, the same, no stack pointer. A push adds one (`cells-push`), a pop takes the last off (`cells-pop`), and what leaves the
-- frames below the function's own as they were keeps them (`cells-keep`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics)

module Once.LinCore.VCode.Emit.FramedCells (fmt : TargetNum) {FS : FrameSemantics} where

open import Data.Nat.Base using (s≤s; z≤n)
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; refl; trans)
open import Once.CCC.Machine.SMCore
open import Once.LinCore.VCode.Emit.FramedStep fmt {FS} using (Frames; module Frames)
open import Once.LinCore.VCode.Emit.FramedPush fmt {FS} using (Grown; none; more; over; _≼_)
open import Once.LinCore.VCode.Emit.Lit fmt {FS} using (stack-same; stack-frame)
open import Once.LinCore.VCode.Emit.Stop fmt {FS} using (NS)
open FrameSemantics FS using (Frame; _≺_; ≺-irrefl; ≺-trans; shift-frame; shift-≺)
open MemOps {FS} using (writeLocToStack)
open LocState using (stackMem)
open AllocState using (current-frame)

-- the frame of the word pushed on `A`
next : Frames → Frame
next A = shift-frame (Frames.cur A) 1

-- one word, on both sides
Cell : LocState FS → LocState FS → Frame → Set
Cell s t g = Σ (StoredValue FS) λ w → (stackMem s g 0 ≡ just w) × (stackMem t g 0 ≡ just w) × NS w

Cells : ∀ {al A} → LocState FS → LocState FS → Grown al A → Set
Cells s t none         = ⊤
Cells s t (more {A} G) = Cell s t (next A) × Cells s t G

next-≺ : ∀ A → next A ≺ Frames.cur A
next-≺ A = shift-≺ (Frames.cur A) 1 (s≤s z≤n)

-- the frames pushed: at or below the function's own, each word below
cur-≼ : ∀ {al A} → Grown al A → Frames.cur A ≼ current-frame al
cur-≼ none = inj₁ refl
cur-≼ {al} (more {A} G) = inj₂ (by (cur-≼ G))
  where
    by : Frames.cur A ≼ current-frame al → next A ≺ current-frame al
    by (inj₁ e) = subst-≺ e
      where
        subst-≺ : ∀ {g} → g ≡ Frames.cur A → next A ≺ g
        subst-≺ refl = next-≺ A
    by (inj₂ l) = ≺-trans (next-≺ A) l

next-below : ∀ {al A} → Grown al A → next A ≺ current-frame al
next-below {al} {A} G = by (cur-≼ G)
  where
    by : ∀ {g} → Frames.cur A ≼ g → next A ≺ g
    by (inj₁ refl) = next-≺ A
    by (inj₂ l)    = ≺-trans (next-≺ A) l

≺-≢ : ∀ {f g} → f ≺ g → f ≢ g
≺-≢ l refl = ≺-irrefl l

-- kept by what leaves slot 0 of each frame under `h` as it was, `h` above them all
cells-under : ∀ {al A s t s′ t′} h → (G : Grown al A) → current-frame al ≼ h
            → (∀ g → g ≺ h → Frames.cur A ≼ g → stackMem s′ g 0 ≡ stackMem s g 0) → (∀ g → g ≺ h → Frames.cur A ≼ g → stackMem t′ g 0 ≡ stackMem t g 0)
            → Cells s t G → Cells s′ t′ G
cells-under h none         l p q c = tt
cells-under {al} h (more {A} G) l p q ((w , a , b , n) , c) =
  (w , trans (p (next A) lt (inj₁ refl)) a , trans (q (next A) lt (inj₁ refl)) b , n)
  , cells-under h G l (λ g m u → p g m (inj₂ (up u))) (λ g m u → q g m (inj₂ (up u))) c
  where
    to : ∀ {f g k} → f ≺ g → g ≼ k → f ≺ k
    to m (inj₁ refl) = m
    to m (inj₂ n)    = ≺-trans m n
    lt : next A ≺ h
    lt = to (next-below G) l
    up : ∀ {g} → Frames.cur A ≼ g → next A ≺ g
    up = to (next-≺ A)

-- ★ …by a step of the function's own frame
cells-keep : ∀ {al A s t s′ t′} (G : Grown al A) → (∀ g → g ≺ current-frame al → stackMem s′ g 0 ≡ stackMem s g 0)
           → (∀ g → g ≺ current-frame al → stackMem t′ g 0 ≡ stackMem t g 0) → Cells s t G → Cells s′ t′ G
cells-keep {al} G p q = cells-under (current-frame al) G (inj₁ refl) (λ g m _ → p g m) (λ g m _ → q g m)

-- ★ a push
cells-push : ∀ {al A s t} (G : Grown al A) x → NS x → Cells s t G
           → Cells (writeLocToStack s (next A) 0 x) (writeLocToStack t (next A) 0 x) (more G)
cells-push {al} {A} {s} {t} G x n c =
  (x , stack-same s (next A) 0 x , stack-same t (next A) 0 x , n)
  , cells-under (current-frame al) G (inj₁ refl) (λ g _ u → stack-frame s (next A) 0 x g 0 (≺-≢ (to u)))
                (λ g _ u → stack-frame t (next A) 0 x g 0 (≺-≢ (to u))) c
  where
    to : ∀ {g} → Frames.cur A ≼ g → next A ≺ g
    to (inj₁ refl) = next-≺ A
    to (inj₂ m)    = ≺-trans (next-≺ A) m

-- ★ a pop: its word, and those left
cells-pop : ∀ {al A s t} (G : Grown al A) → Cells s t (more G) → Cell s t (next A) × Cells s t G
cells-pop G c = c
