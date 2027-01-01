-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.FramedPush — plan 0.159 step 4a (3e): A PUSH AND A POP MOVE THE PUSHED FRAMES ALONE. The state of a
-- function that pushes and has a frame is `onto A fs` (`FramedStep`): `fs` its state with nothing pushed, `A` its frames with
-- the pushed ones on. `Grown`: the frames a function has on, its own first, each push one below; from it that every frame live
-- without them is live with them (`above`) and that a push's frame is new. A push writes its word below every frame of `fs` and
-- steps past (`pushed-onto`); a pop reads that word and steps past (`popped-onto`), back at the frames before the push (`back`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics)

module Once.LinCore.VCode.Emit.FramedPush (fmt : TargetNum) {FS : FrameSemantics} where

open import Data.Nat.Base using (ℕ; suc; _<ᵇ_; s≤s; z≤n)
open import Data.Bool.Base using (true; false; _∨_)
open import Data.List.Base using (List; []; _∷_)
open import Data.Empty using (⊥-elim)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (yes; no; Dec)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; refl; sym; trans; cong)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.LinCore.VCode.Emit.FramedStep fmt {FS} using (Frames; frames; module Frames; ontoA; onto)
open import Once.LinCore.VCode.Emit.FramedGate fmt {FS} using (Above; above-push)
open FrameSemantics FS using (Frame; _≟F_; _≺_; ≺-irrefl; ≺-trans; shift-frame; shift-≺)
open ExecFinal {FS} using (live-frames; in-window)
open MemOps {FS} using (writeLocToStack)
open FlatMachine {FS} using (FlatState; module FlatState; push-word; pop-at; pop-mem; by-push)
open FlatState using (floc; falloc; fpc)
open LocState using (stackMem)
open AllocState using (current-frame; frame-slots; saved-frames; marks)

-- the frames of a state: nothing pushed
own : AllocState {FS} → Frames
own al = frames (current-frame al) (frame-slots al) (saved-frames al) (marks al)

-- a slot of the current frame is live
own-in : ∀ (al : AllocState {FS}) j → (j <ᵇ frame-slots al) ≡ true → in-window (live-frames al) (current-frame al) j ≡ true
own-in al j lt = at (current-frame al ≟F current-frame al)
  where
    at : ∀ (d : Dec (current-frame al ≡ current-frame al)) → win-pick d (j <ᵇ frame-slots al) (in-window (saved-frames al) (current-frame al) j) ≡ true
    at (yes refl) = cong (_∨ in-window (saved-frames al) (current-frame al) j) lt
    at (no ne)    = ⊥-elim (ne refl)

-- one word more pushed
over : Frames → Frames
over A = frames (shift-frame (Frames.cur A) 1) 1 ((Frames.cur A , Frames.slots A) ∷ Frames.saved A) (false ∷ Frames.how A)

-- ★ the frames on, by the pushes made since nothing was
data Grown (al : AllocState {FS}) : Frames → Set where
  none : Grown al (own al)
  more : ∀ {A} → Grown al A → Grown al (over A)

-- at or above
_≼_ : Frame → Frame → Set
f ≼ g = g ≡ f ⊎ f ≺ g

-- every live frame at or above the current one (`SuspendedCallers.Chain`'s order)
Lowest : AllocState {FS} → Set
Lowest al = ∀ f j → in-window (live-frames al) f j ≡ true → current-frame al ≼ f

-- ★ the order as the run keeps it: each saved frame above the one before (a call and a push add one below, a return and a pop
-- take one off; the callers' chain orders its own frames alone, not those under `main`'s)
data Asc : Frame → List (Frame × ℕ) → Set where
  end  : ∀ {g} → Asc g []
  step : ∀ {g f n sv} → g ≺ f → Asc f sv → Asc g ((f , n) ∷ sv)

private
  ≼-≺ : ∀ {f g h} → f ≺ g → g ≼ h → f ≺ h
  ≼-≺ l (inj₁ refl) = l
  ≼-≺ l (inj₂ m)    = ≺-trans l m

  asc-in : ∀ {g sv} → Asc g sv → ∀ f j → in-window sv f j ≡ true → g ≺ f
  asc-in end f j ()
  asc-in (step {g} {h} {n} {sv} l a) f j w = at (h ≟F f) w
    where
      at : ∀ (d : Dec (h ≡ f)) → win-pick d (j <ᵇ n) (in-window sv f j) ≡ true → g ≺ f
      at (yes refl) _ = l
      at (no _)     q = ≺-trans l (asc-in a f j q)

low-asc : ∀ al → Asc (current-frame al) (saved-frames al) → Lowest al
low-asc al a f j w = at (current-frame al ≟F f) w
  where
    at : ∀ (d : Dec (current-frame al ≡ f)) → win-pick d (j <ᵇ frame-slots al) (in-window (saved-frames al) f j) ≡ true → current-frame al ≼ f
    at (yes e) _ = inj₁ (sym e)
    at (no _)  q = inj₂ (asc-in a f j q)

private
  below : ∀ f → shift-frame f 1 ≺ f
  below f = shift-≺ f 1 (s≤s z≤n)

  new : ∀ {f g} → f ≼ g → shift-frame f 1 ≺ g
  new {f} = ≼-≺ (below f)

  ≺-≢ : ∀ {f g} → f ≺ g → f ≢ g
  ≺-≢ l refl = ≺-irrefl l

-- the frames pushed lie below every frame live without them
low : ∀ {al A} → Lowest al → Grown al A → ∀ f j → in-window (live-frames al) f j ≡ true → Frames.cur A ≼ f
low L none     f j w = L f j w
low L (more G) f j w = inj₂ (new (low L G f j w))

-- ★ …so each of those is live with them
above : ∀ {al A} → Lowest al → Grown al A → Above A al
above      L none         f j w = w
above {al} L (more {A} G) = above-push {A} {al} (shift-frame (Frames.cur A) 1) 1 false (λ f j w → ≺-≢ (new (low L G f j w))) (above L G)

-- ★ A PUSH: the word written below, the state without the pushed frames past it
pushed : Frames → StoredValue FS → FlatState → FlatState
pushed A x fs = record fs { floc = writeLocToStack (floc fs) (shift-frame (Frames.cur A) 1) 0 x ; fpc = suc (fpc fs) }

pushed-onto : ∀ A x fs → push-word x (onto A fs) ≡ onto (over A) (pushed A x fs)
pushed-onto A x fs = refl

-- ★ A POP: the word read there, the state without the pushed frames past it
popped : Frames → AbstractReg → FlatState → FlatState
popped A r fs = record fs { floc = pop-mem r (stackMem (floc fs) (shift-frame (Frames.cur A) 1) 0) (floc fs) ; fpc = suc (fpc fs) }

popped-onto : ∀ A r fs → pop-at true r (onto (over A) fs) ≡ onto A (popped A r fs)
popped-onto A r fs = refl

-- ★ a pop's gate passed (the frame in force a pushed one): a push was made, where the function's own frame is no pushed one
back : ∀ {al A} → Grown al A → by-push (saved-frames al) (marks al) ≡ false → by-push (Frames.saved A) (Frames.how A) ≡ true
     → Σ Frames λ B → Grown al B × A ≡ over B
back none         n p = ⊥-elim (f≢t (trans (sym n) p))
  where
    f≢t : false ≢ true
    f≢t ()
back (more {A} G) n p = A , G , refl
