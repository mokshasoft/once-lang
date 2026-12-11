-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.ArchCorrectness.FlatCore.FrameBounds — WHERE THE LIVE FRAMES
-- OF A RUN ARE (plan 0.111 S4): each at a whole word, its slots ending at or
-- below the Host's stack pointer (or it starts at 0, which no frame of a run
-- above the heap does). So a live slot is a word of the program's stack, which
-- an external callee keeps (`Spec.ABI.Call.Frame.memory`).
------------------------------------------------------------------------

open import Data.Nat.Base using (ℕ)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics)
open FrameSemantics using (frame-word)
open import Once.Spec.Name using (CanonicalName)

module Once.Adequacy.ArchCorrectness.FlatCore.FrameBounds (o : CanonicalName)
  (FS : FrameSemantics) (slot-size : ℕ) (word-eq : frame-word FS ≡ slot-size) where

open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Base using ([])
open import Data.Nat.Base using (_+_; _*_; _∸_; _≤_)
open import Data.Nat.Properties using (*-assoc; *-distribʳ-∸; *-monoˡ-≤; +-monoʳ-≤; m∸n+n≡m; m≤n⇒m∸n≡0; m+n≤o⇒m≤o; ≤-trans; ≤-reflexive; ≤-total; +-identityʳ)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core using (refl; sym; trans; cong; subst)
open FrameSemantics FS using (Frame; frame-base; shift-frame; shift-base)
open import Once.CCC.Machine.SMCore using (module AllocState)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open FlatMachine {FS} using (FlatState; module FlatState)
open FlatState using (falloc)
open AllocState using (frame-slots)
open import Once.CCC.Machine.FramesKept {FS} using (Shifts; frames; module Keep)
open import Once.Adequacy.ArchCorrectness.FlatCore.RunContext o FS slot-size word-eq
  using (Reachable; reach-start; reach-step; RunAt; module RunAt)
open import Once.Adequacy.ArchCorrectness.FlatCore.RunLow o FS slot-size word-eq using (RunLow; mkRunLow)

Slot : ℕ → Set
Slot a = Σ ℕ (λ k → a ≡ k * slot-size)

-- a frame and its slots, under the top `T` of the stack
In : ℕ → Frame × ℕ → Set
In T (f , b) = Slot (frame-base f) × (frame-base f ≡ 0 ⊎ frame-base f + b * slot-size ≤ T)

base≤ : ∀ {T} x b → (x ≡ 0 ⊎ x + b * slot-size ≤ T) → x ≡ 0 ⊎ x ≤ T
base≤ x b (inj₁ z) = inj₁ z
base≤ x b (inj₂ l) = inj₂ (m+n≤o⇒m≤o x l)

private
  slot-∸ : ∀ {a} n → Slot a → Slot (a ∸ n * slot-size)
  slot-∸ n (k , refl) = k ∸ n , sym (*-distribʳ-∸ slot-size k n)

  -- shifted down by `n` words, with `m ≤ n` of them its slots
  down : ∀ {T} x n m → m ≤ n → (x ≡ 0 ⊎ x ≤ T)
       → (x ∸ n * slot-size ≡ 0) ⊎ ((x ∸ n * slot-size) + m * slot-size ≤ T)
  down x n m le (inj₁ refl) = inj₁ (m≤n⇒m∸n≡0 {0} {n * slot-size} _≤_.z≤n)
  down x n m le (inj₂ xT)   = pick (≤-total x (n * slot-size))
    where
      pick : (x ≤ n * slot-size) ⊎ (n * slot-size ≤ x) → _
      pick (inj₁ x≤) = inj₁ (m≤n⇒m∸n≡0 x≤)
      pick (inj₂ ≤x) = inj₂ (≤-trans (+-monoʳ-≤ (x ∸ n * slot-size) (*-monoˡ-≤ slot-size le))
                                     (≤-trans (≤-reflexive (m∸n+n≡m ≤x)) xT))

  base-at : ∀ f n → frame-base (shift-frame f n) ≡ frame-base f ∸ n * slot-size
  base-at f n = trans (shift-base f n) (cong (λ w → frame-base f ∸ n * w) word-eq)

in-shifts : ∀ T → Shifts (In T)
in-shifts T f b n m le (sl , bd) =
    subst Slot (sym (base-at f n)) (slot-∸ n sl)
  , subst (λ x → x ≡ 0 ⊎ x + m * slot-size ≤ T) (sym (base-at f n)) (down (frame-base f) n m le (base≤ (frame-base f) b bd))

-- THE LIVE FRAMES of a state, under the base of some frame (the start's)
FramesIn : FlatState → Set
FramesIn fs = Σ Frame (λ top → All (In (frame-base top)) (frames (falloc fs)))

reach-frames : ∀ {prog fs} → Reachable prog 0 fs → FramesIn fs
reach-frames (reach-start fs (_ , _ , _ , nf , _ , _ , _ , _ , _ , _ , _ , sl) b0 _) =
    AllocState.current-frame (falloc fs)
  , (whole (Data.Nat.Base.suc (FrameSemantics.frame-align FS)) sl , inj₂ (≤-reflexive (trans (cong (λ b → base + b * slot-size) b0) (+-identityʳ base))))
    ∷ subst (All (In base)) (sym nf) []
  where
    base = frame-base (AllocState.current-frame (falloc fs))
    -- aligned, so at a whole word
    whole : ∀ {x} m → Σ ℕ (λ k → x ≡ k * (m * slot-size)) → Slot x
    whole m (k , e) = k * m , trans e (sym (*-assoc k m slot-size))
reach-frames {prog} (reach-step i fs r _ _) =
  let (top , L) = reach-frames r in top , Keep.step-live (In (frame-base top)) (in-shifts (frame-base top)) i prog fs L

-- …and of the lowered image's run (its lift moves the pcs alone)
run-frames : ∀ {prog fs} → RunLow prog fs → FramesIn fs
run-frames (mkRunLow src fs₀ p _ r refl _) = reach-frames (RunAt.run-reach r)
