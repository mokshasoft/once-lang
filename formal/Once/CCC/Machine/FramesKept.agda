-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Machine.FramesKept — WHAT EVERY LIVE FRAME KEEPS (plan 0.111 S4).
--
-- A frame of the flat machine is made by shifting a live one down (a call by
-- its one word, an entry by its slots) or is a live one again (a return). So a
-- property of a frame and its slots that a shift keeps (`Shifts`) holds of every
-- live frame at every state of a run that starts with it.
------------------------------------------------------------------------

open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics)

module Once.CCC.Machine.FramesKept {FS : FrameSemantics} where

open import Data.Bool.Base using (Bool; true; false)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; suc; _≤_; z≤n)
open import Data.Nat.Properties using (≤-refl)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; cong; subst)
open import Once.Type using (fits-int; fits-float)
open import Once.Memory.HeapAddress using (sucHL)
open import Once.CCC.Machine.SMCore
import Once.CCC.Machine.ListOpKeeps
import Once.CCC.Machine.PushPop as PP
open import Once.CCC.Machine.Locations using (AtStack; AtDynamic)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open FrameSemantics FS using (Frame; shift-frame)
open FlatMachine {FS}
open FlatState using (floc; fret; fclosure; falloc)
open AllocState using (current-frame; frame-slots; saved-frames)
open LocState using (regs; heapMem)
open AbstractExec {FS} using (exec-abstract)

-- the live frames, innermost first, each with its slots
frames : AllocState {FS} → List (Frame × ℕ)
frames a = (current-frame a , frame-slots a) ∷ saved-frames a

-- a property of a frame and its slots that a shift keeps: shifted down by `n`
-- words, with at most those as its slots
Shifts : (Frame × ℕ → Set) → Set
Shifts Q = ∀ f b n m → m ≤ n → Q (f , b) → Q (shift-frame f n , m)

-- a straight instruction keeps the frames
frames-ea : ∀ (i : AbstractInstr) s (a : AllocState {FS}) → frames (proj₂ (exec-abstract i s a)) ≡ frames a
frames-ea (instr-load _ _) s a = refl
frames-ea (instr-store _ _) s a = refl
frames-ea instr-call-closure s a = refl
frames-ea (instr-sigop si) s a = refl
frames-ea instr-save-closure-reg s a = refl
frames-ea (instr-alloc-heap ar n) s a = refl
frames-ea (instr-reg-op r) s a = refl
frames-ea (instr-ctrl c) s a = refl
frames-ea (instr-free-heap n) s a = refl
frames-ea (instr-free-chain n cf cl) s a =
  cong frames (proj₂ (AbstractExec.chain-alloc {FS} _ (suc (AllocState.next-heap-ref a)) (readReg (regs s) cf) (readReg (regs s) cl) s a))
frames-ea (instr-room k) s a = refl
frames-ea (instr-list k) s a = Once.CCC.Machine.ListOpKeeps.list-keepsᵃ frames (λ _ _ _ → refl) k s a

module Keep (Q : Frame × ℕ → Set) (sh : Shifts Q) where

  Live : FlatState → Set
  Live fs = All Q (frames (falloc fs))

  straight-live : ∀ i fs → Live fs → Live (flat-step-straight i fs)
  straight-live i fs L =
    straight-keeps Live i fs (subst (All Q) (sym (frames-ea i (floc fs) (falloc fs))) L) L

  thunk-live : ∀ b fs → Live fs → Live (do-thunk b fs)
  thunk-live b fs (q ∷ L) = sh _ _ b b ≤-refl q ∷ L

  call-live : ∀ (mj : Maybe ℕ) fs → Live fs → Live (do-call-at mj fs)
  call-live (just _) fs (q ∷ L) = sh _ _ 1 0 z≤n q ∷ q ∷ L
  call-live nothing  fs L       = L

  leave-live : ∀ (fr : List (Frame × ℕ)) (a : AllocState {FS}) → All Q fr → All Q (frames a) → All Q (frames (leave-frame-aux fr a))
  leave-live []        a _       L = L
  leave-live (_ ∷ _)   a L       _ = L

  ret-live : ∀ b rl fs → Live fs → Live (do-ret b rl fs)
  ret-live b rl fs (q ∷ L) =
    do-ret-keeps Live b rl fs (q ∷ L) (λ _ _ _ _ → leave-live (saved-frames (falloc fs)) (falloc fs) L (q ∷ L))

  -- a word pushed enters a frame of that one slot; a word popped leaves it
  push-live : ∀ v fs → Live fs → Live (push-word v fs)
  push-live v fs (q ∷ L) = sh _ _ 1 1 ≤-refl q ∷ q ∷ L

  pop-live : ∀ r fs → Live fs → Live (do-pop r fs)
  pop-live r fs (q ∷ L) =
    PP.pop-keeps Live r fs (λ _ → leave-live (saved-frames (falloc fs)) (falloc fs) L (q ∷ L)) (q ∷ L)

  jump-live : ∀ (mj : Maybe ℕ) fs → Live fs → Live (do-jump mj fs)
  jump-live (just _) fs L = L
  jump-live nothing  fs L = L

  branch-live : ∀ t (mj : Maybe ℕ) fs → Live fs → Live (do-branch-at t mj fs)
  branch-live true  mj fs L = jump-live mj fs L
  branch-live false mj fs L = L

  test-live : ∀ (mb : Maybe Bool) n prog fs → Live fs → Live (do-branch-test mb n prog fs)
  test-live (just t) n prog fs L = branch-live t (find-label prog n) fs L
  test-live nothing  n prog fs L = L

  nz-live : ∀ (v : StoredValue FS) fs → Live fs → Live (do-nz v fs)
  nz-live (SV-Lit fits-int _)   fs L = straight-live (instr-reg-op out-nz) fs L
  nz-live (SV-Lit fits-float _) fs L = L
  nz-live (SV-Tag _)            fs L = L
  nz-live (SV-Ptr _)            fs L = L
  nz-live (SV-Code _)           fs L = L

  code-live : ∀ prog (mv : Maybe (StoredValue FS)) fs → Live fs → Live (do-call-code prog mv fs)
  code-live prog (just (SV-Code ℓ))  fs L = call-live (find-thunk prog ℓ) fs L
  code-live prog (just (SV-Tag _))   fs L = L
  code-live prog (just (SV-Lit _ _)) fs L = L
  code-live prog (just (SV-Ptr _))   fs L = L
  code-live prog nothing             fs L = L

  sv-live : ∀ prog (v : StoredValue FS) fs → Live fs → Live (do-call-sv prog v fs)
  sv-live prog (SV-Ptr (AtDynamic hl)) fs L = code-live prog (heapMem (floc fs) (sucHL hl)) fs L
  sv-live prog (SV-Ptr (AtStack _ _))  fs L = L
  sv-live prog (SV-Tag _)              fs L = L
  sv-live prog (SV-Lit _ _)            fs L = L
  sv-live prog (SV-Code _)             fs L = L

  -- ONE STEP keeps it
  step-live : ∀ (i : AbstractInstr) prog fs → Live fs → Live (flat-exec-instr i prog fs)
  step-live (instr-load src r)  prog fs L = straight-live (instr-load src r) fs L
  step-live (instr-store r pl)  prog fs L = straight-live (instr-store r pl) fs L
  step-live (instr-ctrl (c-label _))     prog fs L = L
  step-live (instr-ctrl (c-entry _ b))   prog fs L = thunk-live b fs L
  step-live (instr-ctrl (c-start b rsv)) prog fs L = thunk-live b fs L
  step-live (instr-ctrl c-leave)         prog fs L = L
  step-live (instr-ctrl (c-call-fn f))   prog fs L = call-live (find-fn prog f) fs L
  step-live (instr-ctrl (c-ret b))       prog fs L = ret-live b (fret fs) fs L
  step-live (instr-ctrl (c-jmp n))       prog fs L = jump-live (find-label prog n) fs L
  step-live (instr-ctrl (c-branch-tag-zero n)) prog fs L = test-live (tag-test (flat-read-tag (falloc fs) (floc fs))) n prog fs L
  step-live (instr-ctrl (c-branch-reg r z n))  prog fs L = test-live (polar z (reg-test (falloc fs) (floc fs) r)) n prog fs L
  step-live instr-call-closure     prog fs L = sv-live prog (fclosure fs) fs L
  step-live instr-save-closure-reg prog fs L = save-keeps Live (regRd (floc fs) Input1) fs L L
  step-live (instr-sigop si)       prog fs L = straight-live (instr-sigop si) fs L
  step-live (instr-alloc-heap ar n)   prog fs L = straight-live (instr-alloc-heap ar n) fs L
  step-live (instr-reg-op out-nz)  prog fs L = nz-live (readReg (regs (floc fs)) Output) fs L
  step-live (instr-reg-op out-z)   prog fs L = straight-live (instr-reg-op out-z) fs L
  step-live (instr-reg-op (r-dead d₀))   prog fs L = straight-live (instr-reg-op (r-dead d₀)) fs L
  step-live (instr-reg-op (r-sigop si as d)) prog fs L = straight-live (instr-reg-op (r-sigop si as d)) fs L
  step-live (instr-free-heap n)    prog fs L = straight-live (instr-free-heap n) fs L
  step-live (instr-free-chain n cf cl)   prog fs L = straight-live (instr-free-chain n cf cl) fs L
  step-live (instr-room n)         prog fs L = straight-live (instr-room n) fs L
  step-live (instr-ctrl (c-push r))      prog fs L = PP.push-keeps Live r fs (λ v _ → push-live v fs L) L
  step-live (instr-ctrl (c-keep r))      prog fs L = PP.push-keeps Live r fs (λ v _ → push-live v fs L) L
  step-live (instr-ctrl (c-push-at r k)) prog fs L = PP.push-at-keeps Live r k fs (λ v _ → push-live v fs L) L L
  step-live (instr-ctrl (c-pop r))       prog fs L = pop-live r fs L
  step-live (instr-ctrl (c-call-top f))  prog fs L = call-live (find-fn prog f) fs L
  step-live (instr-reg-op (r-bit d₀))    prog fs L = straight-live (instr-reg-op (r-bit d₀)) fs L
  step-live (instr-list k)               prog fs L = straight-live (instr-list k) fs L
