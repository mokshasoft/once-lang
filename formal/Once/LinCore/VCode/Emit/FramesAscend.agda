-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.FramesAscend — plan 0.159 step 4a (3e): ★ THE SAVED FRAMES IN ORDER (`FramedPush.Asc`), each above the one
-- under it, kept by every step of the flat machine (`asc-chain`): the calls, the entries and the pushes go below the current
-- frame, the returns and the pops go back to the one saved last, and no other instruction moves a frame.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics)

module Once.LinCore.VCode.Emit.FramesAscend (fmt : TargetNum) {FS : FrameSemantics} where

open import Data.Nat.Base using (ℕ; suc; _≡ᵇ_; s≤s; z≤n)
open import Data.Bool.Base using (Bool; true; false; _∧_)
open import Data.List.Base using (List; []; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; subst₂; cong)
open import Once.CCC.Machine.SMCore
import Once.CCC.Machine.SMPrimitives
open import Once.CCC.Machine.Locations using (AtStack; AtDynamic)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open import Once.Type using (fits-int; fits-float)
open import Once.LinCore.VCode.Emit.FramedPush fmt {FS} using (Asc; end; step)
open import Once.LinCore.VCode.Emit.Frames {FS} using (step-saved)
open Once.CCC.Machine.SMPrimitives.InstrPrimitives {FS} using (exec-abstract-preserves-frame)
open import Once.Memory.HeapAddress using (sucHL)
open FrameSemantics FS using (Frame; shift-≺; shift-below)
open FlatMachine {FS}
open FlatStepsAPI {FS} using (FlatSteps; []; _∷_)
open FlatState
open AllocState using (current-frame; saved-frames; frame-slots; marks)
open LocState using (regs; heapMem; stackMem)

-- ★ a state's
AscF : FlatState → Set
AscF fs = Asc (current-frame (falloc fs)) (saved-frames (falloc fs))

private
  step-cur : ∀ i fs → current-frame (falloc (flat-step-straight i fs)) ≡ current-frame (falloc fs)
  step-cur i fs = go (gate-ok i (floc fs) (falloc fs))
    where
      go : ∀ c → current-frame (falloc (straight-at c i fs)) ≡ current-frame (falloc fs)
      go true  = exec-abstract-preserves-frame i (floc fs) (falloc fs)
      go false = refl

  straight : ∀ i fs → AscF fs → AscF (flat-step-straight i fs)
  straight i fs a = subst₂ Asc (sym (step-cur i fs)) (sym (cong proj₁ (step-saved i fs))) a

  lower : ∀ {g sv} n → Asc g sv → Asc (FrameSemantics.shift-frame FS g n) sv
  lower n end        = end
  lower n (step l a) = step (shift-below n l) a

  under-it : ∀ {g n sv} → Asc g sv → Asc (FrameSemantics.shift-frame FS g 1) ((g , n) ∷ sv)
  under-it a = step (shift-≺ _ 1 (s≤s z≤n)) a

  leave : ∀ al → Asc (current-frame al) (saved-frames al) → Asc (current-frame (leave-frame al)) (saved-frames (leave-frame al))
  leave al a = go (saved-frames al) refl a
    where
      go : ∀ sv → saved-frames al ≡ sv → Asc (current-frame al) sv → Asc (current-frame (leave-frame-aux sv al)) (saved-frames (leave-frame-aux sv al))
      go []       e a          = subst₂ Asc refl (sym e) a
      go (_ ∷ _)  e (step _ a) = a

  call-at : ∀ j fs → AscF fs → AscF (do-call-at j fs)
  call-at (just _) fs a = under-it a
  call-at nothing  fs a = a

  call-code : ∀ t v fs → AscF fs → AscF (do-call-code t v fs)
  call-code t (just (SV-Code ℓ))  fs a = call-at (find-thunk t ℓ) fs a
  call-code t (just (SV-Tag _))   fs a = a
  call-code t (just (SV-Lit _ _)) fs a = a
  call-code t (just (SV-Ptr _))   fs a = a
  call-code t nothing             fs a = a

  call-sv : ∀ t v fs → AscF fs → AscF (do-call-sv t v fs)
  call-sv t (SV-Ptr (AtDynamic hl)) fs a = call-code t (heapMem (floc fs) (sucHL hl)) fs a
  call-sv t (SV-Ptr (AtStack _ _))  fs a = a
  call-sv t (SV-Tag _)              fs a = a
  call-sv t (SV-Lit _ _)            fs a = a
  call-sv t (SV-Code _)             fs a = a

  ret-at : ∀ b rs fs → AscF fs → AscF (do-ret b rs fs)
  ret-at b []       fs a = a
  ret-at b (p ∷ rs) fs a = go (by-call (marks (falloc fs)) ∧ (b ≡ᵇ frame-slots (falloc fs)))
    where
      go : ∀ c → AscF (ret-land c p rs fs)
      go true  = leave (falloc fs) a
      go false = a

  push : ∀ t w fs → AscF fs → AscF (push-if t w fs)
  push (just true)  w        fs a = a
  push (just false) (just v) fs a = under-it a
  push (just false) nothing  fs a = a
  push nothing      w        fs a = a

  pop : ∀ b r fs → AscF fs → AscF (pop-at b r fs)
  pop true  r fs a = leave (falloc fs) a
  pop false r fs a = a

  jump : ∀ j fs → AscF fs → AscF (do-jump j fs)
  jump (just _) fs a = a
  jump nothing  fs a = a

  branch : ∀ b l t fs → AscF fs → AscF (do-branch-test b l t fs)
  branch (just true)  l t fs a = jump (find-label t l) fs a
  branch (just false) l t fs a = a
  branch nothing      l t fs a = a

  nz : ∀ v fs → AscF fs → AscF (do-nz v fs)
  nz (SV-Lit fits-int _)   fs a = straight (instr-reg-op out-nz) fs a
  nz (SV-Lit fits-float _) fs a = a
  nz (SV-Tag _)            fs a = a
  nz (SV-Ptr _)            fs a = a
  nz (SV-Code _)           fs a = a

  save : ∀ b fs → AscF fs → AscF (save-closure-at b fs)
  save true  fs a = a
  save false fs a = a

-- ★ one instruction
asc-step : ∀ i t fs → AscF fs → AscF (flat-exec-instr i t fs)
asc-step (instr-ctrl (c-label _))             t fs a = a
asc-step (instr-ctrl (c-entry _ b))           t fs a = lower b a
asc-step (instr-ctrl (c-start b _))           t fs a = lower b a
asc-step (instr-ctrl c-leave)                 t fs a = a
asc-step (instr-ctrl (c-call-fn f))           t fs a = call-at (find-fn t f) fs a
asc-step (instr-ctrl (c-ret b))               t fs a = ret-at b (fret fs) fs a
asc-step (instr-ctrl (c-push r))              t fs a = push (just false) (opndWord (floc fs) (ro-reg r)) fs a
asc-step (instr-ctrl (c-pop r))               t fs a = pop (pop-ok r (falloc fs)) r fs a
asc-step (instr-ctrl (c-push-at r k))         t fs a = push (reg-test (falloc fs) (floc fs) (cd-mem r k)) (opndWord (floc fs) (ro-at r k)) fs a
asc-step (instr-ctrl (c-keep r))              t fs a = push (just false) (opndWord (floc fs) (ro-reg r)) fs a
asc-step (instr-ctrl (c-call-top f))          t fs a = call-at (find-fn t f) fs a
asc-step (instr-ctrl (c-jmp n))               t fs a = jump (find-label t n) fs a
asc-step (instr-ctrl (c-branch-tag-zero n))   t fs a = branch (tag-test (flat-read-tag (falloc fs) (floc fs))) n t fs a
asc-step (instr-ctrl (c-branch-reg r z n))    t fs a = branch (polar z (reg-test (falloc fs) (floc fs) r)) n t fs a
asc-step instr-call-closure                   t fs a = call-sv t (fclosure fs) fs a
asc-step instr-save-closure-reg               t fs a = save (regRd (floc fs) Input1) fs a
asc-step (instr-reg-op out-nz)                t fs a = nz (readReg (regs (floc fs)) Output) fs a
asc-step (instr-reg-op out-z)                 t fs a = straight (instr-reg-op out-z) fs a
asc-step (instr-reg-op (r-dead d))            t fs a = straight (instr-reg-op (r-dead d)) fs a
asc-step (instr-reg-op (r-bit d))             t fs a = straight (instr-reg-op (r-bit d)) fs a
asc-step (instr-reg-op (r-sigop s as d))      t fs a = straight (instr-reg-op (r-sigop s as d)) fs a
asc-step (instr-load o r)                     t fs a = straight (instr-load o r) fs a
asc-step (instr-store r p)                    t fs a = straight (instr-store r p) fs a
asc-step (instr-sigop s)                      t fs a = straight (instr-sigop s) fs a
asc-step (instr-alloc-heap r n)               t fs a = straight (instr-alloc-heap r n) fs a
asc-step (instr-free-heap n)                  t fs a = straight (instr-free-heap n) fs a
asc-step (instr-free-chain n f l)             t fs a = straight (instr-free-chain n f l) fs a
asc-step (instr-room n)                       t fs a = straight (instr-room n) fs a
asc-step (instr-list o)                       t fs a = straight (instr-list o) fs a

-- ★★ a chain
asc-chain : ∀ {t n fs fs′} → FlatSteps t n fs fs′ → AscF fs → AscF fs′
asc-chain []                                   a = a
asc-chain {t} (_∷_ {fs = fs} {i = i} _ rest) a = asc-chain rest (asc-step i t fs a)
