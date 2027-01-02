-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Machine.FrameStep — HOW ONE STEP MOVES THE FRAMES (plan 0.111 S4):
-- it keeps them, or makes one by a call (one word below the caller's), or
-- deepens the one a call made (an entry's reservation), or returns to the
-- caller's. One case split, read by every invariant of the frames of a run
-- (`FlatCore.FrameBounds`, `FlatCore.FrameAlign`).
------------------------------------------------------------------------

open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics)

module Once.CCC.Machine.FrameStep {FS : FrameSemantics} where

open import Data.Bool.Base using (Bool; true; false)
open import Data.List.Base using (List; []; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Product.Base using (_×_; _,_; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; cong)
open import Once.Type using (fits-int; fits-float)
open import Once.Memory.HeapAddress using (sucHL)
open import Once.CCC.Machine.SMCore
import Once.CCC.Machine.ListOpKeeps
import Once.CCC.Machine.PushPop as PP
open import Once.CCC.Machine.Locations using (AtStack; AtDynamic)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open FrameSemantics FS using (Frame; shift-frame)
open FlatMachine {FS}
open FlatState using (floc; fret; fclosure; falloc; flink)
open AllocState using (current-frame; frame-slots; saved-frames)
open LocState using (regs; heapMem)
open AbstractExec {FS} using (exec-abstract)

-- the live frames, innermost first, each with its slots
frames : AllocState {FS} → List (Frame × ℕ)
frames a = (current-frame a , frame-slots a) ∷ saved-frames a

-- an instruction that reserves a frame's slots
data Enters : AbstractInstr → ℕ → Set where
  e-entry : ∀ {m b} → Enters (instr-ctrl (c-entry m b)) b
  e-start : ∀ {b r} → Enters (instr-ctrl (c-start b r)) b

-- an instruction that calls
data Calls : AbstractInstr → Set where
  c-clos : Calls instr-call-closure
  c-fn   : ∀ {f} → Calls (instr-ctrl (c-call-fn f))
  c-top  : ∀ {f} → Calls (instr-ctrl (c-call-top f))

-- an instruction that pushes a word (plan 0.159)
data Pushes : AbstractInstr → Set where
  p-push : ∀ {r} → Pushes (instr-ctrl (c-push r))
  p-keep : ∀ {r} → Pushes (instr-ctrl (c-keep r))
  p-at   : ∀ {r k} → Pushes (instr-ctrl (c-push-at r k))

data FrameStep (i : AbstractInstr) (fs fs′ : FlatState) : Set where
  kept     : frames (falloc fs′) ≡ frames (falloc fs) → flink fs′ ≡ flink fs → FrameStep i fs fs′
  called   : Calls i → frames (falloc fs′) ≡ (shift-frame (current-frame (falloc fs)) 1 , 0) ∷ frames (falloc fs)
           → ∀ r → flink fs′ ≡ just r → FrameStep i fs fs′
  entered  : ∀ b → Enters i b → frames (falloc fs′) ≡ (shift-frame (current-frame (falloc fs)) b , b) ∷ saved-frames (falloc fs)
           → flink fs′ ≡ nothing → FrameStep i fs fs′
  returned : ∀ b → i ≡ instr-ctrl (c-ret b) → frames (falloc fs′) ≡ saved-frames (falloc fs) → flink fs′ ≡ flink fs → FrameStep i fs fs′
  pushed   : Pushes i → frames (falloc fs′) ≡ (shift-frame (current-frame (falloc fs)) 1 , 1) ∷ frames (falloc fs)
           → flink fs′ ≡ flink fs → FrameStep i fs fs′
  popped   : ∀ r → i ≡ instr-ctrl (c-pop r) → frames (falloc fs′) ≡ saved-frames (falloc fs) → flink fs′ ≡ flink fs → FrameStep i fs fs′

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

private
  straight : ∀ {i₀} i fs → FrameStep i₀ fs (flat-step-straight i fs)
  straight {i₀} i fs = straight-keeps (FrameStep i₀ fs) i fs (kept (frames-ea i (floc fs) (falloc fs)) refl) (kept refl refl)

  call : ∀ {i} → Calls i → ∀ (mj : Maybe ℕ) fs → FrameStep i fs (do-call-at mj fs)
  call ci (just _) fs = called ci refl _ refl
  call ci nothing  fs = kept refl refl

  jump : ∀ {i} (mj : Maybe ℕ) fs → FrameStep i fs (do-jump mj fs)
  jump (just _) fs = kept refl refl
  jump nothing  fs = kept refl refl

  branch : ∀ {i} t (mj : Maybe ℕ) fs → FrameStep i fs (do-branch-at t mj fs)
  branch true  mj fs = jump mj fs
  branch false mj fs = kept refl refl

  test : ∀ {i} (mb : Maybe Bool) n prog fs → FrameStep i fs (do-branch-test mb n prog fs)
  test (just t) n prog fs = branch t (find-label prog n) fs
  test nothing  n prog fs = kept refl refl

  nz : ∀ {i} (v : StoredValue FS) fs → FrameStep i fs (do-nz v fs)
  nz (SV-Lit fits-int _)   fs = straight (instr-reg-op out-nz) fs
  nz (SV-Lit fits-float _) fs = kept refl refl
  nz (SV-Tag _)            fs = kept refl refl
  nz (SV-Ptr _)            fs = kept refl refl
  nz (SV-Code _)           fs = kept refl refl

  code : ∀ {i} → Calls i → ∀ prog (mv : Maybe (StoredValue FS)) fs → FrameStep i fs (do-call-code prog mv fs)
  code ci prog (just (SV-Code ℓ))  fs = call ci (find-thunk prog ℓ) fs
  code ci prog (just (SV-Tag _))   fs = kept refl refl
  code ci prog (just (SV-Lit _ _)) fs = kept refl refl
  code ci prog (just (SV-Ptr _))   fs = kept refl refl
  code ci prog nothing             fs = kept refl refl

  closure : ∀ {i} → Calls i → ∀ prog (v : StoredValue FS) fs → FrameStep i fs (do-call-sv prog v fs)
  closure ci prog (SV-Ptr (AtDynamic hl)) fs = code ci prog (heapMem (floc fs) (sucHL hl)) fs
  closure ci prog (SV-Ptr (AtStack _ _))  fs = kept refl refl
  closure ci prog (SV-Tag _)              fs = kept refl refl
  closure ci prog (SV-Lit _ _)            fs = kept refl refl
  closure ci prog (SV-Code _)             fs = kept refl refl

  ret : ∀ b fs → FrameStep (instr-ctrl (c-ret b)) fs (do-ret b (fret fs) fs)
  ret b fs = do-ret-keeps (FrameStep (instr-ctrl (c-ret b)) fs) b (fret fs) fs (kept refl refl) (λ _ _ _ _ → leave (saved-frames (falloc fs)) refl)
    where
      leave : ∀ (fr : List (Frame × ℕ)) → saved-frames (falloc fs) ≡ fr → ∀ {p ps}
            → FrameStep (instr-ctrl (c-ret b)) fs (record fs { falloc = leave-frame-aux fr (falloc fs) ; fpc = p ; fret = ps })
      leave []      e = kept refl refl
      leave (_ ∷ _) e = returned b refl (sym e) refl

  push : ∀ {i} → Pushes i → ∀ r fs → FrameStep i fs (do-push r fs)
  push {i} p r fs = PP.push-keeps (FrameStep i fs) r fs (λ _ _ → pushed p refl refl) (kept refl refl)

  push-at : ∀ r k fs → FrameStep (instr-ctrl (c-push-at r k)) fs (do-push-at r k fs)
  push-at r k fs = PP.push-at-keeps (FrameStep (instr-ctrl (c-push-at r k)) fs) r k fs (λ _ _ → pushed p-at refl refl) (kept refl refl) (kept refl refl)

  pop : ∀ r fs → FrameStep (instr-ctrl (c-pop r)) fs (do-pop r fs)
  pop r fs = PP.pop-keeps (FrameStep (instr-ctrl (c-pop r)) fs) r fs (λ _ → leave (saved-frames (falloc fs)) refl) (kept refl refl)
    where
      leave : ∀ (fr : List (Frame × ℕ)) → saved-frames (falloc fs) ≡ fr → ∀ {l p}
            → FrameStep (instr-ctrl (c-pop r)) fs (record fs { floc = l ; falloc = leave-frame-aux fr (falloc fs) ; fpc = p })
      leave []      e = kept refl refl
      leave (_ ∷ _) e = popped r refl (sym e) refl

-- ★ the view
frame-step : ∀ (i : AbstractInstr) prog fs → FrameStep i fs (flat-exec-instr i prog fs)
frame-step (instr-load src r)  prog fs = straight (instr-load src r) fs
frame-step (instr-store r pl)  prog fs = straight (instr-store r pl) fs
frame-step (instr-ctrl (c-label _))     prog fs = kept refl refl
frame-step (instr-ctrl (c-entry _ b))   prog fs = entered b e-entry refl refl
frame-step (instr-ctrl (c-start b rsv)) prog fs = entered b e-start refl refl
frame-step (instr-ctrl c-leave)         prog fs = kept refl refl
frame-step (instr-ctrl (c-call-fn f))   prog fs = call c-fn (find-fn prog f) fs
frame-step (instr-ctrl (c-ret b))       prog fs = ret b fs
frame-step (instr-ctrl (c-jmp n))       prog fs = jump (find-label prog n) fs
frame-step (instr-ctrl (c-branch-tag-zero n)) prog fs = test (tag-test (flat-read-tag (falloc fs) (floc fs))) n prog fs
frame-step (instr-ctrl (c-branch-reg r z n))  prog fs = test (polar z (reg-test (falloc fs) (floc fs) r)) n prog fs
frame-step instr-call-closure     prog fs = closure c-clos prog (fclosure fs) fs
frame-step instr-save-closure-reg prog fs = save-keeps (FrameStep instr-save-closure-reg fs) (regRd (floc fs) Input1) fs (kept refl refl) (kept refl refl)
frame-step (instr-sigop si)       prog fs = straight (instr-sigop si) fs
frame-step (instr-alloc-heap ar n)   prog fs = straight (instr-alloc-heap ar n) fs
frame-step (instr-reg-op out-nz)  prog fs = nz (readReg (regs (floc fs)) Output) fs
frame-step (instr-reg-op out-z)   prog fs = straight (instr-reg-op out-z) fs
frame-step (instr-reg-op (r-dead d₀))   prog fs = straight (instr-reg-op (r-dead d₀)) fs
frame-step (instr-reg-op (r-sigop si as d)) prog fs = straight (instr-reg-op (r-sigop si as d)) fs
frame-step (instr-free-heap n)    prog fs = straight (instr-free-heap n) fs
frame-step (instr-free-chain n cf cl)   prog fs = straight (instr-free-chain n cf cl) fs
frame-step (instr-room n)         prog fs = straight (instr-room n) fs
frame-step (instr-ctrl (c-push r))      prog fs = push p-push r fs
frame-step (instr-ctrl (c-keep r))      prog fs = push p-keep r fs
frame-step (instr-ctrl (c-push-at r k)) prog fs = push-at r k fs
frame-step (instr-ctrl (c-pop r))       prog fs = pop r fs
frame-step (instr-ctrl (c-call-top f))  prog fs = call c-top (find-fn prog f) fs
frame-step (instr-reg-op (r-bit d₀))    prog fs = straight (instr-reg-op (r-bit d₀)) fs
frame-step (instr-list k)               prog fs = straight (instr-list k) fs
