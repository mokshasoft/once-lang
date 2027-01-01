-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.Lockstep — plan 0.159 step 4a (3e): TWO PROGRAMS ALIKE IN THEIR LABELS AND ENTRIES STEP AN
-- INSTRUCTION ALIKE, AND WHERE THE RUN GOES. The flat machine reads the program itself only to find a jump's label and a
-- call's entry, so an instruction that both programs have at the pc takes a state to the same state (`same`). `Next`: a step
-- that did not halt went on to the next instruction, to its label, into a function (a return address kept), or back to the
-- last return address. What a call's and a return's chain is carried by, where it is in functions emitted as they are
-- (`Emit.FramedLock`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Machine.Locations using (AtStack; AtDynamic)
open import Once.Memory.HeapAddress using (sucHL)

module Once.LinCore.VCode.Emit.Lockstep {FS : FrameSemantics} (C R : AbstractTrace) where

open import Data.Nat.Base using (ℕ; suc; _≡ᵇ_)
open import Data.Bool.Base using (true; false; _∧_)
open import Data.List.Base using (List; []; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Type using (fits-int; fits-float)
open import Once.CCC.Label using (LabelId; EntryId; e-fn)
open import Once.LinCore.VCode.Emit.Straight {FS} using (pc-step)
open import Once.LinCore.VCode.Emit.Frames {FS} using (step-fret)
open FlatMachine {FS} using (FlatState; module FlatState; flat-step-straight; flat-exec-instr; find-label; find-entry; do-jump; do-branch-test
                            ; do-call; do-call-at; do-call-sv; do-call-code; by-call; cp-fault; cp-enter; CallPost; callView; ret-land; do-ret; push-if; pop-at; do-nz
                            ; save-closure-at; reg-test; polar; tag-test; flat-read-tag; pop-ok)
open FlatState using (floc; falloc; fpc; fret; fclosure)
open LocState using (halted; regs; heapMem)
open AllocState using (marks; frame-slots)

-- the label an instruction may jump to
goes : AbstractInstr → Maybe LabelId
goes (instr-ctrl (c-jmp l))             = just l
goes (instr-ctrl (c-branch-tag-zero l)) = just l
goes (instr-ctrl (c-branch-reg _ _ l))  = just l
{-# CATCHALL #-}
goes _                                  = nothing

-- ★ where a step of `C` that did not halt went
data Next (i : AbstractInstr) (fs fs′ : FlatState) : Set where
  n-on   : fpc fs′ ≡ suc (fpc fs) → fret fs′ ≡ fret fs → Next i fs fs′
  n-lab  : ∀ l q → goes i ≡ just l → find-label C l ≡ just q → fpc fs′ ≡ q → fret fs′ ≡ fret fs → Next i fs fs′
  n-in   : ∀ e j → find-entry C e ≡ just j → fpc fs′ ≡ j → fret fs′ ≡ suc (fpc fs) ∷ fret fs → Next i fs fs′
  n-back : fret fs ≡ fpc fs′ ∷ fret fs′ → Next i fs fs′

record Alike (i : AbstractInstr) (fs : FlatState) : Set where
  constructor alike
  field
    same : flat-exec-instr i R fs ≡ flat-exec-instr i C fs
    next : halted (floc (flat-exec-instr i C fs)) ≡ false → Next i fs (flat-exec-instr i C fs)

private
  t≢f : true ≡ false → ⊥
  t≢f ()

-- ★ a return that did not halt went to the last return address
ret-back : ∀ b fs → halted (floc (do-ret b (fret fs) fs)) ≡ false → fret fs ≡ fpc (do-ret b (fret fs) fs) ∷ fret (do-ret b (fret fs) fs)
ret-back b fs = back (fret fs) refl
  where
    land : ∀ c p rl → fret fs ≡ p ∷ rl → halted (floc (ret-land c p rl fs)) ≡ false → fret fs ≡ fpc (ret-land c p rl fs) ∷ fret (ret-land c p rl fs)
    land true  p rl q _ = q
    land false p rl q h = ⊥-elim (t≢f h)
    back : ∀ rl → fret fs ≡ rl → halted (floc (do-ret b rl fs)) ≡ false → fret fs ≡ fpc (do-ret b rl fs) ∷ fret (do-ret b rl fs)
    back []       q h = ⊥-elim (t≢f h)
    back (p ∷ rl) q h = land (by-call (marks (falloc fs)) ∧ (b ≡ᵇ frame-slots (falloc fs))) p rl q h

-- a jump and a branch keep the return addresses
jump-fret : ∀ m fs → fret (do-jump m fs) ≡ fret fs
jump-fret (just _) fs = refl
jump-fret nothing  fs = refl

branch-fret : ∀ t l P fs → fret (do-branch-test t l P fs) ≡ fret fs
branch-fret (just true)  l P fs = jump-fret (find-label P l) fs
branch-fret (just false) l P fs = refl
branch-fret nothing      l P fs = refl

module _ (labels : ∀ l → find-label R l ≡ find-label C l) (entries : ∀ e → find-entry R e ≡ find-entry C e) where

  private
    -- a straight one
    str : ∀ {i} fs → (∀ prog → flat-exec-instr i prog fs ≡ flat-step-straight i fs) → Alike i fs
    str {i} fs e = alike (trans (e R) (sym (e C)))
      (λ h → subst (Next i fs) (sym (e C)) (n-on (pc-step i fs (subst (λ x → halted (floc x) ≡ false) (e C) h)) (step-fret i fs)))

    jump : ∀ {i} fs l m → goes i ≡ just l → find-label C l ≡ m → halted (floc (do-jump m fs)) ≡ false → Next i fs (do-jump m fs)
    jump fs l (just q) g e h = n-lab l q g e refl refl
    jump fs l nothing  g e h = ⊥-elim (t≢f h)

    branch : ∀ {i} fs l t → goes i ≡ just l → halted (floc (do-branch-test t l C fs)) ≡ false → Next i fs (do-branch-test t l C fs)
    branch fs l (just true)  g h = jump fs l (find-label C l) g refl h
    branch fs l (just false) g h = n-on refl refl
    branch fs l nothing      g h = ⊥-elim (t≢f h)

    branch-same : ∀ fs l t → do-branch-test t l R fs ≡ do-branch-test t l C fs
    branch-same fs l (just true)  = cong (λ m → do-jump m fs) (labels l)
    branch-same fs l (just false) = refl
    branch-same fs l nothing      = refl

    enter : ∀ {i} fs e m → find-entry C e ≡ m → halted (floc (do-call-at m fs)) ≡ false → Next i fs (do-call-at m fs)
    enter fs e (just j) q h = n-in e j q refl refl
    enter fs e nothing  q h = ⊥-elim (t≢f h)

    code-same : ∀ fs v → do-call-code R v fs ≡ do-call-code C v fs
    code-same fs (just (SV-Code ℓ))  = cong (λ m → do-call-at m fs) (entries _)
    code-same fs (just (SV-Tag _))   = refl
    code-same fs (just (SV-Lit _ _)) = refl
    code-same fs (just (SV-Ptr _))   = refl
    code-same fs nothing             = refl

    sv-same : ∀ fs v → do-call-sv R v fs ≡ do-call-sv C v fs
    sv-same fs (SV-Ptr (AtDynamic hl)) = code-same fs (heapMem (floc fs) (sucHL hl))
    sv-same fs (SV-Ptr (AtStack _ _))  = refl
    sv-same fs (SV-Tag _)              = refl
    sv-same fs (SV-Lit _ _)            = refl
    sv-same fs (SV-Code _)             = refl

    call : ∀ {i} fs → CallPost C fs → halted (floc (do-call C fs)) ≡ false → Next i fs (do-call C fs)
    call fs (cp-fault e)                h = ⊥-elim (t≢f (subst (λ x → halted (floc x) ≡ false) e h))
    call fs (cp-enter ℓ j hl _ _ q e) h = subst (Next _ fs) (sym e) (n-in _ j q refl refl)

    push : ∀ {i} fs t w → halted (floc (push-if t w fs)) ≡ false → Next i fs (push-if t w fs)
    push fs (just true)  w        h = n-on refl refl
    push fs (just false) (just v) h = n-on refl refl
    push fs (just false) nothing  h = ⊥-elim (t≢f h)
    push fs nothing      w        h = ⊥-elim (t≢f h)

    pop : ∀ {i} r fs b → halted (floc (pop-at b r fs)) ≡ false → Next i fs (pop-at b r fs)
    pop r fs true  h = n-on refl refl
    pop r fs false h = ⊥-elim (t≢f h)

    nz : ∀ fs v → halted (floc (do-nz v fs)) ≡ false → Next (instr-reg-op out-nz) fs (do-nz v fs)
    nz fs (SV-Lit fits-int _)   h = n-on (pc-step (instr-reg-op out-nz) fs h) (step-fret (instr-reg-op out-nz) fs)
    nz fs (SV-Lit fits-float _) h = ⊥-elim (t≢f h)
    nz fs (SV-Tag _)            h = ⊥-elim (t≢f h)
    nz fs (SV-Ptr _)            h = ⊥-elim (t≢f h)
    nz fs (SV-Code _)           h = ⊥-elim (t≢f h)

    save : ∀ fs b → halted (floc (save-closure-at b fs)) ≡ false → Next instr-save-closure-reg fs (save-closure-at b fs)
    save fs true  h = n-on refl refl
    save fs false h = ⊥-elim (t≢f h)

  -- ★ every instruction
  step-alike : ∀ i fs → Alike i fs
  step-alike (instr-load s r)                    fs = str fs (λ _ → refl)
  step-alike (instr-store r p)                   fs = str fs (λ _ → refl)
  step-alike instr-call-closure                  fs = alike (sv-same fs (fclosure fs)) (call fs (callView C fs))
  step-alike (instr-sigop si)                    fs = str fs (λ _ → refl)
  step-alike instr-save-closure-reg              fs = alike refl (save fs (regRd (floc fs) Input1))
  step-alike (instr-alloc-heap r n)              fs = str fs (λ _ → refl)
  step-alike (instr-reg-op out-nz)               fs = alike refl (nz fs (readReg (regs (floc fs)) Output))
  step-alike (instr-reg-op out-z)                fs = str fs (λ _ → refl)
  step-alike (instr-reg-op (r-dead d))           fs = str fs (λ _ → refl)
  step-alike (instr-reg-op (r-bit d))            fs = str fs (λ _ → refl)
  step-alike (instr-reg-op (r-sigop si as d))    fs = str fs (λ _ → refl)
  step-alike (instr-free-heap n)                 fs = str fs (λ _ → refl)
  step-alike (instr-free-chain n f l)            fs = str fs (λ _ → refl)
  step-alike (instr-room n)                      fs = str fs (λ _ → refl)
  step-alike (instr-list o)                      fs = str fs (λ _ → refl)
  step-alike (instr-ctrl (c-label l))            fs = alike refl (λ _ → n-on refl refl)
  step-alike (instr-ctrl (c-jmp l))              fs = alike (cong (λ m → do-jump m fs) (labels l)) (jump fs l (find-label C l) refl refl)
  step-alike (instr-ctrl (c-branch-tag-zero l))  fs = let t = tag-test (flat-read-tag (falloc fs) (floc fs)) in alike (branch-same fs l t) (branch fs l t refl)
  step-alike (instr-ctrl (c-branch-reg c z l))   fs = let t = polar z (reg-test (falloc fs) (floc fs) c) in alike (branch-same fs l t) (branch fs l t refl)
  step-alike (instr-ctrl (c-entry e b))          fs = alike refl (λ _ → n-on refl refl)
  step-alike (instr-ctrl (c-start b w))          fs = alike refl (λ _ → n-on refl refl)
  step-alike (instr-ctrl c-leave)                fs = alike refl (λ h → ⊥-elim (t≢f h))
  step-alike (instr-ctrl (c-call-fn f))          fs = alike (cong (λ m → do-call-at m fs) (entries (e-fn f))) (enter fs (e-fn f) (find-entry C (e-fn f)) refl)
  step-alike (instr-ctrl (c-call-top f))         fs = alike (cong (λ m → do-call-at m fs) (entries (e-fn f))) (enter fs (e-fn f) (find-entry C (e-fn f)) refl)
  step-alike (instr-ctrl (c-ret b))              fs = alike refl (λ h → n-back (ret-back b fs h))
  step-alike (instr-ctrl (c-push r))             fs = alike refl (push fs (just false) (opndWord (floc fs) (ro-reg r)))
  step-alike (instr-ctrl (c-keep r))             fs = alike refl (push fs (just false) (opndWord (floc fs) (ro-reg r)))
  step-alike (instr-ctrl (c-push-at r j))        fs = alike refl (push fs (reg-test (falloc fs) (floc fs) (cd-mem r j)) (opndWord (floc fs) (ro-at r j)))
  step-alike (instr-ctrl (c-pop r))              fs = alike refl (pop r fs (pop-ok r (falloc fs)))
