-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Codegen.RoomChecksSim — the room checks are transparent (D377).
--
-- Plan 0.123 A.4 step 5. The flat machine running `room-checks t` follows the
-- flat machine running `t`: a check is a no-op step, and every other step is
-- the same instruction at the mapped index (`RoomChecksFacts`). The state
-- relation is a LIFT: the image-with-checks state is the original one with its
-- program counter, return stack and link register moved by the index map —
-- memory, frames and the closure register are literally the same.
--
--   * `ret-map`: a return address `suc c` (one past a call at `c`) becomes
--     `suc (φ t c)`, one past the call in the image with checks — where the
--     call's check sits, so a return runs that check first;
--   * `PcRel i p`: `p` is `φ t i`, or the check just before it.
------------------------------------------------------------------------

open import Data.Nat.Base using (ℕ)
open import Once.Spec.Name using (CanonicalName)

-- (at the rooms the pass runs at: `RoomChecks.Rooms`)
module Once.CCC.Codegen.RoomChecksSim (rooms : CanonicalName → ℕ) where

open import Data.Bool.Base using (Bool; true; false)
open import Data.List using (List; []; _∷_; map)
open import Data.Maybe using (Maybe; just; nothing) renaming (map to mmap)
open import Data.Nat.Base using (zero; suc; _≡ᵇ_)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Machine.SMCore using (AbstractInstr; AbstractTrace; instr-room; Room; module AllocState)
open import Once.CCC.Machine.InstrSlot using (slot-of)
open import Once.CCC.Codegen.RoomChecks using (boundary?; stretch; checks; re; module Rooms)
open Rooms rooms using (room-checks; room-checks-def; pick; rsv-of)
open import Once.CCC.Codegen.RoomReserve using (module ReserveRun)
import Relation.Binary.PropositionalEquality
open import Once.CCC.Codegen.StackDepth using (o-start; owner-from)
open import Once.CCC.Codegen.RoomChecksFacts rooms using (ψ; φ; bump; module RoomFacts)

module RoomSim {FS : FrameSemantics} (t : AbstractTrace) where
  open FlatMachine {FS}
  open FlatState using (fret; flink; fpc; floc; fclosure; falloc)
  open RoomFacts {FS}

  P′ : AbstractTrace
  P′ = room-checks t

  -- where a return lands in the image with checks
  ret-map : ℕ → ℕ
  ret-map zero    = φ t zero
  ret-map (suc c) = suc (φ t c)

  -- THE LIFT: the same machine, its control moved by the map
  lift : FlatState → ℕ → FlatState
  lift fs p = record fs { fret = map ret-map (fret fs) ; flink = mmap ret-map (flink fs) ; fpc = p }

  -- the image-with-checks pc `p` stands for the original pc `i`: at its image,
  -- or on the check just before it
  PcRel : ℕ → ℕ → Set
  PcRel i p = (p ≡ φ t i) ⊎ ((suc p ≡ φ t i) × Σ Room (λ k → fetch P′ p ≡ just (instr-room k)))

  private
    -- past an instruction `x`: one place further, or two with `x`'s check between
    after-x : ∀ (c : ℕ) (x : AbstractInstr) → fetch t c ≡ just x
            → (b : Bool) → boundary? x ≡ b → PcRel (suc c) (suc (φ t c))
    after-x c x e false bf =
      inj₁ (sym (trans (ψ-next t c e) (cong (λ z → suc (bump z (ψ t c))) bf)))
    after-x c x e true  bt =
      inj₂ ( sym (trans (ψ-next t c e) (cong (λ z → suc (bump z (ψ t c))) bt))
           , stretch (pick t) (owner-from o-start t c) (Data.List.drop (suc c) t)
           , Relation.Binary.PropositionalEquality.subst (λ p → fetch p (suc (φ t c)) ≡ just (instr-room (stretch (pick t) (owner-from o-start t c) (Data.List.drop (suc c) t))))
               (sym (room-checks-def t))
               (trans (ReserveRun.fetch-reserve {FS} (rsv-of t) (checks (pick t) o-start t) (suc (φ t c)))
                      (cong (mmap (re (rsv-of t))) (check-at (pick t) o-start t c e bt))) )

  -- ONE PLACE ON: after the instruction at `c` (or a return to `suc c`), the
  -- image with checks is at `suc (φ t c)` — which stands for `suc c`.
  pcRel-after : ∀ (c : ℕ) → PcRel (suc c) (suc (φ t c))
  pcRel-after c with fetch t c in e
  ... | just x  = after-x c x e (boundary? x) refl
  ... | nothing = inj₁ (sym (ψ-next-nothing t c e))

  -- …so a return address maps to a pc that stands for it.
  pcRel-ret : ∀ (r : ℕ) → PcRel r (ret-map r)
  pcRel-ret zero    = inj₁ refl
  pcRel-ret (suc c) = pcRel-after c

  ------------------------------------------------------------------------
  -- ONE STEP COMMUTES WITH THE LIFT. From the lift of `fs` at `φ t (fpc fs)`
  -- (where the image with checks holds the same instruction, `fetch-room`), the
  -- step lands on the lift of `fs`'s successor, at a pc that stands for the
  -- successor's. Every straight-line step is `refl` — the lift does not touch
  -- memory or frames — and every control step is the scan's commutation.
  ------------------------------------------------------------------------
  open import Once.CCC.Machine.SMCore
    using ( instr-load; instr-store; mov-to-output; mov-to-input; load-from-slot; store-at-slot
          ; lea-slot; restore-input; instr-call-closure; instr-sigop; instr-load-const; instr-load-code-addr
          ; instr-save-closure-reg; instr-load-tag-lit; instr-alloc-heap; instr-reg-op; out-nz; out-z; r-dead; instr-ctrl
          ; instr-free-heap; instr-free-chain; r-sigop; c-branch-reg; load-at; store-at; addr-at; c-label; c-jmp; c-branch-tag-zero; c-entry; c-ret; c-call-fn; c-start; c-leave; SV-Ptr; SV-Tag; SV-Lit; SV-Code; readReg; Output; module LocState )
  open import Once.CCC.Label using (e-thunk; e-fn)
  open import Once.CCC.Machine.Locations using (AtDynamic; AtStack)
  open import Once.Memory.HeapAddress using (sucHL)
  open import Once.Type using (fits-int; fits-float)

  StepLift : FlatState → AbstractInstr → Set
  StepLift fs i =
    Σ ℕ (λ p → (flat-exec-instr i P′ (lift fs (φ t (fpc fs))) ≡ lift (flat-exec-instr i t fs) p)
             × PcRel (fpc (flat-exec-instr i t fs)) p)

  private
    -- a step that only moves on
    on : ∀ (fs : FlatState) (i : AbstractInstr)
       → flat-exec-instr i P′ (lift fs (φ t (fpc fs))) ≡ lift (flat-exec-instr i t fs) (suc (φ t (fpc fs)))
       → fpc (flat-exec-instr i t fs) ≡ suc (fpc fs)
       → StepLift fs i
    on fs i e pe rewrite pe = suc (φ t (fpc fs)) , e , pcRel-after (fpc fs)

    -- a step that stays (it halted or faulted in place)
    stay : ∀ (fs : FlatState) (i : AbstractInstr)
         → flat-exec-instr i P′ (lift fs (φ t (fpc fs))) ≡ lift (flat-exec-instr i t fs) (φ t (fpc fs))
         → fpc (flat-exec-instr i t fs) ≡ fpc fs
         → StepLift fs i
    stay fs i e pe rewrite pe = φ t (fpc fs) , e , inj₁ refl

    -- a jump to what a scan found
    jump-to : ∀ (fs : FlatState) (mj : Maybe ℕ)
            → Σ ℕ (λ p → (do-jump (mmap (φ t) mj) (lift fs (φ t (fpc fs))) ≡ lift (do-jump mj fs) p)
                       × PcRel (fpc (do-jump mj fs)) p)
    jump-to fs (just j) = φ t j , refl , inj₁ refl
    jump-to fs nothing  = φ t (fpc fs) , refl , inj₁ refl

    -- a call to what a scan found
    call-to : ∀ (fs : FlatState) (mj : Maybe ℕ)
            → Σ ℕ (λ p → (do-call-at (mmap (φ t) mj) (lift fs (φ t (fpc fs))) ≡ lift (do-call-at mj fs) p)
                       × PcRel (fpc (do-call-at mj fs)) p)
    call-to fs (just j) = φ t j , refl , inj₁ refl
    call-to fs nothing  = φ t (fpc fs) , refl , inj₁ refl

    -- a return to what the stack holds
    -- (B1.7b: …or a fault, the gate deciding the same on both sides: the lift keeps the frame)
    ret-to : ∀ (b : ℕ) (fs : FlatState) (rs : List ℕ)
           → Σ ℕ (λ p → (do-ret b (map ret-map rs) (lift fs (φ t (fpc fs))) ≡ lift (do-ret b rs fs) p)
                      × PcRel (fpc (do-ret b rs fs)) p)
    ret-to b fs []       = φ t (fpc fs) , refl , inj₁ refl
    ret-to b fs (r ∷ rs) = land (FlatMachine.by-call {FS} (AllocState.marks (falloc fs)) Data.Bool.Base.∧ (b ≡ᵇ AllocState.frame-slots (falloc fs)))
      where
        land : ∀ tb → Σ ℕ (λ p → (ret-land tb (ret-map r) (map ret-map rs) (lift fs (φ t (fpc fs))) ≡ lift (ret-land tb r rs fs) p)
                                × PcRel (fpc (ret-land tb r rs fs)) p)
        land true  = ret-map r , refl , pcRel-ret r
        land false = φ t (fpc fs) , refl , inj₁ refl

  private
    -- a straight step, gated the same on both sides (the lift keeps the state
    -- but the pc): it moves on, or faults where it stands
    straight-lift : ∀ (fs : FlatState) (i : AbstractInstr)
                  → Σ ℕ (λ p → (flat-step-straight i (lift fs (φ t (fpc fs))) ≡ lift (flat-step-straight i fs) p)
                             × PcRel (fpc (flat-step-straight i fs)) p)
    straight-lift fs i = go (gate-ok i (floc fs) (falloc fs)) refl
      where
        q = φ t (fpc fs)
        go : ∀ b → gate-ok i (floc fs) (falloc fs) ≡ b
           → Σ ℕ (λ p → (flat-step-straight i (lift fs q) ≡ lift (flat-step-straight i fs) p)
                      × PcRel (fpc (flat-step-straight i fs)) p)
        go true e = suc q , trans (straight-pass i (lift fs q) e) (cong (λ z → lift z (suc q)) (sym X))
                          , Relation.Binary.PropositionalEquality.subst (λ z → PcRel z (suc q)) (sym (cong fpc X)) (pcRel-after (fpc fs))
          where X = straight-pass i fs e
        go false e = q , trans (cong (λ b → straight-at b i (lift fs q)) e) (cong (λ z → lift z q) (sym Y))
                       , Relation.Binary.PropositionalEquality.subst (λ z → PcRel z q) (sym (cong fpc Y)) (inj₁ refl)
          where Y = cong (λ b → straight-at b i fs) e

    -- D769: the closure save, by its register check: it moves on either way
    save-lift : ∀ (fs : FlatState) b
              → Σ ℕ (λ p → (save-closure-at b (lift fs (φ t (fpc fs))) ≡ lift (save-closure-at b fs) p)
                         × PcRel (fpc (save-closure-at b fs)) p)
    save-lift fs true  = suc (φ t (fpc fs)) , refl , pcRel-after (fpc fs)
    save-lift fs false = suc (φ t (fpc fs)) , refl , pcRel-after (fpc fs)

    -- plan 0.159: a push of a word in memory, by its test and its word; a pop, by the frame it is in
    push-lift : ∀ (fs : FlatState) mt mw
              → Σ ℕ (λ p → (push-if mt mw (lift fs (φ t (fpc fs))) ≡ lift (push-if mt mw fs) p) × PcRel (fpc (push-if mt mw fs)) p)
    push-lift fs (just true)  mw       = suc (φ t (fpc fs)) , refl , pcRel-after (fpc fs)
    push-lift fs (just false) (just v) = suc (φ t (fpc fs)) , refl , pcRel-after (fpc fs)
    push-lift fs (just false) nothing  = φ t (fpc fs) , refl , inj₁ refl
    push-lift fs nothing      mw       = φ t (fpc fs) , refl , inj₁ refl

    pop-lift : ∀ (fs : FlatState) b r
             → Σ ℕ (λ p → (pop-at b r (lift fs (φ t (fpc fs))) ≡ lift (pop-at b r fs) p) × PcRel (fpc (pop-at b r fs)) p)
    pop-lift fs true  r = suc (φ t (fpc fs)) , refl , pcRel-after (fpc fs)
    pop-lift fs false r = φ t (fpc fs) , refl , inj₁ refl

    -- the tag branch, by what its test found
    branch-at : ∀ (fs : FlatState) (n : _) (mb : Maybe Bool)
              → Σ ℕ (λ p → (do-branch-test mb n P′ (lift fs (φ t (fpc fs))) ≡ lift (do-branch-test mb n t fs) p)
                         × PcRel (fpc (do-branch-test mb n t fs)) p)
    branch-at fs n nothing      = φ t (fpc fs) , refl , inj₁ refl
    branch-at fs n (just false) = suc (φ t (fpc fs)) , refl , pcRel-after (fpc fs)
    branch-at fs n (just true)  with jump-to fs (find-label t n)
    ... | p , e , r = p , trans (cong (λ z → do-jump z (lift fs (φ t (fpc fs)))) (find-label-room t n)) e , r

    -- a direct call
    call-lift : ∀ (fs : FlatState) (f : _)
              → Σ ℕ (λ p → (do-call-at (find-entry P′ (e-fn f)) (lift fs (φ t (fpc fs))) ≡ lift (do-call-at (find-entry t (e-fn f)) fs) p)
                         × PcRel (fpc (do-call-at (find-entry t (e-fn f)) fs)) p)
    call-lift fs f = let (p , e , r) = call-to fs (find-entry t (e-fn f))
                     in p , trans (cong (λ z → do-call-at z (lift fs (φ t (fpc fs)))) (find-entry-room t (e-fn f))) e , r

    -- `out-nz`, by the value it reads
    nz-at : ∀ (fs : FlatState) v
          → Σ ℕ (λ p → (do-nz v (lift fs (φ t (fpc fs))) ≡ lift (do-nz v fs) p) × PcRel (fpc (do-nz v fs)) p)
    -- (D769: on a word, the straight step with its register check)
    nz-at fs (SV-Lit fits-int _)   = straight-lift fs (instr-reg-op out-nz)
    nz-at fs (SV-Lit fits-float _) = suc (φ t (fpc fs)) , refl , pcRel-after (fpc fs)
    nz-at fs (SV-Tag _)            = suc (φ t (fpc fs)) , refl , pcRel-after (fpc fs)
    nz-at fs (SV-Ptr _)            = suc (φ t (fpc fs)) , refl , pcRel-after (fpc fs)
    nz-at fs (SV-Code _)           = suc (φ t (fpc fs)) , refl , pcRel-after (fpc fs)

    -- the closure call, by the code cell it reads
    code-at : ∀ (fs : FlatState) mv
            → Σ ℕ (λ p → (do-call-code P′ mv (lift fs (φ t (fpc fs))) ≡ lift (do-call-code t mv fs) p)
                       × PcRel (fpc (do-call-code t mv fs)) p)
    code-at fs (just (SV-Code ℓ)) with call-to fs (find-entry t (e-thunk ℓ))
    ... | p , e , r = p , trans (cong (λ z → do-call-at z (lift fs (φ t (fpc fs)))) (find-entry-room t (e-thunk ℓ))) e , r
    code-at fs (just (SV-Tag _))   = φ t (fpc fs) , refl , inj₁ refl
    code-at fs (just (SV-Lit _ _)) = φ t (fpc fs) , refl , inj₁ refl
    code-at fs (just (SV-Ptr _))   = φ t (fpc fs) , refl , inj₁ refl
    code-at fs nothing             = φ t (fpc fs) , refl , inj₁ refl

    -- …and by the closure register it reads
    sv-at : ∀ (fs : FlatState) v
          → Σ ℕ (λ p → (do-call-sv P′ v (lift fs (φ t (fpc fs))) ≡ lift (do-call-sv t v fs) p)
                     × PcRel (fpc (do-call-sv t v fs)) p)
    sv-at fs (SV-Ptr (AtDynamic hl)) = code-at fs (LocState.heapMem (floc fs) (sucHL hl))
    sv-at fs (SV-Ptr (AtStack _ _))  = φ t (fpc fs) , refl , inj₁ refl
    sv-at fs (SV-Tag _)              = φ t (fpc fs) , refl , inj₁ refl
    sv-at fs (SV-Lit _ _)            = φ t (fpc fs) , refl , inj₁ refl
    sv-at fs (SV-Code _)             = φ t (fpc fs) , refl , inj₁ refl

  private
    -- B1.7b (D458): a slot instruction, gated the same on both sides (the lift
    -- keeps the frame): it moves on, or faults where it stands
    -- (D470: a free is gated the same way, by `free-ok`)
    gated′ : ∀ (fs : FlatState) (i : AbstractInstr) → (∀ prog fs′ → flat-exec-instr i prog fs′ ≡ flat-step-straight i fs′)
           → StepLift fs i
    gated′ fs i st = go (gate-ok i (floc fs) (falloc fs)) refl
      where
        q = φ t (fpc fs)
        go : ∀ b → gate-ok i (floc fs) (falloc fs) ≡ b → StepLift fs i
        go true e = on fs i (trans (trans (st P′ (lift fs q)) (straight-pass i (lift fs q) e))
                                   (cong (λ z → lift z (suc q)) (sym X)))
                            (cong fpc X)
          where X = trans (st t fs) (straight-pass i fs e)
        go false e = stay fs i (trans (trans (st P′ (lift fs q)) (cong (λ b → straight-at b i (lift fs q)) e))
                                      (cong (λ z → lift z q) (sym Y)))
                              (cong fpc Y)
          where Y = trans (st t fs) (cong (λ b → straight-at b i fs) e)

    gated : ∀ (fs : FlatState) (i : AbstractInstr) {k} → slot-of i ≡ just k → StepLift fs i
    gated fs i sk = gated′ fs i (λ prog fs′ → slot-straight i prog fs′ sk)

  step-lift : ∀ (fs : FlatState) (i : AbstractInstr) → StepLift fs i
  step-lift fs i@(instr-load _ _) = gated′ fs i (λ _ _ → refl)
  step-lift fs i@(instr-store _ _) = gated′ fs i (λ _ _ → refl)
  step-lift fs instr-call-closure       = sv-at fs (fclosure fs)
  step-lift fs i@(instr-sigop _) = on fs i refl refl
  step-lift fs instr-save-closure-reg = save-lift fs (Once.CCC.Machine.SMCore.regRd (floc fs) Once.CCC.Machine.SMCore.Input1)
  step-lift fs i@(instr-alloc-heap _ _) = gated′ fs i (λ _ _ → refl)
  step-lift fs i@(instr-reg-op out-z) = gated′ fs i (λ _ _ → refl)
  step-lift fs i@(instr-reg-op (r-dead _)) = gated′ fs i (λ _ _ → refl)
  step-lift fs (instr-reg-op out-nz)    = nz-at fs (readReg (LocState.regs (floc fs)) Output)
  step-lift fs i@(instr-reg-op (Once.CCC.Machine.SMCore.r-bit _)) = gated′ fs i (λ _ _ → refl)
  step-lift fs i@(Once.CCC.Machine.SMCore.instr-list _) = gated′ fs i (λ _ _ → refl)
  step-lift fs (instr-ctrl (Once.CCC.Machine.SMCore.c-push r)) = push-lift fs (just false) (Once.CCC.Machine.SMCore.opndWord (floc fs) (Once.CCC.Machine.SMCore.ro-reg r))
  step-lift fs (instr-ctrl (Once.CCC.Machine.SMCore.c-keep r)) = push-lift fs (just false) (Once.CCC.Machine.SMCore.opndWord (floc fs) (Once.CCC.Machine.SMCore.ro-reg r))
  step-lift fs (instr-ctrl (Once.CCC.Machine.SMCore.c-push-at r k)) = push-lift fs (tag-test (Once.CCC.Machine.SMCore.opndWord (floc fs) (Once.CCC.Machine.SMCore.ro-at r k))) (Once.CCC.Machine.SMCore.opndWord (floc fs) (Once.CCC.Machine.SMCore.ro-at r k))
  step-lift fs (instr-ctrl (Once.CCC.Machine.SMCore.c-pop r)) = pop-lift fs (FlatMachine.pop-ok {FS} r (falloc fs)) r
  step-lift fs (instr-ctrl (Once.CCC.Machine.SMCore.c-call-top f)) = call-lift fs f
  step-lift fs i@(instr-free-heap _) = gated′ fs i (λ _ _ → refl)
  step-lift fs i@(instr-free-chain _ _ _) = gated′ fs i (λ _ _ → refl)
  step-lift fs i@(instr-reg-op (r-sigop _ _ _)) = gated′ fs i (λ _ _ → refl)
  step-lift fs (instr-ctrl (c-branch-reg r z n)) = branch-at fs n (polar z (reg-test (falloc fs) (floc fs) r))
  step-lift fs i@(instr-room _) = on fs i refl refl
  step-lift fs i@(instr-ctrl (c-label _)) = on fs i refl refl
  step-lift fs i@(instr-ctrl (c-entry _ _)) = on fs i refl refl
  step-lift fs i@(instr-ctrl (c-start _ _)) = on fs i refl refl
  step-lift fs i@(instr-ctrl c-leave) = stay fs i refl refl
  step-lift fs (instr-ctrl (c-ret b))           = ret-to b fs (fret fs)
  step-lift fs (instr-ctrl (c-jmp n)) with jump-to fs (find-label t n)
  ... | p , e , r = p , trans (cong (λ z → do-jump z (lift fs (φ t (fpc fs)))) (find-label-room t n)) e , r
  step-lift fs (instr-ctrl (c-branch-tag-zero n)) = branch-at fs n (tag-test (flat-read-tag (falloc fs) (floc fs)))
  step-lift fs (instr-ctrl (c-call-fn f)) = call-lift fs f

  ------------------------------------------------------------------------
  -- THE RUN NEVER FAULTS, with checks too (D367 carried across the pass). A run
  -- of the image with checks from a lifted state is the original run with check
  -- steps interleaved: at a check the lift only moves on; anywhere else it takes
  -- the original's step (`step-lift`). So every state it reaches is a lift of a
  -- state the original run reaches — and has the same memory, unfaulted.
  ------------------------------------------------------------------------
  open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
  open FlatStepsAPI {FS} using (FlatSteps; []; _∷_; Sound; sound-step)
  open import Data.Maybe.Properties using (just-injective)

  sound-lift : ∀ {n : ℕ} (fs : FlatState) (p : ℕ) {g : FlatState} → PcRel (fpc fs) p → Sound t fs
             → FlatSteps P′ n (lift fs p) g → LocState.faulted (floc g) ≡ false
  sound-lift fs p pr snd [] = snd []
  -- on a check: the step only moves on, to the pc that is `fs`'s image
  sound-lift fs p (inj₂ (sp , k , fk)) snd (_∷_ {i = i′} (h , f) rest)
    with just-injective (trans (sym f) fk)
  ... | refl = sound-lift fs (suc p) (inj₁ sp) snd rest
  -- at the image: the original's own step
  -- (D491 stage 4: the image's instruction, its reserve set — which the step ignores)
  sound-lift fs p {g} (inj₁ refl) snd (_∷_ {i = i′} (h , f) rest) = at (fetch-room-back t (fpc fs) f)
    where
      subst-run : ∀ {a b c : FlatState} {m : ℕ} → a ≡ b → FlatSteps P′ m a c → FlatSteps P′ m b c
      subst-run refl r = r
      at : Σ AbstractInstr (λ y → fetch t (fpc fs) ≡ just y × re (rsv-of t) y ≡ i′) → LocState.faulted (floc g) ≡ false
      at (y , fy , ey) = go (step-lift fs y)
        where
          go : StepLift fs y → LocState.faulted (floc g) ≡ false
          go (p′ , e , pr′) =
            sound-lift (flat-exec-instr y t fs) p′ {g} pr′ (sound-step snd h fy)
              (subst-run (trans (cong (λ j → flat-exec-instr j P′ (lift fs (φ t (fpc fs)))) (sym ey))
                                (trans (ReserveRun.exec-re {FS} (rsv-of t) y P′ (lift fs (φ t (fpc fs)))) e)) rest)

  -- …so the image with checks, from the lift of a sound state, is sound.
  sound-room : ∀ (fs : FlatState) (p : ℕ) → PcRel (fpc fs) p → Sound t fs → Sound P′ (lift fs p)
  sound-room fs p pr snd run = sound-lift fs p pr snd run
