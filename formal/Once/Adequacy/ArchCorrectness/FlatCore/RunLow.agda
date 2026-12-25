-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.ArchCorrectness.FlatCore.RunLow — the run of the LOWERED image.
--
-- Plan 0.123 A.4 step 5 (D377). The backends lower `room-checks t`, the image
-- with the room checks, not `t`. `RunAt` (`RunContext`) and every fact in
-- `RunWF` stay what they were: facts about the run of `t`. A state of the
-- lowered image's run is the LIFT of a state of `t`'s run (`RoomChecksSim`):
-- the same memory, frames and closure register, its pc / return stack / link
-- register moved by the index map. `RunLow` says exactly that, and this module
-- carries each fact the engine needs across the lift:
--
--   * at a check, the fact is vacuous — `instr-room` reads no slot, calls
--     nothing, allocates nothing, jumps nowhere;
--   * anywhere else the lowered image holds `t`'s instruction (`fetch-room`),
--     and the fact is `RunWF`'s, at the state the lift is of.
------------------------------------------------------------------------

open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics)
open FrameSemantics using (frame-word)
open import Data.Nat using (ℕ; zero; suc)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
import Once.CCC.Codegen.PushZones
import Once.CCC.Codegen.PushCheck
open import Once.Spec.Name using (CanonicalName)

module Once.Adequacy.ArchCorrectness.FlatCore.RunLow (o : CanonicalName)
  (FS : FrameSemantics)
  (slot-size : ℕ)
  (word-eq : frame-word FS ≡ slot-size)
  where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Bool.Base using (true; false)
import Data.Bool
open import Data.Maybe.Base using (just; nothing)
open import Data.Maybe.Properties using (just-injective)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
import Data.Sum
open import Once.CCC.Machine.FnCall using (FnCall; fc-fn; fc-top)
open import Once.CCC.Machine.SMCore
import Once.Arith.CmpOp
open import Once.CCC.Label using (LabelId; EntryId; e-fn; e-thunk)
open import Once.CCC.Machine.Flat
open FlatMachine {FS}
open FlatState using (fpc; floc; falloc; flink; fret; fclosure)
open import Once.CCC.Codegen.RoomChecks using (re; module Rooms)
open Rooms (FrameSemantics.fs-rooms FS) using (room-checks; need; rsv-of)
open import Once.CCC.Codegen.RoomChecksFacts (FrameSemantics.fs-rooms FS) using (φ; module RoomFacts)
open RoomFacts {FS} using (fetch-room; fetch-room-back)
open import Once.CCC.Codegen.RoomReserve using (module ReserveRun; re-keep; re-inv; start-back; re-boundary?)
open import Once.CCC.Codegen.RoomChecksSim (FrameSemantics.fs-rooms FS) using (module RoomSim)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open FlatStepsAPI {FS} using (Sound)
open import Once.Adequacy.ArchCorrectness.FlatCore.RunContext o FS slot-size word-eq
open Emitted using (em-image; em-code)
open RunAt using (run-em; run-reach)

-- THE RUN OF THE LOWERED IMAGE: `prog` is `t` with its checks, and `fs` is the
-- lift of a state `t`'s run reaches, at a pc that stands for that state's.
record RunLow (prog : AbstractTrace) (fs : FlatState) : Set where
  constructor mkRunLow
  field
    run-src  : AbstractTrace
    run-at   : FlatState
    run-p    : ℕ
    run-prog : prog ≡ room-checks run-src
    run-img  : RunAt run-src run-at
    run-lift : fs ≡ RoomSim.lift {FS} run-src run-at run-p
    run-pc   : RoomSim.PcRel {FS} run-src (fpc run-at) run-p
open RunLow

-- WHAT A LOWERED STATE FETCHES: a check, or `t`'s own instruction at the state
-- the lift is of (and then the lift is AT that state's image).
data LowView (src : AbstractTrace) (fs₀ : FlatState) (p : ℕ) (i : AbstractInstr) : Set where
  at-check : ∀ (k : Room) → i ≡ instr-room k → suc p ≡ φ src (fpc fs₀) → LowView src fs₀ p i
  -- (D491 stage 4: `t`'s instruction with the start's reserve set)
  at-image : ∀ (y : AbstractInstr) → p ≡ φ src (fpc fs₀) → fetch src (fpc fs₀) ≡ just y → re (rsv-of src) y ≡ i → LowView src fs₀ p i

low-view : ∀ (src : AbstractTrace) (fs₀ : FlatState) (p : ℕ) {i : AbstractInstr}
         → RoomSim.PcRel {FS} src (fpc fs₀) p
         → fetch (room-checks src) p ≡ just i → LowView src fs₀ p i
low-view src fs₀ p (inj₂ (sp , k , fk)) f = at-check k (just-injective (trans (sym f) fk)) sp
low-view src fs₀ p (inj₁ refl)          f = from (fetch-room-back src (fpc fs₀) f)
  where
    from : Σ AbstractInstr (λ y → fetch src (fpc fs₀) ≡ just y × re (rsv-of src) y ≡ _) → LowView src fs₀ (φ src (fpc fs₀)) _
    from (y , fy , ey) = at-image y refl fy ey

-- …which, for an instruction that is not the start, is the instruction itself
image-at : ∀ {src : AbstractTrace} {fs₀ : FlatState} {i y : AbstractInstr}
         → fetch src (fpc fs₀) ≡ just y → re (rsv-of src) y ≡ i → (∀ b r → i ≡ instr-ctrl (c-start b r) → ⊥)
         → fetch src (fpc fs₀) ≡ just i
image-at {src} {fs₀} {i} {y} fy ey ns = trans fy (cong just (re-keep (rsv-of src) y i ey ns))

-- …and a step there is the base image's step
step-at : ∀ (src : AbstractTrace) {y i : AbstractInstr} → re (rsv-of src) y ≡ i → ∀ (P : AbstractTrace) (g : FlatState)
        → flat-exec-instr i P g ≡ flat-exec-instr y P g
step-at src {y} ey P g = trans (cong (λ j → flat-exec-instr j P g) (sym ey)) (ReserveRun.exec-re {FS} (rsv-of src) y P g)

-- a check is no instruction a site fact is about
room≢ : ∀ {k : Room} {i : AbstractInstr} → i ≡ instr-room k → (∀ {k′} → i ≡ instr-room k′ → ⊥) → ⊥
room≢ e ne = ne e

open RoomFacts {FS} using (ψ-zero)

------------------------------------------------------------------------
-- THE RUN GOES ON: a step of the lowered image keeps it a lift of `t`'s run.
-- A check only moves the lifted pc on to the state's image; any other step is
-- `t`'s own (`step-lift`), and `t`'s run takes it too (`reach-step`).
------------------------------------------------------------------------
low-step : ∀ (prog : AbstractTrace) (fs : FlatState) (i : AbstractInstr) → RunLow prog fs
         → fetch prog (fpc fs) ≡ just i → LocState.halted (floc fs) ≡ false
         → RunLow prog (flat-exec-instr i prog fs)
low-step .(room-checks src) .(RoomSim.lift {FS} src fs₀ p) i (mkRunLow src fs₀ p refl r refl pc) f h
  with low-view src fs₀ p pc f
... | at-check k refl sp = mkRunLow src fs₀ (suc p) refl r refl (inj₁ sp)
... | at-image y refl fy ey with RoomSim.step-lift {FS} src fs₀ y
...   | p′ , e , pr′ =
  mkRunLow src (flat-exec-instr y src fs₀) p′ refl
    (mkRunAt (run-em r) (reach-step y fs₀ (run-reach r) fy h))
    (trans (step-at src {y} ey (room-checks src) (RoomSim.lift {FS} src fs₀ (φ src (fpc fs₀)))) e) pr′

-- …and NEVER FAULTS (D367 carried across the pass, `sound-room`).
low-sound : ∀ {prog fs} → RunLow prog fs → Sound prog fs
low-sound (mkRunLow src fs₀ p refl r refl pc) = RoomSim.sound-room {FS} src fs₀ p pc (run-sound r)

-- THE START: the lift of `t`'s start state at pc 0 — the start itself (D488:
-- it checks for itself; no check comes before it).
low-start : ∀ (src : AbstractTrace) (fs₀ : FlatState) → RunAt src fs₀ → fpc fs₀ ≡ 0
          → RunLow (room-checks src) (RoomSim.lift {FS} src fs₀ 0)
low-start src fs₀ r p0 =
  mkRunLow src fs₀ 0 refl r refl
    (inj₁ (subst (λ c → 0 ≡ φ src c) (sym p0) (sym (ψ-zero src))))

------------------------------------------------------------------------
-- THE SITE FACTS, LIFTED. Each is `RunWF`'s, at the state the lift is of; a
-- check is never the instruction a fact is about.
------------------------------------------------------------------------
import Once.Adequacy.ArchCorrectness.FlatCore.RunWF o FS slot-size word-eq as RW
open import Data.List using (List; []; _∷_; map)
open import Data.Maybe using () renaming (map to mmap)
open import Once.CCC.Machine.Locations using (ValueLocation; AtDynamic; AtStack; Slot)
open import Once.Memory.HeapAddress using (HeapLocation; module HeapLocation; module HeapRef; sucHL; offsetHL)
open HeapLocation using (heap-offset; heap-ref)
open import Once.SigOp.Info using (SigOpInfo; effect; Pure)
open SigOpInfo using (baseA)
open import Data.Product using (∃)
open AbstractExec {FS} using (decode-at; sigop-gate; load-src; store-place; load-ok?; store-ok?; guard-fault; guard-true)
open HeapRef using (ref-id)
open import Once.Spec.Name using () renaming (CanonicalName to CN)
open import Data.Nat using (_<_)
open import Once.Type using (fits-int)
open import Once.CCC.Machine.FlatStoreWF FS using (FlatWF)
open import Once.CCC.Machine.FlatPtrBounds FS using (PtrBoundsWF)
open import Data.Unit.Base using (tt)
open import Once.CCC.Machine.FrameFree using (ImageI; CoveredI)
open import Once.CCC.Machine.TagBound using (tagW-<)
open import Once.CCC.Machine.InstrSlot using (slot-of)
open AllocState using (frame-slots; saved-frames; block-size; current-frame)
open MemOps {FS} using (readLoc)
open FrameSemantics FS using (Frame)
open RoomFacts {FS} using (find-entry-room)

private
  module L = RoomSim {FS}
    using (lift; ret-map)

-- a fact about one non-check instruction `I`, from the base run's, when the fact
-- speaks of the state only through what the lift keeps (memory, frames)
-- (and not the start, whose reserve the pass sets)
lift-site : ∀ (I : AbstractInstr) → (∀ k → I ≡ instr-room k → ⊥) → (∀ b r → I ≡ instr-ctrl (c-start b r) → ⊥) → (C : FlatState → Set)
          → (∀ src fs₀ → RunAt src fs₀ → LocState.halted (floc fs₀) ≡ false → fetch src (fpc fs₀) ≡ just I → C fs₀)
          → (∀ src fs₀ p → C fs₀ → C (L.lift src fs₀ p))
          → ∀ prog fs → RunLow prog fs → LocState.halted (floc fs) ≡ false → fetch prog (fpc fs) ≡ just I → C fs
lift-site I nr ns C base tr .(room-checks src) .(L.lift src fs₀ p) (mkRunLow src fs₀ p refl r refl pc) h f
  with low-view src fs₀ p pc f
... | at-check k e _  = ⊥-elim (nr k e)
... | at-image _ _ fy ey = tr src fs₀ p (base src fs₀ r h (image-at {src} {fs₀} fy ey ns))

-- …and the same without the running premise
lift-site′ : ∀ (I : AbstractInstr) → (∀ k → I ≡ instr-room k → ⊥) → (∀ b r → I ≡ instr-ctrl (c-start b r) → ⊥) → (C : FlatState → Set)
           → (∀ src fs₀ → RunAt src fs₀ → fetch src (fpc fs₀) ≡ just I → C fs₀)
           → (∀ src fs₀ p → C fs₀ → C (L.lift src fs₀ p))
           → ∀ prog fs → RunLow prog fs → fetch prog (fpc fs) ≡ just I → C fs
lift-site′ I nr ns C base tr .(room-checks src) .(L.lift src fs₀ p) (mkRunLow src fs₀ p refl r refl pc) f
  with low-view src fs₀ p pc f
... | at-check k e _  = ⊥-elim (nr k e)
... | at-image _ _ fy ey = tr src fs₀ p (base src fs₀ r (image-at {src} {fs₀} fy ey ns))

step-ok : ∀ prog (fs : FlatState) (i : AbstractInstr) → RunLow prog fs
        → LocState.halted (floc fs) ≡ false → fetch prog (fpc fs) ≡ just i
        → LocState.faulted (floc (flat-exec-instr i prog fs)) ≡ false
step-ok prog fs i r h f = low-sound r (FlatStepsAPI._∷_ {FS} (h , f) FlatStepsAPI.[])

-- plan 0.159 R4 (D530): a move of the run passed its register check, and the
-- plain move did not fault (`RunWF.load-regs`/`load-ok-go`, of the lowered run)
private
  go-ok : ∀ prog (fs : FlatState) i → RunLow prog fs
        → LocState.halted (floc fs) ≡ false → fetch prog (fpc fs) ≡ just i
        → flat-exec-instr i prog fs ≡ straight-go i fs
        → LocState.faulted (floc (straight-go i fs)) ≡ false
  go-ok prog fs i r h f st = subst (λ t → LocState.faulted (floc t) ≡ false) st (step-ok prog fs i r h f)

load-regs : ∀ prog (fs : FlatState) src rd → RunLow prog fs
          → LocState.halted (floc fs) ≡ false → fetch prog (fpc fs) ≡ just (instr-load src rd)
          → flat-exec-instr (instr-load src rd) prog fs ≡ straight-go (instr-load src rd) fs
          → load-ok? src rd (floc fs) ≡ true
load-regs prog fs src rd r h f st =
  guard-true (load-ok? src rd (floc fs)) (floc fs) (load-src src rd (floc fs) (falloc fs)) (go-ok prog fs (instr-load src rd) r h f st)

load-ok-go : ∀ prog (fs : FlatState) src rd → RunLow prog fs
           → LocState.halted (floc fs) ≡ false → fetch prog (fpc fs) ≡ just (instr-load src rd)
           → flat-exec-instr (instr-load src rd) prog fs ≡ straight-go (instr-load src rd) fs
           → LocState.faulted (load-src src rd (floc fs) (falloc fs)) ≡ false
load-ok-go prog fs src rd r h f st =
  guard-fault (load-ok? src rd (floc fs)) (floc fs) (load-src src rd (floc fs) (falloc fs)) (go-ok prog fs (instr-load src rd) r h f st)

store-regs : ∀ prog (fs : FlatState) rs p → RunLow prog fs
           → LocState.halted (floc fs) ≡ false → fetch prog (fpc fs) ≡ just (instr-store rs p)
           → flat-exec-instr (instr-store rs p) prog fs ≡ straight-go (instr-store rs p) fs
           → store-ok? rs p (floc fs) ≡ true
store-regs prog fs rs p r h f st =
  guard-true (store-ok? rs p (floc fs)) (floc fs) (store-place rs p (floc fs) (falloc fs)) (go-ok prog fs (instr-store rs p) r h f st)

slot-read-written : ∀ prog (fs : FlatState) (slot : Slot) (i : AbstractInstr) → RunLow prog fs
                  → LocState.halted (floc fs) ≡ false
                  → fetch prog (fpc fs) ≡ just i → RW.SlotRead i slot
                  → LocState.stackMem (floc fs) (current-frame (falloc fs)) slot ≡ nothing → ⊥
slot-read-written .(room-checks src) .(L.lift src fs₀ p) slot i (mkRunLow src fs₀ p refl r refl pc) h f sr
  with low-view src fs₀ p pc f
... | at-check k refl _ = λ _ → no-slot sr
  where no-slot : RW.SlotRead (instr-room k) slot → ⊥
        no-slot ()
... | at-image _ _ fy ey = RW.slot-read-written src fs₀ slot i r h (image-at {src} {fs₀} fy ey (sr-ns sr)) sr
  where sr-ns : ∀ {j} → RW.SlotRead j slot → ∀ b r → j ≡ instr-ctrl (c-start b r) → ⊥
        sr-ns s b r refl = no s
          where no : RW.SlotRead (instr-ctrl (c-start b r)) slot → ⊥
                no ()

out-nz-output-word : ∀ prog (fs : FlatState) → RunLow prog fs → LocState.halted (floc fs) ≡ false
                   → fetch prog (fpc fs) ≡ just (instr-reg-op out-nz)
                   → ∃ λ w → readReg (LocState.regs (floc fs)) Output ≡ SV-Lit fits-int w
out-nz-output-word = lift-site (instr-reg-op out-nz) (λ _ ()) (λ _ _ ()) _ RW.out-nz-output-word (λ _ _ _ c → c)

-- D769 (plan 0.111 S3a): the register checks of `out-nz`, the closure save and the tag branch
out-nz-out-ok : ∀ prog (fs : FlatState) → RunLow prog fs → LocState.halted (floc fs) ≡ false
              → fetch prog (fpc fs) ≡ just (instr-reg-op out-nz)
              → nz-gate (LocState.regs (floc fs)) ≡ true
out-nz-out-ok = lift-site (instr-reg-op out-nz) (λ _ ()) (λ _ _ ()) _ RW.out-nz-out-ok (λ _ _ _ c → c)

save-closure-in1-ok : ∀ prog (fs : FlatState) → RunLow prog fs → LocState.halted (floc fs) ≡ false
                    → fetch prog (fpc fs) ≡ just instr-save-closure-reg
                    → reg-ok (LocState.regs (floc fs)) Input1 ≡ true
save-closure-in1-ok = lift-site instr-save-closure-reg (λ _ ()) (λ _ _ ()) _ RW.save-closure-in1-ok (λ _ _ _ c → c)

branch-tag-in1-ok : ∀ prog (fs : FlatState) (m : LabelId) → RunLow prog fs
                  → LocState.halted (floc fs) ≡ false
                  → fetch prog (fpc fs) ≡ just (instr-ctrl (c-branch-tag-zero m))
                  → reg-ok (LocState.regs (floc fs)) Input1 ≡ true
branch-tag-in1-ok prog fs m =
  lift-site (instr-ctrl (c-branch-tag-zero m)) (λ _ ()) (λ _ _ ()) _ (λ src fs₀ → RW.branch-tag-in1-ok src fs₀ m)
    (λ _ _ _ c → c) prog fs

-- D765 continued: a tag the run loads is a coproduct injection's, below 2
-- (`Emitted.em-tags`; a check loads no tag) — so below every word modulus
low-tag : ∀ prog (fs : FlatState) (n : ℕ) (r : AbstractReg) → RunLow prog fs
        → fetch prog (fpc fs) ≡ just (instr-load (s-tag n) r) → n < 2
low-tag prog fs n r =
  lift-site′ (instr-load (s-tag n) r) (λ _ ()) (λ _ _ ()) (λ _ → n < 2)
    (λ src fs₀ ra f → tagW-< n (fetch-All {prog = src} {k = fpc fs₀} (Emitted.em-tags (run-em ra)) f))
    (λ _ _ _ c → c) prog fs

branch-tag-scrutinee-wf : ∀ prog (fs : FlatState) (m : LabelId) → RunLow prog fs
                        → LocState.halted (floc fs) ≡ false
                        → fetch prog (fpc fs) ≡ just (instr-ctrl (c-branch-tag-zero m))
                        → Σ (ValueLocation FS) (λ loc → Σ (StoredValue FS) (λ v →
                            (readReg (LocState.regs (floc fs)) Input1 ≡ SV-Ptr loc)
                            × (readLoc (floc fs) loc ≡ just v) × RW.TagCell v × (ExecFinal.frame-gate {FS} (falloc fs) 0 (just loc) ≡ just loc)))
branch-tag-scrutinee-wf prog fs m =
  lift-site (instr-ctrl (c-branch-tag-zero m)) (λ _ ()) (λ _ _ ()) _ (λ src fs₀ → RW.branch-tag-scrutinee-wf src fs₀ m)
    (λ _ _ _ c → c) prog fs

-- D641: the register branch of the run passed its register check and tests a
-- tag cell (only its not faulting: `RunWF.branch-reg-ok`)
branch-reg-wf : ∀ prog (fs : FlatState) r z m → RunLow prog fs → LocState.halted (floc fs) ≡ false
              → fetch prog (fpc fs) ≡ just (instr-ctrl (c-branch-reg (cd-tag r) z m))
              → (regRd (floc fs) r ≡ true) × RW.TagCell (readReg (LocState.regs (floc fs)) r)
branch-reg-wf prog fs r z m run h ftq =
  RW.branch-reg-ok prog fs m z (regRd (floc fs) r) (readReg (LocState.regs (floc fs)) r) (step-ok prog fs (instr-ctrl (c-branch-reg (cd-tag r) z m)) run h ftq)

-- (plan 0.159 C13) the branch on a cell's word, of the run (`RunWF.branch-mem-ok`)
branch-mem-wf : ∀ prog (fs : FlatState) r k z m → RunLow prog fs → LocState.halted (floc fs) ≡ false
              → fetch prog (fpc fs) ≡ just (instr-ctrl (c-branch-reg (cd-mem r k) z m))
              → (FlatMachine.opnds-gated {FS} (falloc fs) (floc fs) (ro-at r k ∷ []) ≡ true)
                × Σ (StoredValue FS) λ v → (opndWord (floc fs) (ro-at r k) ≡ just v) × RW.TagCell v
branch-mem-wf prog fs r k z m run h ftq =
  RW.branch-mem-ok prog fs m z (FlatMachine.opnds-gated {FS} (falloc fs) (floc fs) (ro-at r k ∷ [])) (opndWord (floc fs) (ro-at r k))
    (step-ok prog fs (instr-ctrl (c-branch-reg (cd-mem r k) z m)) run h ftq)

-- (plan 0.165 C1) the compare-and-branch of the run: its words `Int`s (`RunWF.branch-cmp-ok`)
branch-cmp-wf : ∀ prog (fs : FlatState) o r x z m → RunLow prog fs → LocState.halted (floc fs) ≡ false
              → fetch prog (fpc fs) ≡ just (instr-ctrl (c-branch-reg (cd-cmp o r x) z m))
              → (FlatMachine.opnds-gated {FS} (falloc fs) (floc fs) (x ∷ []) Data.Bool.∧ FlatMachine.opnds-fit {FS} (FrameSemantics.fs-memop FS) (FrameSemantics.fs-immop FS) (x ∷ []) ≡ true)
                × (regRd (floc fs) r ≡ true) × Σ ℕ λ a → Σ ℕ λ y → RW.IntW (readReg (LocState.regs (floc fs)) r) a × (opndWord (floc fs) x ≡ just (SV-Lit fits-int y))
branch-cmp-wf prog fs o r x z m run h ftq =
  RW.branch-cmp-ok prog fs m z o (FlatMachine.opnds-gated {FS} (falloc fs) (floc fs) (x ∷ []) Data.Bool.∧ FlatMachine.opnds-fit {FS} (FrameSemantics.fs-memop FS) (FrameSemantics.fs-immop FS) (x ∷ []))
    (regRd (floc fs) r) (readReg (LocState.regs (floc fs)) r) (opndWord (floc fs) x)
    (step-ok prog fs (instr-ctrl (c-branch-reg (cd-cmp o r x) z m)) run h ftq)

-- (decision B) the compare with 0 of the run (`RunWF.branch-zf-wf`)
branch-zf-wf : ∀ prog (fs : FlatState) r z m → RunLow prog fs → LocState.halted (floc fs) ≡ false
             → fetch prog (fpc fs) ≡ just (instr-ctrl (c-branch-reg (cd-zf r) z m))
             → (regRd (floc fs) r ≡ true) × Σ ℕ λ a → Σ ℕ λ y → RW.IntW (readReg (LocState.regs (floc fs)) r) a × (opndWord (floc fs) (ro-lit 0) ≡ just (SV-Lit fits-int y))
branch-zf-wf prog fs r z m run h ftq =
  proj₂ (RW.branch-cmp-ok prog fs m z Once.Arith.CmpOp.c-eq true (regRd (floc fs) r) (readReg (LocState.regs (floc fs)) r) (opndWord (floc fs) (ro-lit 0))
           (step-ok prog fs (instr-ctrl (c-branch-reg (cd-zf r) z m)) run h ftq))

-- plan 0.123 B.4 α: the offset forms' sites
load-at-target-ptr : ∀ prog (fs : FlatState) (r′ r : AbstractReg) (k : ℕ) → RunLow prog fs → LocState.halted (floc fs) ≡ false
                   → fetch prog (fpc fs) ≡ just (instr-load (s-word (p-at r′ k)) r)
                   → Σ (ValueLocation FS) (λ loc → readReg (LocState.regs (floc fs)) r′ ≡ SV-Ptr loc)
load-at-target-ptr prog fs r′ r k =
  lift-site (instr-load (s-word (p-at r′ k)) r) (λ _ ()) (λ _ _ ()) _ (λ src fs₀ → RW.load-at-target-ptr src fs₀ r′ r k) (λ _ _ _ c → c) prog fs

-- D392: a non-faulting Pure SigOp's argument decoded
sigop-decodes : ∀ prog (fs : FlatState) {A B} (si : SigOpInfo A B) → RunLow prog fs → LocState.halted (floc fs) ≡ false
              → fetch prog (fpc fs) ≡ just (instr-sigop si)
              → ∃ (λ a → decode-at (baseA si) (readReg (LocState.regs (floc fs)) Input1) (floc fs) ≡ just a)
sigop-decodes prog fs si r h f =
  lift-site (instr-sigop si) (λ _ ()) (λ _ _ ())
    (λ g → ∃ (λ a → decode-at (baseA si) (readReg (LocState.regs (floc g)) Input1) (floc g) ≡ just a))
    (λ src fs₀ r′ h′ f′ → RW.sigop-decodes src fs₀ si r′ h′ f′) (λ _ _ _ c → c) prog fs r h f

-- D454 (d): a non-faulting SigOp passed its window check
sigop-gated : ∀ prog (fs : FlatState) {A B} (si : SigOpInfo A B) → RunLow prog fs → LocState.halted (floc fs) ≡ false
            → fetch prog (fpc fs) ≡ just (instr-sigop si)
            → sigop-gate (falloc fs) si (floc fs) ≡ true
sigop-gated prog fs si r h f =
  lift-site (instr-sigop si) (λ _ ()) (λ _ _ ())
    (λ g → sigop-gate (falloc g) si (floc g) ≡ true)
    (λ src fs₀ r′ h′ f′ → RW.sigop-gated src fs₀ si r′ h′ f′) (λ _ _ _ c → c) prog fs r h f

heap-load-at-written : ∀ prog (fs : FlatState) (r′ r : AbstractReg) (k : ℕ) (hl : HeapLocation) → RunLow prog fs
                     → LocState.halted (floc fs) ≡ false → fetch prog (fpc fs) ≡ just (instr-load (s-word (p-at r′ k)) r)
                     → readReg (LocState.regs (floc fs)) r′ ≡ SV-Ptr (AtDynamic hl)
                     → LocState.heapMem (floc fs) (offsetHL hl k) ≡ nothing → ⊥
heap-load-at-written prog fs r′ r k hl =
  lift-site (instr-load (s-word (p-at r′ k)) r) (λ _ ()) (λ _ _ ()) (λ g → readReg (LocState.regs (floc g)) r′ ≡ SV-Ptr (AtDynamic hl)
                                       → LocState.heapMem (floc g) (offsetHL hl k) ≡ nothing → ⊥)
    (λ src fs₀ rn h f → RW.heap-load-at-written src fs₀ r′ r k hl rn h f) (λ _ _ _ c → c) prog fs

store-at-target-ptr : ∀ prog (fs : FlatState) (r′ r : AbstractReg) (k : ℕ) → RunLow prog fs → LocState.halted (floc fs) ≡ false
                    → fetch prog (fpc fs) ≡ just (instr-store r (p-at r′ k))
                    → Σ (ValueLocation FS) (λ loc → readReg (LocState.regs (floc fs)) r′ ≡ SV-Ptr loc)
store-at-target-ptr prog fs r′ r k =
  lift-site (instr-store r (p-at r′ k)) (λ _ ()) (λ _ _ ()) _ (λ src fs₀ → RW.store-at-target-ptr src fs₀ r′ r k) (λ _ _ _ c → c) prog fs

-- D454's site facts, lifted
load-at-gate : ∀ prog (fs : FlatState) (r′ r : AbstractReg) (k : ℕ) (loc : ValueLocation FS) → RunLow prog fs → LocState.halted (floc fs) ≡ false
             → fetch prog (fpc fs) ≡ just (instr-load (s-word (p-at r′ k)) r) → readReg (LocState.regs (floc fs)) r′ ≡ SV-Ptr loc
             → ExecFinal.frame-gate {FS} (falloc fs) k (just loc) ≡ just loc
load-at-gate prog fs r′ r k loc =
  lift-site (instr-load (s-word (p-at r′ k)) r) (λ _ ()) (λ _ _ ()) _ (λ src fs₀ rn h f → RW.load-at-gate-wf src fs₀ r′ r k loc rn h f) (λ _ _ _ c → c) prog fs

store-at-gate : ∀ prog (fs : FlatState) (r′ r : AbstractReg) (k : ℕ) (loc : ValueLocation FS) → RunLow prog fs → LocState.halted (floc fs) ≡ false
              → fetch prog (fpc fs) ≡ just (instr-store r (p-at r′ k)) → readReg (LocState.regs (floc fs)) r′ ≡ SV-Ptr loc
              → ExecFinal.frame-gate {FS} (falloc fs) k (just loc) ≡ just loc
store-at-gate prog fs r′ r k loc =
  lift-site (instr-store r (p-at r′ k)) (λ _ ()) (λ _ _ ()) _ (λ src fs₀ rn h f → RW.store-at-gate-wf src fs₀ r′ r k loc rn h f) (λ _ _ _ c → c) prog fs

stack-load-at-written : ∀ prog (fs : FlatState) (r′ r : AbstractReg) (k : ℕ) (f : Frame) (j : ℕ) → RunLow prog fs
                      → LocState.halted (floc fs) ≡ false → fetch prog (fpc fs) ≡ just (instr-load (s-word (p-at r′ k)) r)
                      → readReg (LocState.regs (floc fs)) r′ ≡ SV-Ptr (AtStack f j)
                      → ExecFinal.frame-gate {FS} (falloc fs) k (just (AtStack f j)) ≡ just (AtStack f j)
                      → LocState.stackMem (floc fs) f (k Data.Nat.+ j) ≡ nothing → ⊥
stack-load-at-written prog fs r′ r k f j =
  lift-site (instr-load (s-word (p-at r′ k)) r) (λ _ ()) (λ _ _ ()) _ (λ src fs₀ rn h ft → RW.stack-load-at-written-wf src fs₀ r′ r k f j rn h ft) (λ _ _ _ c → c) prog fs

addr-at-not-stack : ∀ prog (fs : FlatState) (r′ r : AbstractReg) (k : ℕ) (f : Frame) (j : ℕ) → RunLow prog fs
                  → LocState.halted (floc fs) ≡ false → fetch prog (fpc fs) ≡ just (instr-load (s-addr-at r′ k) r)
                  → readReg (LocState.regs (floc fs)) r′ ≡ SV-Ptr (AtStack f j) → ⊥
addr-at-not-stack prog fs r′ r k f j =
  lift-site (instr-load (s-addr-at r′ k) r) (λ _ ()) (λ _ _ ()) _ (λ src fs₀ rn h ft → RW.addr-at-not-stack-wf src fs₀ r′ r k f j rn h ft) (λ _ _ _ c → c) prog fs

addr-at-target-ptr : ∀ prog (fs : FlatState) (r′ r : AbstractReg) (k : ℕ) → RunLow prog fs → LocState.halted (floc fs) ≡ false
                   → fetch prog (fpc fs) ≡ just (instr-load (s-addr-at r′ k) r)
                   → Σ (ValueLocation FS) (λ loc → readReg (LocState.regs (floc fs)) r′ ≡ SV-Ptr loc)
addr-at-target-ptr prog fs r′ r k =
  lift-site (instr-load (s-addr-at r′ k) r) (λ _ ()) (λ _ _ ()) _ (λ src fs₀ → RW.addr-at-target-ptr src fs₀ r′ r k) (λ _ _ _ c → c) prog fs

addr-at-in-block : ∀ prog (fs : FlatState) (r′ r : AbstractReg) (k : ℕ) (hl : HeapLocation) → RunLow prog fs
                 → LocState.halted (floc fs) ≡ false → fetch prog (fpc fs) ≡ just (instr-load (s-addr-at r′ k) r)
                 → readReg (LocState.regs (floc fs)) r′ ≡ SV-Ptr (AtDynamic hl)
                 → ExecFinal.in-block? {FS} (block-size (falloc fs)) (AtDynamic (offsetHL hl k)) ≡ true
addr-at-in-block prog fs r′ r k hl =
  lift-site (instr-load (s-addr-at r′ k) r) (λ _ ()) (λ _ _ ()) (λ g → readReg (LocState.regs (floc g)) r′ ≡ SV-Ptr (AtDynamic hl)
                                       → ExecFinal.in-block? {FS} (block-size (falloc g)) (AtDynamic (offsetHL hl k)) ≡ true)
    (λ src fs₀ rn h f → RW.addr-at-in-block src fs₀ r′ r k hl rn h f) (λ _ _ _ c → c) prog fs

addr-at-inbounds : ∀ prog (fs : FlatState) (r′ r : AbstractReg) (k : ℕ) (hl : HeapLocation) → RunLow prog fs
                 → LocState.halted (floc fs) ≡ false → fetch prog (fpc fs) ≡ just (instr-load (s-addr-at r′ k) r)
                 → readReg (LocState.regs (floc fs)) r′ ≡ SV-Ptr (AtDynamic hl)
                 → heap-offset (offsetHL hl k) < block-size (falloc fs) (ref-id (heap-ref (offsetHL hl k)))
addr-at-inbounds prog fs r′ r k hl =
  lift-site (instr-load (s-addr-at r′ k) r) (λ _ ()) (λ _ _ ()) (λ g → readReg (LocState.regs (floc g)) r′ ≡ SV-Ptr (AtDynamic hl)
                                       → heap-offset (offsetHL hl k) < block-size (falloc g) (ref-id (heap-ref (offsetHL hl k))))
    (λ src fs₀ rn h f → RW.addr-at-inbounds src fs₀ r′ r k hl rn h f) (λ _ _ _ c → c) prog fs

store-at-in-block : ∀ prog (fs : FlatState) (r′ r : AbstractReg) (k : ℕ) (hl : HeapLocation) → RunLow prog fs
                  → LocState.halted (floc fs) ≡ false → fetch prog (fpc fs) ≡ just (instr-store r (p-at r′ k))
                  → readReg (LocState.regs (floc fs)) r′ ≡ SV-Ptr (AtDynamic hl)
                  → ExecFinal.in-block? {FS} (ExecFinal.live-size {FS} (falloc fs)) (AtDynamic (offsetHL hl k)) ≡ true
store-at-in-block prog fs r′ r k hl =
  lift-site (instr-store r (p-at r′ k)) (λ _ ()) (λ _ _ ()) (λ g → readReg (LocState.regs (floc g)) r′ ≡ SV-Ptr (AtDynamic hl)
                                        → ExecFinal.in-block? {FS} (ExecFinal.live-size {FS} (falloc g)) (AtDynamic (offsetHL hl k)) ≡ true)
    (λ src fs₀ rn h f → RW.store-at-in-block src fs₀ r′ r k hl rn h f) (λ _ _ _ c → c) prog fs

store-at-inbounds : ∀ prog (fs : FlatState) (r′ r : AbstractReg) (k : ℕ) (hl : HeapLocation) → RunLow prog fs
                  → LocState.halted (floc fs) ≡ false → fetch prog (fpc fs) ≡ just (instr-store r (p-at r′ k))
                  → readReg (LocState.regs (floc fs)) r′ ≡ SV-Ptr (AtDynamic hl)
                  → heap-offset (offsetHL hl k) < block-size (falloc fs) (ref-id (heap-ref (offsetHL hl k)))
store-at-inbounds prog fs r′ r k hl =
  lift-site (instr-store r (p-at r′ k)) (λ _ ()) (λ _ _ ()) (λ g → readReg (LocState.regs (floc g)) r′ ≡ SV-Ptr (AtDynamic hl)
                                        → heap-offset (offsetHL hl k) < block-size (falloc g) (ref-id (heap-ref (offsetHL hl k))))
    (λ src fs₀ rn h f → RW.store-at-inbounds src fs₀ r′ r k hl rn h f) (λ _ _ _ c → c) prog fs

------------------------------------------------------------------------
-- THE FRAME, LINK AND RETURN FACTS. The lift maps the return stack and the
-- link register element-wise (`ret-map`), so a cons stays a cons and a link
-- stays a link; frames and memory are the base's.
------------------------------------------------------------------------
entry-empty : ∀ prog (fs : FlatState) (ℓ : EntryId) (bb : ℕ) → RunLow prog fs
            → fetch prog (fpc fs) ≡ just (instr-ctrl (c-entry ℓ bb))
            → frame-slots (falloc fs) ≡ 0
entry-empty prog fs ℓ bb =
  lift-site′ (instr-ctrl (c-entry ℓ bb)) (λ _ ()) (λ _ _ ()) (λ g → frame-slots (falloc g) ≡ 0)
    (λ src fs₀ r f → RW.entry-empty src fs₀ ℓ bb r f) (λ _ _ _ c → c) prog fs

entry-link : ∀ prog (fs : FlatState) (ℓ : EntryId) (bb : ℕ) → RunLow prog fs
           → fetch prog (fpc fs) ≡ just (instr-ctrl (c-entry ℓ bb))
           → Σ ℕ (λ r → flink fs ≡ just r)
entry-link prog fs ℓ bb =
  lift-site′ (instr-ctrl (c-entry ℓ bb)) (λ _ ()) (λ _ _ ()) (λ g → Σ ℕ (λ r → flink g ≡ just r))
    (λ src fs₀ r f → RW.entry-link src fs₀ ℓ bb r f)
    (λ src fs₀ p (r , e) → L.ret-map src r , cong (mmap (L.ret-map src)) e) prog fs

entry-ret : ∀ prog (fs : FlatState) (ℓ : EntryId) (bb : ℕ) → RunLow prog fs
          → fetch prog (fpc fs) ≡ just (instr-ctrl (c-entry ℓ bb))
          → Σ ℕ (λ rpc → Σ (List ℕ) (λ rest → fret fs ≡ rpc ∷ rest))
entry-ret prog fs ℓ bb =
  lift-site′ (instr-ctrl (c-entry ℓ bb)) (λ _ ()) (λ _ _ ()) (λ g → Σ ℕ (λ rpc → Σ (List ℕ) (λ rest → fret g ≡ rpc ∷ rest)))
    (λ src fs₀ r f → RW.entry-ret src fs₀ ℓ bb r f)
    (λ src fs₀ p (rpc , rest , e) → L.ret-map src rpc , map (L.ret-map src) rest , cong (map (L.ret-map src)) e)
    prog fs

-- B1.7b (D458): a reached return passed the machine's gate (`Flat.ret-ok`, the run sound)
ret-site-owes : ∀ prog (fs : FlatState) (b : ℕ) → RunLow prog fs → LocState.halted (floc fs) ≡ false
              → fetch prog (fpc fs) ≡ just (instr-ctrl (c-ret b))
              → Σ ℕ (λ rpc → Σ (List ℕ) (λ rest → fret fs ≡ rpc ∷ rest))
ret-site-owes prog fs b r h f = proj₁ (ret-ok b fs (step-ok prog fs _ r h f))

ret-budget-matches : ∀ prog (fs : FlatState) (b : ℕ) → RunLow prog fs → LocState.halted (floc fs) ≡ false
                   → fetch prog (fpc fs) ≡ just (instr-ctrl (c-ret b))
                   → b ≡ frame-slots (falloc fs)
ret-budget-matches prog fs b r h f = proj₂ (ret-ok b fs (step-ok prog fs _ r h f))

-- …and the frame in force is a call's, no pushed word's (plan 0.159)
ret-by-call : ∀ prog (fs : FlatState) (b : ℕ) → RunLow prog fs → LocState.halted (floc fs) ≡ false
            → fetch prog (fpc fs) ≡ just (instr-ctrl (c-ret b)) → FlatMachine.by-call {FS} (AllocState.marks (falloc fs)) ≡ true
ret-by-call prog fs b r h f = go (FlatMachine.retView {FS} b fs)
  where
    t≢f : true ≡ false → ⊥
    t≢f ()

    go : FlatMachine.RetPost {FS} b fs → FlatMachine.by-call {FS} (AllocState.marks (falloc fs)) ≡ true
    go (FlatMachine.rp-ret _ _ _ ce _ _) = ce
    go (FlatMachine.rp-fault e)          = ⊥-elim (t≢f (trans (sym (cong (λ z → LocState.faulted (floc z)) e)) (step-ok prog fs _ r h f)))

-- a pending link means a call just happened, and the base run says so at every
-- instruction that is not an entry; a check is never one either
run-link-nothing : ∀ prog (fs : FlatState) → RunLow prog fs → ∀ {i : AbstractInstr}
                 → fetch prog (fpc fs) ≡ just i → (∀ k → i ≡ instr-room k → ⊥)
                 → (∀ (ℓ : EntryId) (bb : ℕ) → fetch prog (fpc fs) ≡ just (instr-ctrl (c-entry ℓ bb)) → ⊥)
                 → flink fs ≡ nothing
run-link-nothing .(room-checks src) .(L.lift src fs₀ p) (mkRunLow src fs₀ p refl r refl pc) f nr ne
  with low-view src fs₀ p pc f
... | at-check k e _ = ⊥-elim (nr k e)
... | at-image _ refl _ _ =
  cong (mmap (L.ret-map src))
    (RW.run-link-nothing src fs₀ r (λ ℓ bb fe → ne ℓ bb (trans (fetch-room src (fpc fs₀)) (cong (mmap (re (rsv-of src))) fe))))

-- a return finds a saved frame (the base run's frames, `RetMatch`)
ret-saved : ∀ prog (fs : FlatState) → RunLow prog fs → ∀ rpc rest → fret fs ≡ rpc ∷ rest
          → Σ Frame (λ f₀ → Σ ℕ (λ b₀ → Σ (List (Frame × ℕ)) (λ frs → saved-frames (falloc fs) ≡ (f₀ , b₀) ∷ frs)))
ret-saved .(room-checks src) .(L.lift src fs₀ p) (mkRunLow src fs₀ p refl r refl pc) rpc rest req
  = go refl (RW.FrameWF.fw-stack (RW.run-frame-wf-at src fs₀ r)) req
  where
    go : ∀ {frs ms rs} → saved-frames (falloc fs₀) ≡ frs → RW.RetMatch src frs ms rs → map (L.ret-map src) rs ≡ rpc ∷ rest
       → Σ Frame (λ f₀ → Σ ℕ (λ b₀ → Σ (List (Frame × ℕ)) (λ frs′ → saved-frames (falloc fs₀) ≡ (f₀ , b₀) ∷ frs′)))
    go e (RW.rm-∷ _ _) _ = _ , _ , _ , e
    go e (RW.rm-w _)   _ = _ , _ , _ , e
    go e RW.rm-[]      ()

-- the emitter's fences: what an image instruction may be (a check is one)
frame-op-absurd : ∀ prog (fs : FlatState) (i : AbstractInstr) → RunLow prog fs
                → fetch prog (fpc fs) ≡ just i → (∀ k → i ≡ instr-room k → ⊥) → ImageI i
frame-op-absurd .(room-checks src) .(L.lift src fs₀ p) i (mkRunLow src fs₀ p refl r refl pc) f nr
  with low-view src fs₀ p pc f
... | at-check k e _ = ⊥-elim (nr k e)
... | at-image y _ fy ey =
  subst ImageI ey (subst (λ X → X) (sym (re-inv ImageI (λ _ _ _ → refl) (rsv-of src) y)) (RW.frame-op-absurd src fs₀ y (run-emitted r) fy))

-- (plan 0.159 P1) …one the arch layer covers: no push, no free list a loop holds
covered-at : ∀ prog (fs : FlatState) (i : AbstractInstr) → RunLow prog fs → fetch prog (fpc fs) ≡ just i → CoveredI i
covered-at .(room-checks src) .(L.lift src fs₀ p) i (mkRunLow src fs₀ p refl r refl pc) f = go (low-view src fs₀ p pc f)
  where
    go : LowView src fs₀ p i → CoveredI i
    go (at-check k refl _) = tt
    go (at-image y _ fy ey) =
      subst CoveredI ey (subst (λ X → X) (sym (re-inv CoveredI (λ _ _ _ → refl) (rsv-of src) y))
        (fetch-All {prog = src} {k = fpc fs₀} (Emitted.em-covered (run-emitted r)) fy))

-- a slot an instruction names is in the frame: the machine's slot gate (B1.7b)
slot-read-in-frame : ∀ prog (fs : FlatState) (slot : Slot) (i : AbstractInstr) → RunLow prog fs
                   → LocState.halted (floc fs) ≡ false
                   → fetch prog (fpc fs) ≡ just i → slot-of i ≡ just slot
                   → slot < frame-slots (falloc fs)
slot-read-in-frame prog fs slot i r h f so = slot-gate-ok i prog fs so (step-ok prog fs i r h f)

-- D470: the machine's free gate, passed at a reached free (it did not fault)
free-gate : ∀ prog (fs : FlatState) n → RunLow prog fs → LocState.halted (floc fs) ≡ false
          → fetch prog (fpc fs) ≡ just (instr-free-heap n)
          → (block-base? n (readReg (LocState.regs (floc fs)) Input1) (falloc fs) Data.Bool.Base.∧ reg-ok (LocState.regs (floc fs)) Input1) ≡ true
free-gate prog fs n r h f = straight-ok (instr-free-heap n) fs (step-ok prog fs (instr-free-heap n) r h f)

-- the state invariants: the lift keeps what they speak of
-- the store invariant (no forward pointer; every stored Int a word, D397)
run-flat-wf : ∀ prog (fs : FlatState) → RunLow prog fs → FlatWF fs
run-flat-wf .(room-checks src) .(L.lift src fs₀ p) (mkRunLow src fs₀ p refl r refl pc) =
  Data.Product.proj₁ (RW.run-wf-ptr-bounds src fs₀ r)
  where import Data.Product

run-ptr-bounds : ∀ prog (fs : FlatState) → RunLow prog fs → PtrBoundsWF fs
run-ptr-bounds .(room-checks src) .(L.lift src fs₀ p) (mkRunLow src fs₀ p refl r refl pc) = RW.run-ptr-bounds src fs₀ r

-- a direct call resolves (the entry scan commutes with the map)
emitted-call-fn-resolves : ∀ prog (fs : FlatState) {i} (f : CN) → FnCall i f → RunLow prog fs
                         → fetch prog (fpc fs) ≡ just i
                         → Σ ℕ (λ j → find-fn prog f ≡ just j)
emitted-call-fn-resolves .(room-checks src) .(L.lift src fs₀ p) {i} f c (mkRunLow src fs₀ p refl r refl pc) ft = at c (low-view src fs₀ p pc ft)
  where
    up : Σ ℕ (λ j → find-fn src f ≡ just j) → Σ ℕ (λ j → find-fn (room-checks src) f ≡ just j)
    up (j , e) = φ src j , trans (find-entry-room src (e-fn f)) (cong (mmap (φ src)) e)
    at : FnCall i f → LowView src fs₀ p i → Σ ℕ (λ j → find-fn (room-checks src) f ≡ just j)
    at fc-fn  (at-image _ _ fy ey) = up (RW.emitted-call-fn-resolves src fs₀ f fc-fn r (image-at {src} {fs₀} fy ey (λ _ _ ())))
    at fc-top (at-image _ _ fy ey) = up (RW.emitted-call-fn-resolves src fs₀ f fc-top r (image-at {src} {fs₀} fy ey (λ _ _ ())))

-- …and a closure call's shape: the machine's gate too (`Flat.call-ok`)
call-site-shape : ∀ prog (fs : FlatState) → RunLow prog fs → LocState.halted (floc fs) ≡ false
                → fetch prog (fpc fs) ≡ just instr-call-closure
                → Σ HeapLocation (λ hl → Σ LabelId (λ ℓ → Σ ℕ (λ j →
                    (fclosure fs ≡ SV-Ptr (AtDynamic hl))
                    × (LocState.heapMem (floc fs) (sucHL hl) ≡ just (SV-Code ℓ))
                    × (find-thunk prog ℓ ≡ just j))))
call-site-shape prog fs r h f = call-ok prog fs (step-ok prog fs _ r h f)

-- THE START IS BEHIND US: the base run past its pc 0 never fetches the start
start-behind : ∀ prog (fs : FlatState) (b rsv : ℕ) (r : RunLow prog fs) → (fpc (run-at r) ≡ 0 → ⊥)
             → fetch prog (fpc fs) ≡ just (instr-ctrl (c-start b rsv)) → ⊥
start-behind .(room-checks src) .(L.lift src fs₀ p) b rsv (mkRunLow src fs₀ p refl r refl pc) past ft
  with low-view src fs₀ p pc ft
... | at-check k () _
... | at-image y _ fy ey = by (start-back (rsv-of src) y b rsv ey)
  where by : Σ ℕ (λ r′ → y ≡ instr-ctrl (c-start b r′)) → ⊥
        by (r′ , e) = past (RW.start-at-zero src (fpc fs₀) b r′ (run-emitted r) (trans fy (cong just e)))

-- THE RUN GOES ON, PAST ITS START: `low-step`, and the base run is still past
-- pc 0 after it (a check leaves the base where it is; any other step is a base
-- step, and no base step lands on pc 0 — `RW.run-step-pc-pos`).
low-step-past : ∀ (prog : AbstractTrace) (fs : FlatState) (i : AbstractInstr) (r : RunLow prog fs)
              → fetch prog (fpc fs) ≡ just i → LocState.halted (floc fs) ≡ false
              → (fpc (run-at r) ≡ 0 → ⊥)
              → Σ (RunLow prog (flat-exec-instr i prog fs)) (λ r′ → fpc (run-at r′) ≡ 0 → ⊥)
low-step-past .(room-checks src) .(RoomSim.lift {FS} src fs₀ p) i (mkRunLow src fs₀ p refl r refl pc) f h past
  with low-view src fs₀ p pc f
... | at-check k refl sp = mkRunLow src fs₀ (suc p) refl r refl (inj₁ sp) , past
... | at-image y refl fy ey with RoomSim.step-lift {FS} src fs₀ y
...   | p′ , e , pr′ =
  mkRunLow src (flat-exec-instr y src fs₀) p′ refl
    (mkRunAt (run-em r) (reach-step y fs₀ (run-reach r) fy h))
    (trans (step-at src {y} ey (room-checks src) (RoomSim.lift {FS} src fs₀ (φ src (fpc fs₀)))) e) pr′
  , RW.run-step-pc-pos src fs₀ y r fy

-- a code address the image loads names a body that exists (the base image's
-- fact, `RW.emitted-code-addr-has-body`; the entry scan commutes)
code-addr-has-body : ∀ prog (fs : FlatState) (ℓ : LabelId) r → RunLow prog fs
                   → fetch prog (fpc fs) ≡ just (instr-load (s-code ℓ) r)
                   → Σ ℕ (λ j → find-thunk prog ℓ ≡ just j)
code-addr-has-body .(room-checks src) .(L.lift src fs₀ p) ℓ r′ (mkRunLow src fs₀ p refl r refl pc) ft
  with low-view src fs₀ p pc ft
... | at-check k () _
... | at-image _ _ fy ey with base
  where
    base : Σ ℕ (λ j → find-thunk src ℓ ≡ just j)
    base = em-code (run-em r) (fpc fs₀) ℓ r′ (image-at {src} {fs₀} fy ey (λ _ _ ()))
...   | j , e = φ src j , trans (find-entry-room src (e-thunk ℓ)) (cong (mmap (φ src)) e)

-- a step that is not a check moves the base run on — past its pc 0, whatever
-- it was before (no base step lands on pc 0, `RW.run-step-pc-pos`)
low-step-image : ∀ (prog : AbstractTrace) (fs : FlatState) (i : AbstractInstr) (r : RunLow prog fs)
               → fetch prog (fpc fs) ≡ just i → LocState.halted (floc fs) ≡ false
               → (∀ k → i ≡ instr-room k → ⊥)
               → Σ (RunLow prog (flat-exec-instr i prog fs)) (λ r′ → fpc (run-at r′) ≡ 0 → ⊥)
low-step-image .(room-checks src) .(RoomSim.lift {FS} src fs₀ p) i (mkRunLow src fs₀ p refl r refl pc) f h nr
  with low-view src fs₀ p pc f
... | at-check k e _ = ⊥-elim (nr k e)
... | at-image y refl fy ey with RoomSim.step-lift {FS} src fs₀ y
...   | p′ , e , pr′ =
  mkRunLow src (flat-exec-instr y src fs₀) p′ refl
    (mkRunAt (run-em r) (reach-step y fs₀ (run-reach r) fy h))
    (trans (step-at src {y} ey (room-checks src) (RoomSim.lift {FS} src fs₀ (φ src (fpc fs₀)))) e) pr′
  , RW.run-step-pc-pos src fs₀ y r fy

-- A RETURN LANDS ON A CHECK (plan 0.123 A.4 step 5, the budget): the base run's
-- return addresses are one past a call (`RetMatch`, D094), the lift maps one past
-- a call to one past its image, and the pass put a check right there.
ret-lands-check : ∀ prog (fs : FlatState) → RunLow prog fs → ∀ rpc rest → fret fs ≡ rpc ∷ rest
                → Σ Room (λ k → fetch prog rpc ≡ just (instr-room k))
ret-lands-check .(room-checks src) .(L.lift src fs₀ p) (mkRunLow src fs₀ p refl r refl pc) rpc rest req
  = go (RW.FrameWF.fw-stack (RW.run-frame-wf-at src fs₀ r)) req
  where
    open import Once.CCC.Codegen.RoomChecksFacts (FrameSemantics.fs-rooms FS) using (module NeedFacts)
    open NeedFacts {FS} using (boundary-next; call-boundary)
    go : ∀ {frs ms rs} → RW.RetMatch src frs ms rs → map (L.ret-map src) rs ≡ rpc ∷ rest
       → Σ Room (λ k → fetch (room-checks src) rpc ≡ just (instr-room k))
    go RW.rm-[]     ()
    go (RW.rm-w m)  e = go m e
    go (RW.rm-∷ (q , refl , c , fq , ci) _) e =
      subst (λ z → Σ Room (λ k → fetch (room-checks src) z ≡ just (instr-room k))) (cong head′ e)
        (boundary-next src (φ src q) (trans (fetch-room src q) (cong (mmap (re (rsv-of src))) fq)) (trans (re-boundary? (rsv-of src) c) (call-boundary c ci)))
      where head′ : List ℕ → ℕ
            head′ []      = 0
            head′ (x ∷ _) = x

-- A CHECK COVERS EXACTLY WHAT FOLLOWS IT (plan 0.123 A.4 step 5): the run's image
-- is a program image, which has no checks of its own (`image-noroom`), so every
-- check of the lowered image holds the measure past it (`check-k`).
check-need : ∀ prog (fs : FlatState) → RunLow prog fs → ∀ k
           → fetch prog (fpc fs) ≡ just (instr-room k)
           → k ≡ need prog (suc (fpc fs))
check-need .(room-checks src) .(L.lift src fs₀ p) (mkRunLow src fs₀ p refl r refl pc) k f =
  trans (check-k src noroom p k f)
        (cong₂ (λ T o → till-check T o (Data.List.drop (suc p) (room-checks src)))
               (sym (tbl-room src noroom)) (sym (before-suc o-start (room-checks src) p f)))
  where
    import Data.List
    open import Once.CCC.Machine.FrameFree using (ImageI)
    open import Once.CCC.Codegen.RoomChecks using (till-check)
    open import Once.CCC.Codegen.StackDepth using (o-start)
    open import Relation.Binary.PropositionalEquality.Core using (cong₂)
    open import Once.CCC.Codegen.RoomChecksFacts (FrameSemantics.fs-rooms FS) using (module CheckK; image-noroom; tbl-room; NoRoom)
    open CheckK {FS} using (check-k; before-suc)
    noroom : NoRoom src
    noroom = image-noroom src (em-image (RunAt.run-em r))

------------------------------------------------------------------------
-- D490: WHAT THE BUDGET KNOWS OF THE LOWERED IMAGE, statically — its checks were
-- placed by a certified depth table (`pick-cert`), and nothing falls through
-- into an entry (`em-guard`, across the checks)
------------------------------------------------------------------------
open import Once.CCC.Codegen.StackDepth using (Cert; o-start; kind; entry-k)
open Rooms (FrameSemantics.fs-rooms FS) using (tbl)
open import Once.CCC.Codegen.RoomChecksFacts (FrameSemantics.fs-rooms FS) using (module PickCert; module NoFall; image-noroom; tbl-room; NoRoom)
open PickCert {FS} using (pick-cert)
open NoFall {FS} using (FF; FF-room; leaves?)

low-cert : ∀ {prog fs} → RunLow prog fs → Cert (tbl prog) prog
low-cert (mkRunLow src fs₀ p refl r refl pc) =
  subst (λ T → Cert T (room-checks src)) (sym (tbl-room src noroom)) (pick-cert src)
  where noroom = image-noroom src (em-image (RunAt.run-em r))

private
  guard-ff : ∀ (src : AbstractTrace) → GuardAt src → FF src
  guard-ff src g q x f e = go (proj₂ (proj₂ w)) (cong pred (proj₁ (proj₂ w)))
    where
      ent : Σ EntryId (λ m → Σ ℕ (λ b → x ≡ instr-ctrl (c-entry m b)))
      ent = is-entry x e
        where
          is-entry : ∀ (y : AbstractInstr) → entry-k (kind y) ≡ true → Σ EntryId (λ m → Σ ℕ (λ b → y ≡ instr-ctrl (c-entry m b)))
          is-entry (instr-load _ _) ()
          is-entry (instr-store _ _) ()
          is-entry (instr-ctrl (c-entry m b)) _ = m , b , refl
          is-entry (instr-ctrl (c-label _)) ()
          is-entry (instr-ctrl (c-jmp _)) ()
          is-entry (instr-ctrl (c-branch-tag-zero _)) ()
          is-entry (instr-ctrl (c-ret _)) ()
          is-entry (instr-ctrl (c-call-fn _)) ()
          is-entry (instr-ctrl (c-start _ _)) ()
          is-entry (instr-ctrl c-leave) ()
          is-entry instr-call-closure ()
          is-entry (instr-sigop _) ()
          is-entry instr-save-closure-reg ()
          is-entry (instr-alloc-heap ar _) ()
          is-entry (instr-reg-op _) ()
          is-entry (instr-free-heap _) ()
          is-entry (instr-room _) ()
      pred : ℕ → ℕ
      pred zero    = zero
      pred (suc n) = n
      w = g (suc q) (proj₁ ent) (proj₁ (proj₂ ent)) (trans f (cong just (proj₂ (proj₂ ent))))
      go : ∀ {q′} → ((Σ LabelId (λ m → fetch src q′ ≡ just (instr-ctrl (c-jmp m))))
                    Data.Sum.⊎ (Σ ℕ (λ b → fetch src q′ ≡ just (instr-ctrl (c-ret b))))
                    Data.Sum.⊎ (fetch src q′ ≡ just (instr-ctrl c-leave)))
         → q ≡ q′ → Σ AbstractInstr (λ y → fetch src q ≡ just y × leaves? y ≡ true)
      go (inj₁ (m , fq))        refl = instr-ctrl (c-jmp m) , fq , refl
      go (inj₂ (inj₁ (b , fq))) refl = instr-ctrl (c-ret b) , fq , refl
      go (inj₂ (inj₂ fq))       refl = instr-ctrl c-leave , fq , refl

low-ff : ∀ {prog fs} → RunLow prog fs → FF prog
low-ff (mkRunLow src fs₀ p refl r refl pc) =
  FF-room src (guard-ff src (Emitted.em-guard (RunAt.run-em r)))

-- ★ (plan 0.159 arm 2, step 3c-C3) the image's push tables (`CCC.Codegen.PushZones`) — where a function runs with
-- words pushed, and the room it has left — DECIDED on the image (`CCC.Codegen.PushCheck.pushOK?`, as `covered?` is,
-- D819): an image the check passes has its certificate (`pushCert`); OWED only for one it refuses
module PushCertOwed where
  open import Once.CCC.Codegen.PushZones {FS} using (PushCert)
  open import Once.CCC.Codegen.PushCheck {FS} using (pushOK?)
  postulate
    low-push-owed : ∀ {prog fs} → RunLow prog fs → pushOK? prog ≡ false → PushCert prog

low-push : ∀ {prog fs} → RunLow prog fs → Once.CCC.Codegen.PushZones.PushCert {FS} prog
low-push {prog} r = by (Once.CCC.Codegen.PushCheck.pushOK? {FS} prog) refl
  where
    by : ∀ b → Once.CCC.Codegen.PushCheck.pushOK? {FS} prog ≡ b → Once.CCC.Codegen.PushZones.PushCert {FS} prog
    by true  e = Once.CCC.Codegen.PushCheck.pushCert {FS} prog e
    by false e = PushCertOwed.low-push-owed r e
