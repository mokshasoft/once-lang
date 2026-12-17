-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.ArchCorrectness.FlatCore.RunContext
--
-- THE RUN CONTEXT, extracted from `ConcFlatSim` (Plan 0.63, 2026-08-05) and
-- generalised off x86-64 (Plan 0.65 G1, 2026-08-11).
--
-- ARCH-GENERIC. Nothing here mentions a machine: `EntryLike`, `Reachable`,
-- `Emitted` and `RunAt` are statements about the FLAT machine and the emitted
-- trace. The only thing x86-64 was supplying is the NUMBER `slot-size`, for
-- `word-eq`. That is a parameter now, so the three arches share one definition
-- instead of three copies that have to be kept in step.
--
-- Why it is its own module: the correspondence's honest RESOURCE bounds
-- (heap room, stack room) must become PARAMETERS of `ConcFlatSim` rather than
-- postulates inside it — `agda --safe` rejects every postulate outright, so
-- the endgame is a cone with none, and each remaining assumption visible in
-- the apex theorem's TYPE. A module parameter's type has to be expressible
-- BEFORE the module body, and those bounds are conditioned on `RunAt`
-- (without that conditioning they are refutable — the 2026-07-30 vacuity
-- lesson). So `RunAt` has to live one layer down. That is all this module is.
------------------------------------------------------------------------

open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics)
open FrameSemantics using (frame-word; fs-interp)
open import Once.IR.Semantics.Trace using (module Interp)
open Interp using (sig)
open import Data.Nat.Base using (ℕ)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)

-- Plan 0.63 (D089): parameterised by the DEFINITION'S identity, which keys its
-- labels. `o` is constant for a whole definition, so it belongs on the module
-- rather than on every lemma — which is what keeps the statements below
-- UNCHANGED: the emitter is imported APPLIED, so each call site reads as before.
open import Once.Spec.Name using (CanonicalName)

module Once.Adequacy.ArchCorrectness.FlatCore.RunContext (o : CanonicalName)
  (FS : FrameSemantics)
  -- the arch's slot width (8 on x86-64 and riscv64, 4 on x86-32) — the one
  -- thing this module used to import from a target
  (slot-size : ℕ)
  (word-eq : frame-word FS ≡ slot-size)
  where

open import Data.Bool.Base using (false)
open import Data.Maybe.Base using (just; nothing)
open import Data.Empty using (⊥)
open import Data.Product.Base using (Σ; _×_)
open import Data.List.Base using ([])
open import Data.List.Relation.Unary.All using (All)
open import Data.Sum.Base using (_⊎_)
open import Data.Nat.Base using (suc; _*_)
open import Once.CCC.Machine.FrameFree using (ImageI; CoveredI)
open import Once.CCC.Machine.AllocMin using (AllocMinI)
open import Once.CCC.Machine.FnCall using (FnCall)
open import Once.CCC.Machine.TagBound using (TagI)
open import Once.CCC.Label using (LabelId; EntryId)
open import Relation.Binary.PropositionalEquality.Core using (refl)

open import Once.CCC.Machine.SMCore
open AllocState using (current-frame; next-slot; saved-frames; block-size; frame-slots)
open LocState using (halted; heapMem; stackMem; regs)
open import Once.CCC.Machine.Locations using (ValueLocation)
open import Once.Type using (FitsInReg)
open import Once.Semantics.Machine using (module Value)
open Value using (⟦_⟧)
open import Once.CCC.Machine.Flat
open import Once.CCC.Machine.ZeroFlag using (ZfGuard)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open FlatStepsAPI {FS} using (Sound; sound-step)
open FlatMachine {FS}
open FlatState using (fpc; floc; falloc; fret; flink)
open import Once.IR using (IR)
open import Once.IRTy using (Unit)
open import Once.Denotation.Program using (IRFun; irProgram; LinkedProgram)
open import Data.List.Base using (List)
open import Once.CCC.Machine.LeafPoints {FS} using (Multiple; Leaves)

-- A state a program can START in: at the first instruction, running, with nothing
-- allocated on either side. (The apex's entry state is one — see `entry-run`.)
-- NB: NOT `frame-slots ≡ 0`. The loader hands `main` a frame the per-arch prologue
-- has already reserved (`subq $budget*8, %rsp`), and `ir-to-trace` emits no frame
-- op that could reserve one later — so a start state whose `frame-slots` is 0 would
-- make the live stack window empty FOR THE WHOLE RUN, and every "the slot this
-- instruction reads is in frame" residual false. `FlatFromObs.entry-s` therefore
-- starts at `ir-stack-budget`, and this predicate leaves `frame-slots` free.
EntryLike : FlatState → Set
EntryLike fs = (fpc fs ≡ 0)
             × (halted (floc fs) ≡ false)
             × (next-slot (falloc fs) ≡ 0)
             × (saved-frames (falloc fs) ≡ [])
             -- …and the GHOST RETURN STACK is empty too (Plan 0.63). Without
             -- this a "start" state could arrive already owing a return, and
             -- the frame stack and the return stack — which `c-thunk`/`c-ret`
             -- push and pop TOGETHER — would not be relatable. True of the
             -- apex's entry state by construction (`mkFlat` defaults it).
             × (fret fs ≡ [])
             × (∀ hl → heapMem (floc fs) hl ≡ nothing)
             × (∀ f k → stackMem (floc fs) f k ≡ nothing)
             × (∀ r → block-size (falloc fs) r ≡ 0)
             -- …and NO REGISTER holds a pointer AT ALL. Every entry register
             -- is the tag filler `SV-Tag 0` (D074), so this is true of the
             -- entry state by construction. STRENGTHENED 2026-08-01 from "no
             -- stack pointer": with the block sizes all 0, a dynamic filler
             -- pointer would refute the pointer-bounds invariant at entry the
             -- same way a stack filler would refute the stack-pointer one —
             -- this component starts BOTH invariants (and the store-WF one)
             -- off (`entry-stack-ptr` / `entry-ptr-bounds` / `entry-flat-wf`).
             × (∀ (r : AbstractReg) (loc : ValueLocation FS)
                → readReg (regs (floc fs)) r ≡ SV-Ptr loc → ⊥)
             -- …and NO UNSPILLED RETURN (plan 0.65 G2, 2026-08-16). `flink`
             -- marks the one-step call window, and a start state is not in
             -- one — it has not been called from anywhere. True of the apex's
             -- entry state by construction (`mkFlat` defaults it), and it is
             -- the base case of `run-link-at-thunk`: without it a "start"
             -- state could claim a pending return that no call ever made.
             × (flink fs ≡ nothing)
             -- …and NO REGISTER holds a literal (D397): the entry registers are
             -- the tag filler, so the store-WF invariant's word range (every
             -- stored `Int` below the modulus) starts off too (`entry-flat-wf`).
             × (∀ (r : AbstractReg) {A} (p : FitsInReg A) (v : ⟦ A ⟧)
                → readReg (regs (floc fs)) r ≡ SV-Lit p v → ⊥)
             -- …and the Host starts the program at the alignment an external call
             -- needs (D772): a whole number of words (`FrameBounds`), aligned at
             -- every external call (`FrameAlign`).
             × Multiple (suc (FrameSemantics.frame-align FS) * slot-size) (FrameSemantics.frame-base FS (current-frame (falloc fs)))

-- …indexed by the STATIC SLOT BUDGET `B` the prologue reserved. The entry state
-- pins `frame-slots` to it (`reach-start`), and no reachable step can move it —
-- `ir-to-trace` emits no frame op, and the frame ops are the only writers of
-- `frame-slots`. That is what turns "the slot this instruction addresses is in
-- frame" from an assumption about arbitrary states into arithmetic about the
-- emitter's own frontier (`run-stack-slot` + `emitted-slot-below-budget` below).
data Reachable (prog : AbstractTrace) (B : ℕ) : FlatState → Set where
  reach-start : ∀ (fs : FlatState) → EntryLike fs
              → frame-slots (falloc fs) ≡ B
              -- D367: …and the run from the start NEVER FAULTS. Not a property
              -- of the code alone (a hand-built state can hold a non-pointer
              -- anywhere) but of the program's own run, which `ir-obs-correct`
              -- describes: the apex supplies it (`FlatFromObs.start-sound`),
              -- and every reached state inherits it (`reach-sound`).
              → Sound prog fs
              → Reachable prog B fs
  reach-step  : ∀ (i : AbstractInstr) (fs : FlatState)
              → Reachable prog B fs
              → fetch prog (fpc fs) ≡ just i
              → halted (floc fs) ≡ false
              → Reachable prog B (flat-exec-instr i prog fs)

-- …and the program is one the compiler EMITTED. Without this, a hand-picked
-- `prog` refutes the program-shape residuals AT THE ENTRY STATE (e.g.
-- `load-from-slot 5 ∷ []` reads a slot the entry frame does not have).
-- D244/D245: the program is a PROGRAM IMAGE — `main`'s unit, then every entry
-- of its function table (`ProgramImage`). A program whose table is empty is
-- `main`'s unit alone, the shape this module assumed before.
-- plan 0.146 B1.6: the program's facts the arch layer reads, as ONE bundle, in
-- place of "it is the old lowering's image" (`prog ≡ program-image …`), so that
-- any image meeting them — the old one (`RunWF.old-emitted`), the new core's —
-- runs on the arch layer. Each field is what a site lemma of `RunWF` read off
-- the old image; the last three are about the program's RUN (reachable states).
-- an entry is guarded: what precedes it does not fall through (a jump, a
-- return, or the program's leave, which halts where it stands: D456)
GuardAt : AbstractTrace → Set
GuardAt prog = ∀ p (ℓ : EntryId) (bb : ℕ) → fetch prog p ≡ just (instr-ctrl (c-entry ℓ bb))
             → Σ ℕ (λ q → (p ≡ suc q)
                   × ((Σ LabelId (λ m → fetch prog q ≡ just (instr-ctrl (c-jmp m))))
                      ⊎ (Σ ℕ (λ b → fetch prog q ≡ just (instr-ctrl (c-ret b))))
                      ⊎ (fetch prog q ≡ just (instr-ctrl c-leave))))

record Emitted (prog : AbstractTrace) : Set where
  field
    -- the start: pc 0 and nowhere else, at the program's stack budget
    em-budget : ℕ
    em-zero   : fetch prog 0 ≡ just (instr-ctrl (c-start em-budget start-stack-words))
    em-start  : ∀ k b r → fetch prog k ≡ just (instr-ctrl (c-start b r)) → k ≡ 0
    -- every instruction the arch layer covers, a heap block of two words at least
    em-image  : All ImageI prog
    -- (plan 0.159 P1) …of them the ones it proves today: no word pushed, no free list a loop holds (`CoveredI`)
    em-covered : All CoveredI prog
    em-alloc  : All AllocMinI prog
    -- D765 continued: every tag it loads is a coproduct injection's (0 or 1)
    em-tags   : All TagI prog
    -- a call names an entry; a code address names a body; an entry is guarded:
    -- what precedes it does not fall through (a jump, a return, or the
    -- program's leave, which halts where it stands: D456)
    em-calls  : ∀ k i f → fetch prog k ≡ just i → FnCall i f → Σ ℕ (λ j → find-fn prog f ≡ just j)
    em-code   : ∀ p (ℓ : LabelId) r → fetch prog p ≡ just (instr-load (s-code ℓ) r) → Σ ℕ (λ j → find-thunk prog ℓ ≡ just j)
    em-guard  : GuardAt prog
    -- every frame rounded, so that the stack pointer is aligned at an external call (D772)
    em-leaves : Leaves (FrameSemantics.frame-align FS) prog
    -- (decision B) each compare with 0 as a condition is of the register whose zero test the flags hold there
    -- (`ZeroFlag`'s walk; `VCode.Compile.ZfJoin` places them so): the flags fact the x86 lowering reads
    em-zf     : ZfGuard prog
    -- (B1.7b, D458: a slot in the frame, a closure call's cell, a return owed and its budget
    -- were run fields here; they are the machine's gates now, read off a sound run:
    -- `RunWF.slot-read-in-frame`, `call-site-shape`, `ret-site-owes`, `ret-budget-matches`)
open Emitted

-- (`CallI`, the two calls, lives beside the instruction set: `SMCore`.)

-- A call neither jumps nor returns.
call-not-jmp : ∀ (c : AbstractInstr) → CallI c → ∀ m → c ≡ instr-ctrl (c-jmp m) → ⊥
call-not-jmp c ci m refl = ci

call-not-ret : ∀ (c : AbstractInstr) → CallI c → ∀ b → c ≡ instr-ctrl (c-ret b) → ⊥
call-not-ret c ci b refl = ci

-- Every call in the image is linked (`Once.Denotation.Program.Linked`) — and
-- (plan 0.105) every FFI SigOp it calls is declared by the interpretation the
-- machine runs against.
LinkedImage : List IRFun → IR Unit Unit → Set
LinkedImage tbl ir = LinkedProgram (sig (fs-interp FS)) (irProgram tbl ir)

-- THE RUN CONTEXT every state/program fact below needs, as ONE record: the
-- program is `ir`'s emitted trace, and the state is reachable in a run that
-- started in `ir`'s reserved frame. The budget is tied to the SAME `ir` as the
-- program — bundling is what makes that possible (two separate hypotheses would
-- quantify over unrelated IRs, and "same trace ⇒ same budget" is not available).
record RunAt (prog : AbstractTrace) (fs : FlatState) : Set where
  constructor mkRunAt
  field
    -- the program's facts (plan 0.146 B1.6: a bundle, in place of the old image's equation)
    run-em    : Emitted prog
    -- plan 0.107: the run starts OUTSIDE every frame — `c-start` (pc 0) reserves
    -- the outermost one as an ordinary, proved step.
    run-reach : Reachable prog 0 fs
open RunAt

-- D367: a reached state's run never faults — the start's does, and a step
-- keeps it. What the site facts in `RunWF` are read off.
reach-sound : ∀ {prog B fs} → Reachable prog B fs → Sound prog fs
reach-sound (reach-start _ _ _ snd)    = snd
reach-sound (reach-step i fs r ftq h) = sound-step (reach-sound r) h ftq

run-sound : ∀ {prog fs} → RunAt prog fs → Sound prog fs
run-sound r = reach-sound (run-reach r)

run-emitted : ∀ {prog fs} → RunAt prog fs → Emitted prog
run-emitted r = run-em r
