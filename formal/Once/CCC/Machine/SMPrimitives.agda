-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- SlotMachine Proof Primitives
--
-- Minimal building blocks for SlotMachine correctness proofs.
--
-- CORE INSIGHT: Only two memory axioms + positive write characterization.
--
-- The two memory axioms:
--   read-write-same  : read from where you wrote → get written value
--   read-write-other : read from elsewhere → get original value
--
-- Positive write characterization:
--   instr-writes-mem : tells you exactly WHERE each instruction writes
--   TraceWritesAbove n : tells you the write set is {slots ≥ n}
--
-- Everything else DERIVES from these:
--   - "Preservation" = repeated application of read-write-other
--   - "Independence" = read-write-other + write-commute
--   - Final values = read-write-same on the last write
--
-- Architecture:
--   Level 1: Disjointness (structural facts about locations)
--   Level 2: Memory axioms (read-write-same, read-write-other, write-commute)
--   Level 3: Positive write characterization (WHERE each instr writes)
--   Level 4: Derived instruction lemmas
--   Level 5: Derived trace lemmas (by induction)
------------------------------------------------------------------------

module Once.CCC.Machine.SMPrimitives where

open import Data.Bool.Base using (true; false)
open import Data.List.Base using ([]; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Product.Base using (proj₁; proj₂; ∃-syntax)
open import Data.Unit.Base using (⊤)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; refl; trans; cong)
open import Relation.Nullary using (yes; no)

open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics)
open import Once.CCC.Machine.SMCore
import Once.CCC.Machine.ListOpKeeps
open AllocState using (current-frame; next-heap-ref; saved-frames)
open LocState using (heapMem; regs; stackMem; halted; ev-log; left; faulted)
open import Once.CCC.Machine.Locations using (AtStack; AtDynamic; ValueLocation)
open import Once.Memory.HeapAddress using (HeapLocation; _≟HL_; offsetHL)

------------------------------------------------------------------------
-- D175: THE `!!` HATCH IS GONE.
--
-- `postulate !! : ∀ {ℓ} {A : Set ℓ} → A` stood here, and
-- `Once.ProofObligation` exported an identical one. Every use is now a NAMED
-- postulate carrying its own type, so each assumption appears in the trust
-- base on its own and the AST dump can tell them apart — an anonymous `!!`
-- reachable from everywhere is one node, which is no ledger at all.
--
-- Naming them also separated kinds the hole had flattened: an interface
-- obligation the design intends (`sigop-preserves-halted` — a SigOp MAY halt
-- per its `EffectShape`; D270 made it the `InstrWF` premise it always was,
-- the postulate was `⊥` at a `Halts` SigOp), ordinary deferred proofs, and two REFUTABLE-prefixed
-- assumptions that are FALSE at `instr-alloc-heap` and were being supplied in
-- ARGUMENT position, where a hole reads as an ordinary application. (D269:
-- both, and the dead trace lemmas that consumed them, are deleted.)
--
-- Removing the definition is what keeps it gone: no future proof can reach
-- for `!!` without declaring what it is assuming.
------------------------------------------------------------------------

private
  variable
    FS : FrameSemantics

  -- Private helper to bring Frame into scope (not exported to avoid ambiguity)
  Frame : FrameSemantics → Set
  Frame FS = FrameSemantics.Frame FS

-- Open parameterized modules with explicit FS for module-level definitions
-- Note: These bring TraceSlotReadsBelow, exec-abstract, etc. into scope
-- with implicit {FS} parameter
module Ops {FS : FrameSemantics} where
  module MemOps′ = MemOps {FS}
  module AbstractExec′ = AbstractExec {FS}

------------------------------------------------------------------------
-- Level 1: Internal Helpers
--
-- Structural facts about ValueLocation used internally for proofs.
------------------------------------------------------------------------

-- Stack locations with different slots are disjoint (same frame)
-- Internal helper for converting slot ordering to location disjointness
stack-slot-disjoint : ∀ {FS : FrameSemantics} (f : Frame FS) (s₁ s₂ : ℕ) →
  s₁ ≢ s₂ → AtStack {FS} f s₁ ≢ AtStack f s₂
stack-slot-disjoint f s₁ s₂ s₁≢s₂ refl = s₁≢s₂ refl

-- Extract frame from stack location equality
stack-frame-injective : ∀ {FS : FrameSemantics} {f₁ f₂ : Frame FS} {s₁ s₂ : ℕ} →
  AtStack {FS} f₁ s₁ ≡ AtStack f₂ s₂ → f₁ ≡ f₂
stack-frame-injective refl = refl

-- Extract slot from stack location equality
stack-slot-injective : ∀ {FS : FrameSemantics} {f₁ f₂ : Frame FS} {s₁ s₂ : ℕ} →
  AtStack {FS} f₁ s₁ ≡ AtStack f₂ s₂ → s₁ ≡ s₂
stack-slot-injective refl = refl

------------------------------------------------------------------------
-- Level 2: Memory Operations
--
-- Fundamental read/write axioms and commutativity properties.
-- These are the symmetric primitives for reasoning about memory updates.
--
-- Key axioms:
--   readLoc-writeLoc-same  : read after write (same location)
--   readLoc-writeLoc-other : read after write (different location)
--   writeLoc-commute       : write-write commutativity
------------------------------------------------------------------------

module MemoryOps {FS : FrameSemantics} where
  open MemOps {FS}
  open FrameSemantics FS using (_≟F_; _≺_; ≺-irrefl)
  import Data.Nat as Nat
  open import Data.Empty using (⊥-elim)

  ------------------------------------------------------------------------
  -- Positive read-write-other lemmas (split by location structure)
  ------------------------------------------------------------------------

  -- Stack write, heap read: always disjoint (different constructors).
  -- Plan 0.13.2: v : StoredValue.

  -- Heap write, stack read: always disjoint (different constructors).
  -- Plan 0.13.2: v : StoredValue.

  -- heapMem equality implies readLoc equality for heap locations

  -- writeLoc commutes with register updates for AtDynamic locations.
  -- Plan 0.13.2: v : StoredValue.

  -- General writeLoc commutes with register updates for any location.
  -- Plan 0.13.2: v : StoredValue.

  ------------------------------------------------------------------------
  -- Positive stack slot preservation lemmas
  --
  -- These use ordering (<, ≺) instead of disjointness (≢) for positive reasoning.
  -- Key insight: ordering implies disjointness, so we derive ≢ internally.
  ------------------------------------------------------------------------

  -- Write to slot k, read from slot j where j < k: preserved (same frame)

  -- Write to slot j, read from slot k where j < k: preserved (same frame)

  -- Write to frame f₁, read from frame f₂ where f₁ ≺ f₂: preserved (ancestor frame)

  -- Read after write (same location)
  -- Uses writeLoc-read-same-stack from SMCore for stack locations.
  -- The heap case is a theorem (it was a `postulate`, reachable from the apex
  -- since plan 0.123): a heap write is `writeHeapMem`, total, so reading the
  -- location just written gives the value, once `hl ≟HL hl` is `yes`.
  -- Plan 0.13.2: lifted to StoredValue.
  readLoc-writeLoc-same-heap : ∀ (s : LocState FS) (hl : HeapLocation) (w : StoredValue FS) →
    readLoc (writeLocToHeap s hl w) (AtDynamic hl) ≡ just w
  readLoc-writeLoc-same-heap s hl w with hl ≟HL hl
  ... | yes _ = refl
  ... | no hl≢hl = ⊥-elim (hl≢hl refl)

  readLoc-writeLoc-same : ∀ (s : LocState FS) (loc : ValueLocation FS) (v : StoredValue FS) →
    readLoc (writeLoc s loc v) loc ≡ just v
  readLoc-writeLoc-same s (AtStack f k) v = writeLoc-read-same-stack s f k v
  readLoc-writeLoc-same s (AtDynamic hl) (SV-Ptr (AtStack f k)) = readLoc-writeLoc-same-heap s hl _
  readLoc-writeLoc-same s (AtDynamic hl) (SV-Ptr (AtDynamic v)) = readLoc-writeLoc-same-heap s hl _
  readLoc-writeLoc-same s (AtDynamic hl) (SV-Tag t)             = readLoc-writeLoc-same-heap s hl _
  readLoc-writeLoc-same s (AtDynamic hl) (SV-Lit p v)           = readLoc-writeLoc-same-heap s hl _
  readLoc-writeLoc-same s (AtDynamic hl) (SV-Code c)            = readLoc-writeLoc-same-heap s hl _


------------------------------------------------------------------------
-- Level 3: Instruction Characterization (POSITIVE)
--
-- KEY INSIGHT: Characterize WHERE each instruction writes, not where
-- it DOESN'T write. Preservation follows as a corollary.
--
-- For each instruction, we specify its EXACT write location:
--   instr-writes-slot : AbstractInstr → Maybe ℕ
--     store-at-slot k  → just k    (writes to slot k)
--     everything else  → nothing   (writes no stack slot)
--
--   instr-writes-mem : AbstractInstr → LocState → AllocState → Maybe ValueLocation
--     Computes the exact memory location written (if any)
--
-- This is POSITIVE characterization:
--   "store-at-slot 3 writes to slot 3" (not "doesn't write to slot 5")
--
-- Preservation DERIVES from positive characterization:
--   If loc ≢ write-location, then loc is preserved.
--
-- For traces, TraceWritesBelow n characterizes the write set positively:
--   "This trace writes to slots in {0, 1, ..., n-1}"
-- Then: "slot k ≥ n is not in write set → preserved"
------------------------------------------------------------------------

-- Slot-specific characterization (state-independent)
-- These are useful for trace analysis where we track slot bounds

-- What slot does this instruction write to? (store-at-slot, worklist-push)

-- What slot does this instruction read from? (load-from-slot, restore-input, worklist-pop)

------------------------------------------------------------------------
-- Positive Heap Write Characterization
--
-- Instead of negative "doesn't write to heap", we positively characterize
-- which heap location (if any) an instruction writes to, and whether
-- that write is within owned regions.
------------------------------------------------------------------------

-- What heap location does this instruction write to?
-- Returns nothing if instruction doesn't write to heap.
-- Returns nothing if writing to stack (not a heap write).
-- Helpers (no with-block) for the indirect-store cases.
instr-writes-heap-indirect-aux : StoredValue FS → Maybe HeapLocation
instr-writes-heap-indirect-aux (SV-Ptr (AtDynamic hl))    = just hl
instr-writes-heap-indirect-aux (SV-Ptr (AtStack _ _))     = nothing
instr-writes-heap-indirect-aux (SV-Tag _)                  = nothing
instr-writes-heap-indirect-aux (SV-Lit _ _)                = nothing
instr-writes-heap-indirect-aux (SV-Code _)                 = nothing

-- Plan 0.123 B.4 R1: `store-at k` writes the heap at the offset.
instr-writes-heap-at-aux : ℕ → StoredValue FS → Maybe HeapLocation
instr-writes-heap-at-aux k (SV-Ptr (AtDynamic hl))    = just (offsetHL hl k)
instr-writes-heap-at-aux k (SV-Ptr (AtStack _ _))     = nothing
instr-writes-heap-at-aux k (SV-Tag _)                  = nothing
instr-writes-heap-at-aux k (SV-Lit _ _)                = nothing
instr-writes-heap-at-aux k (SV-Code _)                 = nothing

-- instr-alloc-heap allocates a fresh ref; it doesn't write to an
-- existing heap cell. The newly-bumped ref's cell starts uninitialised.

-- Positive predicate: HeapLocation is in some region of the ownership set
data InSomeRegion : HeapLocation → HeapOwnership → Set where
  in-head : ∀ {hl region regions} →
    InRegion hl region →
    InSomeRegion hl (region ∷ regions)
  in-tail : ∀ {hl region regions} →
    InSomeRegion hl regions →
    InSomeRegion hl (region ∷ regions)


------------------------------------------------------------------------
-- Plan 0.14 Phase A.2: positive effect-class classification.
--
-- One classification per instruction (`instr-effect`). Lemmas then
-- pattern-match on effect-classes rather than re-classifying each
-- instruction along negative axes ("doesn't bump heap-ref", "doesn't
-- write stack", …). Adding a new instruction = one new line in
-- `instr-effect`. Adding a new state field = one new
-- `EffectPreservesXxx` defined per existing effect-class.
--
-- See plans/0.14-heap-only-allocation.md for the design rationale.
------------------------------------------------------------------------

data InstrEffect : Set where
  eff-reg-only       : InstrEffect  -- writes a register, nothing else.
                                    --   mov-*, lea-slot, load-tag-lit,
                                    --   load-const, load-code-addr,
                                    --   save-closure-reg.
  eff-stack-read     : InstrEffect  -- reads stack[slot] into a register;
                                    -- may halt on uninitialised slot.
                                    --   load-from-slot, restore-input,
                                    --   worklist-pop.
  eff-stack-write    : InstrEffect  -- writes a register into a stack slot.
                                    --   store-at-slot, worklist-push,
                                    --   worklist-init.
                                    --   instr-alloc-stack, -dealloc-stack,
                                    --   -reclaim-to.
  eff-heap-alloc     : InstrEffect  -- bumps next-heap-ref; writes a fresh
                                    -- heap pointer to Output.
                                    --   instr-alloc-heap.
  eff-heap-indirect  : InstrEffect  -- load/store via *Input1 (pointer can
                                    -- be stack or heap at runtime; the
                                    -- abstract semantics inspects it).
                                    --   load-indirect, load-indirect-suc,
                                    --   store-indirect, store-indirect-suc.
  eff-heap-checked   : InstrEffect  -- a store at an offset, checked against
                                    -- the allocator's block sizes (D385).
                                    --   store-at.
  eff-frame-op       : InstrEffect  -- push/pop frame.
                                    --   instr-push-frame, instr-pop-frame.
  eff-control        : InstrEffect  -- jump / sigop.
                                    --   instr-call-closure, instr-sigop.

-- Effect-class preservation predicates. Each axis is one row per effect.
-- Adding a new alloc kind (e.g. eff-reg-alloc) requires extending each
-- predicate with a single row; instruction-level classifications stay
-- untouched.

-- "Effects that do NOT bump next-heap-ref."
EffectPreservesNextHeapRef : InstrEffect → Set
EffectPreservesNextHeapRef eff-reg-only       = ⊤
EffectPreservesNextHeapRef eff-stack-read     = ⊤
EffectPreservesNextHeapRef eff-stack-write    = ⊤
EffectPreservesNextHeapRef eff-heap-alloc     = ⊥
  where open import Data.Empty using (⊥)
EffectPreservesNextHeapRef eff-heap-indirect  = ⊤   -- writes via pointer, doesn't bump counter
EffectPreservesNextHeapRef eff-heap-checked   = ⊤
EffectPreservesNextHeapRef eff-frame-op       = ⊤
EffectPreservesNextHeapRef eff-control        = ⊤   -- today's controls don't allocate;
                                                    -- revisit if a future SigOp bumps heap.

-- "Effects whose output state is determined by (s, current-frame alloc) alone."
-- Required by exec-abstract-same-frame and exec-abstract-state-frame-eq:
-- they conclude state equality given same current-frame, which fails if
-- the output state pulls next-heap-ref or next-slot into a register.
EffectStateOnlyDependsOnFrame : InstrEffect → Set
EffectStateOnlyDependsOnFrame eff-reg-only       = ⊤
EffectStateOnlyDependsOnFrame eff-stack-read     = ⊤
EffectStateOnlyDependsOnFrame eff-stack-write    = ⊤
                                                       -- but LocState (proj₁) does not.
EffectStateOnlyDependsOnFrame eff-heap-alloc     = ⊥   -- writes SV-Ptr (AtDynamic …)
                                                       -- with the new heap-ref to Output.
  where open import Data.Empty using (⊥)
EffectStateOnlyDependsOnFrame eff-heap-indirect  = ⊤
EffectStateOnlyDependsOnFrame eff-heap-checked   = ⊥   -- reads `block-size`
  where open import Data.Empty using (⊥)
EffectStateOnlyDependsOnFrame eff-frame-op       = ⊤
EffectStateOnlyDependsOnFrame eff-control        = ⊤

-- What memory location does this instruction read?
-- Returns nothing if instruction doesn't read memory.
-- Plan 0.13.2: registers hold StoredValue; load only succeeds when
-- the register holds a pointer.
-- OCP-0003: Worklist instructions

-- What memory location does this instruction write?
-- Returns nothing if instruction doesn't write memory.
-- Plan 0.13.2: store only succeeds when Input1 is a pointer.
-- OCP-0003: Worklist instructions

------------------------------------------------------------------------
-- Level 4: Instruction Primitives
--
-- Core lemmas:
--   (A) Determinism: same inputs → same outputs
--   (B) Frame/heap preservation: derived from write characterization
------------------------------------------------------------------------

-- Instruction primitives in parameterized module
module InstrPrimitives {FS : FrameSemantics} where
  open MemOps {FS}
  open AbstractExec {FS}
  open MemoryOps {FS}
  open ExecFinal {FS} using (in-block?)
  open AllocState using (block-size)
  open FrameSemantics FS using (_≺_)
  -- (A) DETERMINISM
  -- If two states agree on what an instruction reads (memory and registers),
  -- executing the instruction produces the same result.
  --
  -- Key insight: If all fields of LocState agree, the states are equal.
  -- Then exec-abstract produces equal results by congruence.

  -- Helper: If all fields agree, states are equal

  -- (D) FRAME PRESERVATION
  -- Instructions preserve current-frame (all instructions, no predicate needed!)

  exec-abstract-preserves-frame : ∀ (i : AbstractInstr) (s : LocState FS)
    (alloc : AllocState {FS}) →
    current-frame (proj₂ (exec-abstract i s alloc)) ≡ current-frame alloc
  exec-trace-preserves-frame : ∀ (tr : AbstractTrace) (s : LocState FS)
    (alloc : AllocState {FS}) →
    current-frame (proj₂ (exec-trace tr s alloc)) ≡ current-frame alloc
  exec-abstract-preserves-frame (instr-reg-op _) s alloc = refl
  exec-abstract-preserves-frame (instr-free-heap _) s alloc = refl
  exec-abstract-preserves-frame (instr-room _) s alloc = refl
  -- D634: the chain free marks blocks freed alone
  exec-abstract-preserves-frame (instr-free-chain _ cf cl) s alloc =
    cong current-frame (proj₂ (chain-alloc _ (suc (AllocState.next-heap-ref alloc)) (readReg (LocState.regs s) cf) (readReg (LocState.regs s) cl) s alloc))
  exec-abstract-preserves-frame (instr-ctrl _) s alloc = refl
  -- D528: a load or a store leaves the allocator as it is
  exec-abstract-preserves-frame (instr-load _ _) s alloc = refl
  exec-abstract-preserves-frame (instr-store _ _) s alloc = refl
  exec-abstract-preserves-frame instr-call-closure s alloc = refl
  -- OCP-0003: Worklist instructions
  exec-abstract-preserves-frame (instr-sigop _)       s alloc = refl
  exec-abstract-preserves-frame instr-save-closure-reg   s alloc = refl
  exec-abstract-preserves-frame (instr-alloc-heap ar _)     s alloc = refl
  exec-abstract-preserves-frame (instr-list k)              s alloc = Once.CCC.Machine.ListOpKeeps.list-keepsᵃ current-frame (λ _ _ _ → refl) k s alloc

  -- Plan 0.30: trace-level frame preservation (mutual with the per-instr
  -- and dispatch versions). Folds the per-instruction guarantee along the
  -- trace; the `halted` short-circuit returns `alloc` untouched.
  exec-trace-preserves-frame [] s alloc = refl
  exec-trace-preserves-frame (i ∷ is) s alloc with halted s
  ... | true  = refl
  ... | false =
    trans (exec-trace-preserves-frame is (proj₁ (exec-abstract i s alloc))
                                          (proj₂ (exec-abstract i s alloc)))
          (exec-abstract-preserves-frame i s alloc)

  -- Plan 0.30: dispatch-level frame preservation. tag 0 → f, tag≥1 → g
  -- (both via the trace lemma); malformed scrutinee halts with `alloc`.

  -- D358: …and the FRAME STACK. No structured instruction touches
  -- `saved-frames` (`instr-push-frame`/`instr-pop-frame` are the identity
  -- here; the flat machine owns the real frame moves). Unlike the current
  -- frame, the loop does not re-anchor it, so the loop clause needs the
  -- body's trace lemma — hence one mutual block over all four.
  exec-abstract-preserves-saved : ∀ (i : AbstractInstr) (s : LocState FS)
    (alloc : AllocState {FS}) →
    saved-frames (proj₂ (exec-abstract i s alloc)) ≡ saved-frames alloc
  exec-trace-preserves-saved : ∀ (tr : AbstractTrace) (s : LocState FS)
    (alloc : AllocState {FS}) →
    saved-frames (proj₂ (exec-trace tr s alloc)) ≡ saved-frames alloc

  exec-abstract-preserves-saved (instr-reg-op _) s alloc = refl
  exec-abstract-preserves-saved (instr-ctrl _) s alloc = refl
  -- D528: a load or a store leaves the allocator as it is
  exec-abstract-preserves-saved (instr-load _ _) s alloc = refl
  exec-abstract-preserves-saved (instr-store _ _) s alloc = refl
  exec-abstract-preserves-saved instr-call-closure s alloc = refl
  exec-abstract-preserves-saved (instr-sigop _)       s alloc = refl
  exec-abstract-preserves-saved instr-save-closure-reg   s alloc = refl
  exec-abstract-preserves-saved (instr-alloc-heap ar _)     s alloc = refl
  exec-abstract-preserves-saved (instr-free-heap _)      s alloc = refl
  exec-abstract-preserves-saved (instr-room _)           s alloc = refl
  exec-abstract-preserves-saved (instr-list k)           s alloc = Once.CCC.Machine.ListOpKeeps.list-keepsᵃ saved-frames (λ _ _ _ → refl) k s alloc
  exec-abstract-preserves-saved (instr-free-chain _ cf cl)   s alloc =
    cong saved-frames (proj₂ (chain-alloc _ (suc (AllocState.next-heap-ref alloc)) (readReg (LocState.regs s) cf) (readReg (LocState.regs s) cl) s alloc))

  exec-trace-preserves-saved [] s alloc = refl
  exec-trace-preserves-saved (i ∷ is) s alloc with halted s
  ... | true  = refl
  ... | false =
    trans (exec-trace-preserves-saved is (proj₁ (exec-abstract i s alloc))
                                          (proj₂ (exec-abstract i s alloc)))
          (exec-abstract-preserves-saved i s alloc)

  -- (F) FRAME EQUIVALENCE
  -- If two alloc states have the same current-frame, instruction produces same LocState
  -- Helper: just is injective
  private
    just-injective : ∀ {A : Set} {x y : A} → just x ≡ just y → x ≡ y
    just-injective refl = refl
