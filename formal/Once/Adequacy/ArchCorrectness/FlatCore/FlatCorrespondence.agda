-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.ArchCorrectness.FlatCore.FlatCorrespondence
--
-- THE VALUE-ENCODING CORRESPONDENCE, arch-generic (plan 0.65 G1c step 4).
--
-- `FlatCorr` relates a FLAT abstract state to a machine state: the five
-- registers by ROLE under `enc-sv`, the halt flag, the heap under the carried
-- address map, and every LIVE stack frame. Plus the 33 per-instruction
-- simulation lemmas, the four post-state records, and the window/return-address
-- machinery they run on.
--
-- WHAT THE ARCH SUPPLIES, and why it is only this. G1c steps 1–3 made this
-- module state-shape-agnostic in place: the registers became ROLES, and every
-- `sim-*` stopped BUILDING a post-state and started saying what must HOLD of
-- one. What was left mentioning the machine afterwards was a state TYPE and
-- three observations of it, so that is the whole interface:
--
--     State   rreg : State → Reg → Word    memory : State → Memory
--                                          xhalted : State → Bool
--
-- Flags never appear — not because they are abstracted, but because a
-- correspondence that does not construct states has nowhere to put them.
-- Neither does a pc: `FlatCorr` has no pc field, that discipline living one
-- layer up in the block-steps.
--
-- WORD AND MEMORY ARE NOT PARAMETERS — and the reason is weaker than it looks,
-- so it is stated honestly (2026-08-13). All three target MODELS define
-- `Word = ℕ`, a memory as `ℕ → Maybe ℕ`, and reading/writing as application
-- and update, so nothing here has to abstract over them.
--
-- That is a fact about the current models, NOT about the machines. A real
-- register is a fixed-width modular word: `add` wraps at 2^64 and `sub` of a
-- larger value gives the two's-complement result, whereas these models use
-- unbounded `_+_` and TRUNCATED `_∸_`, which clamps at zero. D054 already
-- decided that Once's own `Int` denotes a modular `Once.Word`, so the tree
-- carries both notions and they meet at `lit-word : Carrier → Word` a few
-- lines below. See the residual ledger's "THE UNBOUNDED-REGISTER MODEL" for
-- why this correspondence is nevertheless TRUE, and where the divergence
-- actually lands.
--
-- Only `writeReg` genuinely cannot cross — it is a record update on a
-- particular register file — which is why the four REALISERS stay in the arch
-- layer and are the only things there.
------------------------------------------------------------------------

open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics)
open FrameSemantics using (frame-word)
open import Once.Spec.Word using (Carrier)
open import Once.Type using (fits-int; fits-float)
open import Data.Nat using (ℕ; _*_; NonZero; _<_; suc; s≤s; z≤n)
open import Data.Bool using (Bool)
open import Data.Maybe.Base using (Maybe)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
open import Once.Adequacy.ArchCorrectness.FlatCore.RegRoles
  using (RegRoles; Role; role-sp; role-clos; role-heap; role-out; role-in1; role-gp; role-of; role-of-gp; sp≢role; clos≢role; role-hd; hd≢role)
open import Once.Spec.Float.Decimal using (Decimal)
open import Data.Integer.Base using (ℤ)

module Once.Adequacy.ArchCorrectness.FlatCore.FlatCorrespondence
  (FS : FrameSemantics)
  (slot-size : ℕ)
  -- A SLOT IS NOT ZERO BYTES WIDE. With a concrete `slot-size` Agda found this
  -- instance itself; as a parameter it has to be said, and it is load-bearing
  -- rather than pedantic: `slot-addr-inj` turns distinct slots into distinct
  -- addresses by cancelling `* slot-size`, and at 0 every slot would alias.
  ⦃ slot-size-nz : NonZero slot-size ⦄
  -- The frame semantics' slot size IS this target's (`refl` at instantiation).
  (word-eq : frame-word FS ≡ slot-size)
  -- the machine, as far as a correspondence can see it
  (Reg : Set)
  (roles : RegRoles Reg)
  (State : Set)
  (rreg : State → Reg → ℕ)
  (memory : State → (ℕ → Maybe ℕ))
  (xhalted : State → Bool)
  -- D472: where the allocator record is (ref 0, `rec-size` words) — the address
  -- a data symbol names in the model; the region begins past it
  (heap-base : ℕ)
  where

open RegRoles roles using (reg-of; sp-reg; clos-reg; heap-reg; out-reg; in1-reg; areg; Realised; hd-on; hd-word; hd-reg; clos-on)

-- Both of these are `n * slot-size` at every target — the emitted displacement
-- of a slot and the byte size of a reservation. Defining them from the
-- `slot-size` parameter is what removes the last import of an x86 module.
slots : ℕ → ℕ
slots n = n * slot-size

slot-to-disp : ℕ → ℕ
slot-to-disp n = n * slot-size

-- …and the positivity that goes with it, in the form the arithmetic wants.
-- `s≤s z≤n` sufficed while `slot-size` was the literal 8.
nz⇒pos : ∀ n → ⦃ NonZero n ⦄ → 0 < n
nz⇒pos (suc _) = s≤s z≤n

slot-size>0 : 0 < slot-size
slot-size>0 = nz⇒pos slot-size

open import Data.Nat using (zero; suc; _+_; _∸_; _*_; _≡ᵇ_; _≟_; _<_; _≤_; z≤n)
open import Once.Memory.Memory using (≡ᵇ-refl; ≢⇒≡ᵇfalse)
open import Data.Nat.Properties using (*-distribʳ-+; +-comm; +-assoc; +-cancelˡ-≡; +-cancelʳ-≡; *-cancelʳ-≡; m≤m+n; <-irrefl; ≤-<-trans; <-≤-trans; +-monoʳ-<; *-monoˡ-<; ≤-refl; ≤-trans; m<n⇒m<1+n; <⇒≢; m∸n+n≡m; ≤-reflexive; m<m+n; +-identityʳ; m∸n≤m; *-identityˡ; <⇒≤)
open import Data.Bool using (true; false; if_then_else_; _∧_; T)
open import Data.Nat.Base using (_<ᵇ_)
open import Data.Nat.Properties using (<ᵇ⇒<; ≡ᵇ⇒≡)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Nullary using (yes; no; Dec; ¬_)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (proj₁; proj₂; _,_; _×_; Σ)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Relation.Binary.PropositionalEquality.Core using (refl; sym; trans; cong; cong₂; subst; subst₂)

open import Once.Memory.HeapAddress
  using (HeapRef; sucHL; heap-loc; mkHeapRef; _≟HL_; HeapLocation; module HeapRef; module HeapLocation; offsetHL)
open HeapLocation using (heap-ref; heap-offset)
open HeapRef using (ref-id)

-- Plan 0.65 G1c step 4: ONE accessor per observable, so the correspondence
-- reads the machine through a surface a core can take as parameters. `memory`
-- and `xhalted` are already projections; this is the register one.

-- …and the three that need no parameter at all, because they are already
-- generic: on every target a word IS a ℕ, a memory IS a partial map from
-- addresses to words, and reading one IS applying it. Naming them here is what
-- lets the core stop mentioning `X` for memory entirely.
Word : Set
Word = ℕ

Memory : Set
Memory = ℕ → Maybe Word

readMem : Memory → ℕ → Maybe Word
readMem m a = m a

-- …and writing one, the same way: `X.writeMem`'s own definition, which names
-- no register file and no state. Making it local is what lets the store
-- helpers and `read-write-{hit,miss}` cross into the core; what genuinely
-- cannot cross is `writeReg`, a record update on THIS arch's register file.
writeMem : Memory → ℕ → Word → Memory
writeMem m addr val = λ a → if a ≡ᵇ addr then just val else m a
open import Once.CCC.Machine.SMCore
open import Once.CCC.Label using (LabelId)
open AllocState using (current-frame; frame-slots; saved-frames; next-heap-ref; block-size)
open LocState using (regs; halted; heapMem; stackMem; rdead)
open import Once.CCC.Machine.Locations using (AtDynamic; AtStack; Slot)
open MemOps {FS} using (writeLoc; writeLocToHeap; writeLocToStack; writeHeapMem; writeHeapMem-aux; forgetHeapMem; forgetHeapMem-aux
                       ; readLoc; writeLoc-read-same-stack; writeLoc-preserves-other)
open ExecFinal {FS} using (rec-gate; rec-at; exec-load-via-resolved; exec-load-with-value; rec-load-value; rec-forget
                          ; exec-store-via-resolved; exec-load-at-resolved; exec-store-at-resolved; exec-store-in-block; in-block?; exec-addr-at-resolved; exec-addr-in-block; frame-gate; heap-gate; live-size)
open import Once.CCC.Machine.Flat
open FlatMachine {FS}
open FlatState using (floc; fclosure; falloc; fpc; fret)
open FrameSemantics FS using (shift-frame)

open import Once.CCC.Machine.FlatStoreWF FS using (sv-below; svm-below)
open import Once.CCC.Machine.FlatPtrBounds FS using (PtrBoundsWF; ptr-bounds-cell)
open import Once.CCC.Machine.DropScratch using (After; after-alloc; after-valid)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open AbstractExec {FS} using (exec-abstract; lit-value; exec-load-from-slot-with-value; exec-restore-input-with-value; load-ok?; store-ok?; store-place; reg-in; reg-rd; src-rd-to; place-rd; st-rd)
open FrameSemantics FS using (Frame; frame-base; slot-addr; slot-addr-linear; shift-base)

------------------------------------------------------------------------
-- THE CARRIED HEAP INJECTION (`HeapView`).
--
-- The heap address map is NOT a global function fixed once and for all: the
-- address a fresh block gets is decided by the CONCRETE allocator at run time
-- (the `%r15` bump), and the abstract state — a block-ID counter — does not
-- record block SIZES, so no state-indexed pure function `HeapLocation → ℕ`
-- can predict the next block's address. (A global law
-- `addr(block (suc st)) ≡ addr(block st) + 8·n` is outright INCONSISTENT: `n`
-- varies per allocation site while the left-hand side does not depend on it.)
--
-- So, CompCert-style, the injection is CARRIED BY THE CORRESPONDENCE and
-- EXTENDED at each allocation: `haddr`/`HDom` is the map built so far,
-- `hfront` the concrete frontier (`%r15`). Non-allocating steps thread the
-- same view; `instr-alloc-heap` extends it (fresh block ↦ the old frontier).
-- The three laws are exactly what the extension must re-establish and what
-- the load/store steps consume.
------------------------------------------------------------------------
-- plan 0.111 S4 (D769): a whole number of words (an external callee keeps the
-- program's memory word by word, `Spec.ABI.Call.Frame`)
Slotted : ℕ → Set
Slotted a = Σ ℕ (λ k → a ≡ k * slot-size)

slotted-+ : ∀ {a} n → Slotted a → Slotted (a + n * slot-size)
slotted-+ n (k , refl) = k + n , sym (*-distribʳ-+ slot-size k n)

record HeapView : Set₁ where
  constructor mkHV
  field
    -- The address map. Total (an unconstrained value off-domain is harmless —
    -- only `HDom` cells carry correspondence), CONTIGUOUS within a block.
    haddr     : HeapLocation → ℕ
    -- The cells this view maps: the in-bounds slots of the blocks allocated so far.
    HDom      : HeapLocation → Set
    -- The allocation frontier: the address the NEXT block will start at (= %r15).
    hfront    : ℕ
    -- D096: WHERE THE CODE IS. A `SV-Code ℓ` encodes to the label's INDEX in
    -- the compiled program — a real address in this index-addressed machine —
    -- not to `idx ℓ`, which is the label's IDENTITY and no position at all.
    -- The view carries it because the encoding must be a function of the map
    -- alone (see `enc-sv-at`); `CompiledCorr.code-eq` is what ties it to the
    -- program the concrete `lea` resolves against.
    caddr     : LabelId → ℕ
    haddr-suc : ∀ (hl : HeapLocation) → haddr (sucHL hl) ≡ haddr hl + slot-size
    -- Injective ON THE DOMAIN — the allocator's `blocks-disjoint`, no more.
    haddr-inj : ∀ {a b : HeapLocation} → HDom a → HDom b → haddr a ≡ haddr b → a ≡ b
    -- Everything allocated lies BELOW the frontier: what makes the next
    -- allocation's cells fresh (and keeps the extension injective).
    dom-below : ∀ {hl : HeapLocation} → HDom hl → haddr hl < hfront
    -- THE STACK HIGH-WATER MARK (plan 0.54 rung D step 3): the LOWEST address
    -- `%rsp` has ever held. So the view is not only the heap injection any more —
    -- it is the whole MEMORY layout: `[hfront, lo)` is the region NO ONE has ever
    -- touched (`FlatCorr.untouched`), which is what makes an allocation's cells
    -- genuinely unwritten on the concrete side.
    --
    -- Why a high-water mark and not simply `%rsp`: DEAD MEMORY KEEPS ITS
    -- CONTENTS. A deep call that returns leaves written cells below the current
    -- `%rsp`, so "everything below `%rsp` is unmapped" is false, and the heap
    -- bumping into that region would break `heap-eq` at the fresh cells. `lo`
    -- only ever DECREASES (it is lowered by the two %rsp-lowering instructions,
    -- `descend-view`), so `untouched` only ever weakens — no write can invalidate
    -- it, which is exactly why it is an invariant and not an assumption.
    lo       : ℕ
    -- The heap has never reached the virgin region either: `hfront ≤ lo`, the
    -- layout separation, now stated INSIDE the view (with `FlatCorr.lo-le`,
    -- `lo ≤ %rsp`, it gives the old `sep` — see the derived `sep` below).
    front-lo : hfront ≤ lo
    -- D367: NO MAPPED ADDRESS IS 0, because the heap starts one word up (the
    -- targets' `heap-base`) and only grows. A heap pointer is a WORD, and the
    -- tag branch reads a cell that holds either a tag or a pointer: the
    -- pointer must not read as the tag 0 (`tag-branch-step`'s pointer route).
    front-pos : 0 < hfront
    dom-pos   : ∀ {hl : HeapLocation} → HDom hl → 0 < haddr hl
    -- D472: THE ALLOCATOR RECORD, `rec-size` words (ref 0) below the region:
    -- every word the abstract code uses mapped (D488: all but word 0, the arch's
    -- stack limit), and the record at its symbol, so a record access (one at
    -- `heap-base + 8k`) is the cell's
    rec-dom   : ∀ k → RecW k → HDom (heap-loc (mkHeapRef 0) k)
    rec-addr  : haddr (heap-loc (mkHeapRef 0) 1) ≡ heap-base + slot-size
    -- D488: THE STACK LIMIT, record word 0 (at `heap-base`) — cells below it,
    -- the stack above. The start sets it (`hstarted`); before, nothing reads it.
    -- Every mapped address is above it, and so is the frontier: a store to a
    -- cell or a slot keeps the word (`FlatCorr.lim-eq`).
    hlim       : ℕ
    hstarted   : Bool
    dom-above  : ∀ {hl : HeapLocation} → HDom hl → heap-base < haddr hl
    base-front : heap-base < hfront
    -- (D488 (a3): that the frontier stays below the limit once started is NOT the view's either, D833 option a: a
    -- push function's bump is checked against the stack pointer, so in its region the frontier may pass the limit;
    -- `Budget` says where it is below (`front-lim′`), and a push region where (`PushRegion.pb-lim`). Nor is the
    -- stack above it the view's: plan 0.159's push region runs below it, reading no limit, D836.)
    -- plan 0.111 S4 (D769): the cells and the frontier are at whole words
    front-slotted : Slotted hfront
    dom-slotted   : ∀ {hl : HeapLocation} → HDom hl → Slotted (haddr hl)
open HeapView

-- (the other tree walks W2) A WORD'S ROOM: the frontier below a stack pointer at a whole word is a word below it (both
-- at whole words: `front-slotted`, the frames' `FrameBounds.run-frames`) — what a checked push's `frontier < sp` gives
room-word : ∀ (hv : HeapView) {sp : ℕ} → hfront hv < sp → Slotted sp → hfront hv + slot-size ≤ sp
room-word hv {sp} lt (m , refl) = go (front-slotted hv) lt
  where
    go : Slotted (hfront hv) → hfront hv < m * slot-size → hfront hv + slot-size ≤ m * slot-size
    go (k , e) l =
      subst (λ h → h + slot-size ≤ m * slot-size) (sym e)
        (subst (_≤ m * slot-size) (+-comm slot-size (k * slot-size))
           (Data.Nat.Properties.*-monoˡ-≤ slot-size (Data.Nat.Properties.*-cancelʳ-< slot-size k m
              (subst (_< m * slot-size) e l))))

-- D488 (a3): A NEW FLOOR for the stack mark (a descent): the frontier is at or below it
record Floor (hv : HeapView) (lo' : ℕ) : Set where
  constructor mkFloor
  field
    fl-front : hfront hv ≤ lo'
open Floor

-- D488 (a3): A FRESH BLOCK'S ROOM: its `n` words stay below the new floor and,
-- once started, below the limit
record Fresh (hv : HeapView) (n : ℕ) (lo' : ℕ) : Set where
  constructor mkFresh
  field
    fr-room : hfront hv + n * slot-size ≤ lo'
open Fresh

------------------------------------------------------------------------
-- Value encoding: typed StoredValue → untyped x86 Word.
--   SV-Tag n        → n              (sum/loop-flag/depth tags)
--   SV-Ptr (heap hl)→ haddr hv hl    (heap pointers — the cata's cursors)
-- The non-cata shapes (stack pointers, primitive literals, code addrs)
-- get placeholder encodings for now — they don't occur in cata traces;
-- a faithful primitive-literal encoding is future work (Phase D'').
------------------------------------------------------------------------
-- ⟦ Int ⟧ = Carrier = ℕ = Word; the explicit Carrier→Word target forces the
-- parameterised-module projection `⟦ Int ⟧` to reduce (it stays stuck when the
-- return type is bare `ℕ`). This is the `mov rax, imm v` immediate value.
lit-word : Carrier → Word
lit-word x = x

-- THE ENCODING IS A FUNCTION OF THE ADDRESS MAP ALONE, and it says so: the
-- matching definition takes an `AddrMap`, and the view-level name is a one-clause
-- projection wrapper. That is not cosmetic — it is what keeps the correspondence
-- STABLE under view fields the encoding does not read.
--
-- Why it matters: `enc-sv hv v` on a VARIABLE `v` is stuck, and Agda compares
-- stuck applications ARGUMENT-WISE. With the view passed whole, adding any field
-- (the step-3 high-water mark `lo`, or tomorrow's stack-memory keys) made
-- `enc-sv hv' v` and `enc-sv hv v` non-convertible even when `haddr hv' ≡ haddr hv`
-- BY DEFINITION, and every affected field of every affected `sim-*` needed a
-- transport lemma. Through the wrapper both sides unfold to
-- `enc-sv-at (amap hv) v` — the same term — so a view change the map survives is
-- INVISIBLE, with no lemma and no per-field boilerplate.
-- D096: TWO maps, not one. A heap cell's address and a CODE address are both
-- what a `StoredValue` can round to, and a code address is the label's INDEX
-- in the compiled program — which the old `enc-sv-at am (SV-Code n) = idx n`
-- could not express, because `idx` is the label's IDENTITY (D089) and this
-- record had nowhere to put a resolution. That was the defect the closure call
-- ran into; see D096.
--
-- A record rather than an extra parameter everywhere: every signature that
-- takes an `AddrMap` (`Window`, `StackWindows`, `RetAddrs`, every `sim-*`)
-- keeps taking exactly one, so only the APPLICATIONS moved.
record AddrMap : Set where
  constructor mkAddrMap
  field
    hmap : HeapLocation → ℕ
    cmap : LabelId → ℕ
open AddrMap

enc-sv-at : AddrMap → StoredValue FS → Word
enc-sv-at am (SV-Tag n)                = n
enc-sv-at am (SV-Ptr (AtDynamic hl))   = hmap am hl
-- Plan 0.61: a stack pointer is the SLOT'S ADDRESS. This is only meaningful
-- because frames now move with %rsp (`Machine.Flat`) — with the old model the
-- callee's slot k and its caller's slot k were the same abstract cell, so no
-- address could be assigned and this was a (false) `0`.
enc-sv-at am (SV-Ptr (AtStack f k))    = slot-addr f k
-- A register-fittable literal encodes to ITS OWN VALUE, at both numeric types.
-- That is exactly the immediate the emitter loads, so load-const's out-eq is
-- `refl` and literal values flow through FlatCorr instead of collapsing to 0.
--
-- D113 is what made the float case identical to the int one. A `StoredValue`
-- now holds the target's REPRESENTATION at both types — the machine encodes at
-- `instr-load-const`, the one instruction that materialises a literal — so
-- there is nothing left for `enc-sv` to convert. The per-arch `fenc : Decimal →
-- ℕ` parameter this module used to take is gone with it: `FS` already carries
-- the target's format, so a second channel for the same fact was redundant.
-- ENUMERATED (no catch-all): a `SV-Lit _ _` catch-all does not survive the
-- case-tree translation, so `enc-sv-at am (SV-Lit fits-float v)` would not reduce
-- and the extension-stability lemma below could not be stated by `refl`.
enc-sv-at am (SV-Lit fits-int v)       = lit-word v
enc-sv-at am (SV-Lit fits-float v)     = lit-word v
-- Plan 0.63 (D089): `SV-Code` now carries the label's IDENTITY, so its
-- encoding is `idx` — numerically exactly what this yielded before, when the
-- payload was the bare counter. The same FICTION `effectiveAddr (rip+label _)`
-- records (a label number is not an instruction index): D081's open question,
-- owned by `events-running-call`. D089 neither fixes nor worsens it.
enc-sv-at am (SV-Code n)               = cmap am n

enc-maybe-at : AddrMap → Maybe (StoredValue FS) → Maybe Word
enc-maybe-at am (just v) = just (enc-sv-at am v)
enc-maybe-at am nothing  = nothing

-- The view-level names every proof uses: one clause each, so they UNFOLD during
-- conversion checking and the comparison lands on the address map.
-- the view's two maps, bundled — this is what every `*-at` takes
amap : HeapView → AddrMap
amap hv = mkAddrMap (haddr hv) (caddr hv)

enc-sv : HeapView → StoredValue FS → Word
enc-sv hv = enc-sv-at (amap hv)

enc-maybe : HeapView → Maybe (StoredValue FS) → Maybe Word
enc-maybe hv = enc-maybe-at (amap hv)

------------------------------------------------------------------------
-- THE LIVE FRAMES (Plan 0.63, D085).
--
-- `stack-eq` used to describe ONE frame, addressed off `%rsp`. That is
-- exactly enough for straight-line code and NOT enough for a return: the
-- epilogue restores the CALLER's frame, so the post-state has to say
-- something about a window the pre-state never mentioned — which is why
-- `sim-dealloc-stack` had to TAKE the caller's window as a premise
-- (`caller-window`, named after D084 removed the vacuity that hid it).
--
-- So the correspondence is scoped over every LIVE frame: the current one
-- (with its reservation) followed by the saved callers, each addressed by
-- ITS OWN base rather than by `%rsp`. Addressing by `frame-base` is what
-- makes a non-current frame expressible at all — `%rsp` names only one.
frames-of : AllocState {FS} → List (Frame × ℕ)
frames-of alloc = (current-frame alloc , frame-slots alloc) ∷ saved-frames alloc

-- ONE frame's window: its `b` reserved slots correspond cell by cell.
-- The abstract stack enters as `StackMem FS` — the FUNCTION, not the whole
-- `LocState` — for the reason `enc-sv` takes an `AddrMap` (see above): a record
-- update elsewhere in the state would otherwise leave the two sides
-- non-convertible at every stuck occurrence.
-- ONE DIRECTION ONLY (Plan 0.54 rung D): the concrete cell matches wherever the
-- ABSTRACT cell is WRITTEN. Nothing is claimed about a slot the abstract side
-- has not written.
--
-- WHY THE OTHER DIRECTION HAD TO GO. The equation `readMem … ≡ enc-maybe-at am
-- (stk f k)` also constrained the EMPTY case: `enc-maybe-at am nothing ≡
-- nothing`, so it demanded the concrete cell be UNMAPPED wherever the abstract
-- one was unwritten. That is FALSE the moment a closure is applied twice at one
-- depth: the second entry re-enters a frame at or ABOVE the stack high-water
-- mark (`lo` only ever descends), where the concrete cells still hold the
-- PREVIOUS incarnation's data while the abstract frame is fresh. The old
-- `Window` was therefore unprovable at frame entry, which is what blocked
-- `block-step-c-thunk` — and no amount of freshness side-conditions could fix
-- it, because the concrete cells genuinely are dirty.
--
-- With the claim restricted to written cells, frame entry is VACUOUS (a fresh
-- frame has written nothing), so `sim-grow-frame` needs no `fresh-abs`,
-- `fresh-x86` or `fits` at all, and every other producer gets easier.
Window : AddrMap → Memory → StackMem FS → Frame → ℕ → Set
Window am mem stk f b = ∀ (k : Slot) → k < b → ∀ (v : StoredValue FS) → stk f k ≡ just v →
  readMem mem (frame-base f + slot-to-disp k) ≡ just (enc-sv-at am v)

-- …and the whole live stack, THREADING A FLOOR: each frame's base is at or
-- above the floor, and the next (older) frame's floor is this frame's window
-- END. That thread is the frame SEPARATION the multi-frame statement needs and
-- the reason this is a recursive definition rather than an `All`: with only a
-- per-frame predicate, a write inside the callee's window could silently be a
-- write inside the caller's, and every stack store would be unprovable.
--
-- The initial floor is the view's high-water mark `lo`, so EVERY live stack
-- cell is above `lo` — hence above the heap (`front-lo` then `dom-below`).
-- That is the old one-frame `sep` argument, now covering every frame, and it
-- is what lets the heap stores keep their disjointness obligation as a
-- THEOREM instead of a premise.
--
-- `frames-of` is always a cons, so the head always reduces and the trivial
-- `stack-eq = stack-eq corr` copies stay trivial.
StackWindows : AddrMap → Memory → StackMem FS → ℕ → List (Frame × ℕ) → Set
StackWindows am mem stk fl []             = ⊤
StackWindows am mem stk fl ((f , b) ∷ fr) =
  (fl ≤ frame-base f) × Window am mem stk f b
    × StackWindows am mem stk (frame-base f + slots b) fr

------------------------------------------------------------------------
-- THE PENDING RETURN ADDRESSES (D093).
--
-- One cell per pending return, and it is NOT in any window: it is the slot the
-- CALL consumed, which sits exactly at the callee frame's window END — between
-- the callee's last slot and the caller's base (D086: the call owns the
-- return-address slot, the body's marker only deepens the frame below it).
-- That gap is the slack `StackWindows`' floor leaves, and this is what finally
-- says what lives in it.
--
-- Paired with `frames-of` — the CURRENT frame first — because the pending
-- return at the head of `fret` is the one the CURRENT frame owes, and its cell
-- is the current frame's own window end. That is also what makes a RETURN
-- carry: after `leave-frame` the new head is the old second, whose cell the
-- tail already describes, and `add rsp,8b ; ret` writes no memory at all.
--
-- `xoff` is the pc translation (`blk-off prog` at the use site) rather than the
-- program itself, so this stays a statement about the machine, not the emitter.
-- The length rows: `fret` longer than the live frames is impossible
-- (`ConcFlatSim.RetMatch` pairs them), so that row is `⊥`; the outermost frame
-- owes nothing, which is the `⊤` row.
------------------------------------------------------------------------
-- …and WHERE THE NEXT FRAME STARTS. The cell is not merely somewhere in the
-- gap: it IS the gap. A call shifts by exactly one slot and stores the return
-- address in it, so the caller's base is one slot above the callee's window
-- END — an EQUALITY, where `StackWindows` threads only `≤`. The return needs
-- exactly this (`%rsp` after `add rsp,8b ; ret` must land on the caller's
-- base), and it belongs here because it is a fact about the same slot.
GapNext : ℕ → List (Frame × ℕ) → Set
GapNext e []              = ⊤
GapNext e ((f' , b') ∷ _) = e + slot-size ≡ frame-base f'

-- THE HEAD ROW IS PER-ARCH (plan 0.65 G2, 2026-08-16). Between a call and the
-- callee's body marker the head pending return has not been SPILLED yet, and
-- where it lives until then is an ABI fact: in memory on x86-64 (`call` pushed
-- it), in the link register on RISC-V (`jalr` wrote `ra` and touched nothing
-- else). `FlatState.flink` marks that one-instruction window — `just r` means
-- "unspilled" — and `LK` is what the arch claims in it.
--
--   x86-64   λ a v → readMem (memory s) a ≡ just v   -- ≡ the `nothing` row
--   riscv64  λ a v → rreg s ra ≡ v                   -- the address is ignored
--
-- The recursion passes `nothing`: only the HEAD can be unspilled, because the
-- call jumps straight to a body marker and that marker spills. Converting the
-- `just` row into the `nothing` row IS each arch's spill obligation, which is
-- why this parameter and not a 35-times-owed `CompiledCorr` field (the dead
-- route, kept in the plan file).
-- (plan 0.159 arm 2, D833) THE MARKS. A frame entered by a call holds its return address at its window end; one
-- entered by a PUSH (`Flat.enter-frame`, mark `false`) holds none, and its row consumes no return: it says nothing but
-- that the frames under it are as before. `ms` holds each frame's mark from the top (`AllocState.marks` against
-- `frames-of`: the current frame's is the first); the bottom frame has none, read as a call's. Only a call's frame
-- sits in the call window, so a pushed row under a link claim is impossible (⊥).
mhd : List Bool → Bool
mhd []      = true
mhd (m ∷ _) = m

-- the marks below the head: the machine's own `under`, so a left frame's marks are `mtl`'s
mtl : List Bool → List Bool
mtl = under

RetAddrs : (ℕ → ℕ) → Memory → (ℕ → ℕ → Set) → Maybe ℕ
         → List (Frame × ℕ) → List Bool → List ℕ → Set
RowAt : Bool → (ℕ → ℕ) → Memory → (ℕ → ℕ → Set) → Maybe ℕ
      → Frame → ℕ → List (Frame × ℕ) → List Bool → ℕ → List ℕ → Set
RetAddrs xoff mem LK lk fr             ms []       = ⊤
RetAddrs xoff mem LK lk []             ms (r ∷ rs) = ⊥
RetAddrs xoff mem LK lk ((f , b) ∷ fr) ms (r ∷ rs) = RowAt (mhd ms) xoff mem LK lk f b fr (mtl ms) r rs
RowAt false xoff mem LK (just _) f b fr ms r rs = ⊥
RowAt false xoff mem LK nothing  f b fr ms r rs = RetAddrs xoff mem LK nothing fr ms (r ∷ rs)
RowAt true  xoff mem LK (just _) f b fr ms r rs =
  LK (frame-base f + slots b) (xoff r)
  × GapNext (frame-base f + slots b) fr
  × RetAddrs xoff mem LK nothing fr ms rs
RowAt true  xoff mem LK nothing  f b fr ms r rs =
  (readMem mem (frame-base f + slots b) ≡ just (xoff r))
  × GapNext (frame-base f + slots b) fr
  × RetAddrs xoff mem LK nothing fr ms rs

-- THE SPILL, AND ITS INVERSE (plan 0.65 G2, 2026-08-16). Converting the head
-- row is the whole content of the call window, and it is exactly two lemmas:
--
--   ret-unlink  `just` → `nothing`: what the BODY MARKER does. The arch owes
--               "wherever my link claim says the return address is, the stack
--               cell now holds it" — the identity on x86-64 (`call` pushed it),
--               the `sd ra` on riscv64.
--   ret-relink  `nothing` → `just`: what the CALL does. The arch owes the
--               converse at the cell it just wrote (the frame a call's: `mhd ms ≡ true`).
--
-- Only the head row moves; everything below is already `nothing`.
-- STATED AT THE HEAD CELL, not `∀ a`. A claim may IGNORE its address argument
-- (riscv64's reads `ra` and looks at nothing else), and then the `∀ a` form is
-- simply false — it would say the link register's value sits at EVERY address.
-- The head is the only place either lemma applies, so the head is where the
-- premise belongs.
-- a frame left by a return was a call's
call-mhd : ∀ (ms : List Bool) → by-call ms ≡ true → mhd ms ≡ true
call-mhd []      ()
call-mhd (m ∷ _) e = e

private
  unlink-row : ∀ c (xoff : ℕ → ℕ) (mem : Memory) (LK : ℕ → ℕ → Set) (lk : Maybe ℕ) (f : Frame) (b : ℕ)
                 (fr : List (Frame × ℕ)) (ms : List Bool) (r : ℕ) (rs : List ℕ)
             → (∀ (v : ℕ) → LK (frame-base f + slots b) v → readMem mem (frame-base f + slots b) ≡ just v)
             → RowAt c xoff mem LK lk f b fr ms r rs → RowAt c xoff mem LK nothing f b fr ms r rs
  unlink-row false xoff mem LK (just _) f b fr ms r rs sp ()
  unlink-row false xoff mem LK nothing  f b fr ms r rs sp p = p
  unlink-row true  xoff mem LK (just _) f b fr ms r rs sp (h , g , t) = sp (xoff r) h , g , t
  unlink-row true  xoff mem LK nothing  f b fr ms r rs sp p = p

  relink-row : ∀ c → c ≡ true → ∀ (xoff : ℕ → ℕ) (mem : Memory) (LK : ℕ → ℕ → Set) (lk : Maybe ℕ) (f : Frame) (b : ℕ)
                 (fr : List (Frame × ℕ)) (ms : List Bool) (r : ℕ) (rs : List ℕ)
             → (∀ (v : ℕ) → readMem mem (frame-base f + slots b) ≡ just v → LK (frame-base f + slots b) v)
             → RowAt c xoff mem LK nothing f b fr ms r rs → RowAt c xoff mem LK lk f b fr ms r rs
  relink-row true e xoff mem LK (just _) f b fr ms r rs sp (h , g , t) = sp (xoff r) h , g , t
  relink-row true e xoff mem LK nothing  f b fr ms r rs sp p = p

ret-unlink : ∀ (xoff : ℕ → ℕ) (mem : Memory) (LK : ℕ → ℕ → Set) (lk : Maybe ℕ)
               (f : Frame) (b : ℕ) (fr : List (Frame × ℕ)) (ms : List Bool) (rs : List ℕ)
           → (∀ (v : ℕ) → LK (frame-base f + slots b) v
                        → readMem mem (frame-base f + slots b) ≡ just v)
           → RetAddrs xoff mem LK lk ((f , b) ∷ fr) ms rs
           → RetAddrs xoff mem LK nothing ((f , b) ∷ fr) ms rs
ret-unlink xoff mem LK lk f b fr ms []       sp r = tt
ret-unlink xoff mem LK lk f b fr ms (r ∷ rs) sp p = unlink-row (mhd ms) xoff mem LK lk f b fr (mtl ms) r rs sp p

ret-relink : ∀ (xoff : ℕ → ℕ) (mem : Memory) (LK : ℕ → ℕ → Set) (lk : Maybe ℕ)
               (f : Frame) (b : ℕ) (fr : List (Frame × ℕ)) (ms : List Bool) (rs : List ℕ)
           → mhd ms ≡ true
           → (∀ (v : ℕ) → readMem mem (frame-base f + slots b) ≡ just v
                        → LK (frame-base f + slots b) v)
           → RetAddrs xoff mem LK nothing ((f , b) ∷ fr) ms rs
           → RetAddrs xoff mem LK lk ((f , b) ∷ fr) ms rs
ret-relink xoff mem LK lk f b fr ms []       e sp r = tt
ret-relink xoff mem LK lk f b fr ms (r ∷ rs) e sp p = relink-row (mhd ms) e xoff mem LK lk f b fr (mtl ms) r rs sp p

-- …and RE-STATING THE HEAD ROW AT A NEW CLAIM, which is what an arch whose
-- claim reads a REGISTER owes at every step that writes one. x86-64 never calls
-- it (its claim is about memory, and a register write leaves memory alone);
-- riscv64 calls it wherever `ra` is provably untouched.
ret-relk : ∀ (xoff : ℕ → ℕ) (mem : Memory) (LK LK' : ℕ → ℕ → Set) (lk : Maybe ℕ)
             (fr : List (Frame × ℕ)) (ms : List Bool) (rs : List ℕ)
         → (∀ (a v : ℕ) → LK a v → LK' a v)
         → RetAddrs xoff mem LK lk fr ms rs
         → RetAddrs xoff mem LK' lk fr ms rs
relk-row : ∀ c (xoff : ℕ → ℕ) (mem : Memory) (LK LK' : ℕ → ℕ → Set) (lk : Maybe ℕ) (f : Frame) (b : ℕ)
             (fr : List (Frame × ℕ)) (ms : List Bool) (r : ℕ) (rs : List ℕ)
         → (∀ (a v : ℕ) → LK a v → LK' a v)
         → RowAt c xoff mem LK lk f b fr ms r rs → RowAt c xoff mem LK' lk f b fr ms r rs
ret-relk xoff mem LK LK' lk fr             ms []       tr r = tt
ret-relk xoff mem LK LK' lk []             ms (r ∷ rs) tr ()
ret-relk xoff mem LK LK' lk ((f , b) ∷ fr) ms (r ∷ rs) tr p = relk-row (mhd ms) xoff mem LK LK' lk f b fr (mtl ms) r rs tr p
relk-row false xoff mem LK LK' (just _) f b fr ms r rs tr ()
relk-row false xoff mem LK LK' nothing  f b fr ms r rs tr p = ret-relk xoff mem LK LK' nothing fr ms (r ∷ rs) tr p
relk-row true  xoff mem LK LK' (just _) f b fr ms r rs tr (h , g , t) =
  tr (frame-base f + slots b) (xoff r) h , g , ret-relk xoff mem LK LK' nothing fr ms rs tr t
relk-row true  xoff mem LK LK' nothing  f b fr ms r rs tr (h , g , t) =
  h , g , ret-relk xoff mem LK LK' nothing fr ms rs tr t

-- RE-ANCHORING THE HEAD (D093). The pending return at the head of `fret` is
-- addressed by the CURRENT frame's window END, and a body entry MOVES that
-- frame — down by its reservation, while setting the reservation to it. The
-- end therefore lands on the same cell (that is D086's whole point: the call's
-- slot sits just above the body's frame), and this is the transport that says
-- so. Everything below the head is untouched.
private
  head-row : ∀ c (xoff : ℕ → ℕ) (mem : Memory) (LK : ℕ → ℕ → Set) (lk : Maybe ℕ) (f f' : Frame) (b b' : ℕ)
               (fr : List (Frame × ℕ)) (ms : List Bool) (r : ℕ) (rs : List ℕ)
           → frame-base f' + slots b' ≡ frame-base f + slots b
           → RowAt c xoff mem LK lk f b fr ms r rs → RowAt c xoff mem LK lk f' b' fr ms r rs
  head-row false xoff mem LK (just _) f f' b b' fr ms r rs eq ()
  head-row false xoff mem LK nothing  f f' b b' fr ms r rs eq p = p
  head-row true  xoff mem LK (just _) f f' b b' fr ms r rs eq (h , g , t) =
    subst (λ a → LK a (xoff r)) (sym eq) h , subst (λ e → GapNext e fr) (sym eq) g , t
  head-row true  xoff mem LK nothing  f f' b b' fr ms r rs eq (h , g , t) =
    subst (λ a → readMem mem a ≡ just (xoff r)) (sym eq) h , subst (λ e → GapNext e fr) (sym eq) g , t

ret-head : ∀ (xoff : ℕ → ℕ) (mem : Memory) (LK : ℕ → ℕ → Set) (lk : Maybe ℕ)
             (f f' : Frame) (b b' : ℕ)
             (fr : List (Frame × ℕ)) (ms : List Bool) (rs : List ℕ)
         → frame-base f' + slots b' ≡ frame-base f + slots b
         → RetAddrs xoff mem LK lk ((f , b) ∷ fr) ms rs
         → RetAddrs xoff mem LK lk ((f' , b') ∷ fr) ms rs
ret-head xoff mem LK lk f f' b b' fr ms []       eq r = tt
ret-head xoff mem LK lk f f' b b' fr ms (r ∷ rs) eq p = head-row (mhd ms) xoff mem LK lk f f' b b' fr (mtl ms) r rs eq p

------------------------------------------------------------------------
-- The correspondence: a FlatState and an x86 State agree on the four
-- abstract registers (under enc-sv), the pc, the zero-flag, the halt
-- flag, the heap memory (under enc-hl + enc-sv), and the LIVE STACK
-- (every frame, base-relative, under enc-sv).
--
-- `stack-eq`: see `StackWindows` above. The current frame's window is its
-- HEAD, recovered in the old `%rsp`-addressed form through `sp-eq` by the
-- derived `stack-eq-cur` — which is what every straight-line consumer
-- (load/store-at-slot, restore-input, worklist-*) actually uses.
------------------------------------------------------------------------
-- plan 0.159 R4 (D530): a register the machine can read and the arch holds —
-- a fixed one the machine wrote (D769: since plan 0.111 S3a an external call
-- leaves `Input1`, and `Output` after a wordless answer, unwritten), and a
-- `Gp i` the arch realises and the machine wrote
ValidReg : Registers FS → AbstractReg → Set
ValidReg rg Input1 = reg-ok rg Input1 ≡ true
ValidReg rg Output = reg-ok rg Output ≡ true
ValidReg rg (Gp i) = Realised (role-gp i) × (reg-ok rg (Gp i) ≡ true)

-- plan 0.159 R4 (D530): THE TARGET HAS THE FLAT MACHINE'S REGISTERS — every
-- register the flat machine's check admits (`reg-in`, below `fs-gp`) is one
-- the arch realises. Proved per arch from `fs-gp FS ≡ gp-k` (its `gp-eq`).
RegsReal : Set
RegsReal = ∀ x → reg-in x ≡ true → Realised (role-of x)

private
  ∧-l : ∀ a b → (a ∧ b) ≡ true → a ≡ true
  ∧-l true  b e = refl
  ∧-l false b ()

  ∧-r : ∀ a b → (a ∧ b) ≡ true → b ≡ true
  ∧-r true  b e = e
  ∧-r false b ()

-- a register a passed check reads is valid
reg-rd-valid : RegsReal → ∀ (loc : LocState FS) x → reg-rd loc x ≡ true → ValidReg (regs loc) x
reg-rd-valid rr loc Input1 e = e
reg-rd-valid rr loc Output e = e
reg-rd-valid rr loc (Gp i) e =
  rr (Gp i) (∧-l (reg-in (Gp i)) (reg-ok (regs loc) (Gp i)) e) , ∧-r (reg-in (Gp i)) (reg-ok (regs loc) (Gp i)) e

-- …and the register a passed load writes is realised
load-dst : RegsReal → ∀ src r (loc : LocState FS) → load-ok? src r loc ≡ true → Realised (role-of r)
load-dst rr src r loc e = rr r (∧-r (src-rd-to src r loc) (reg-in r) e)

-- the register a passed load reads through (`s-reg`, `p-at`, `s-addr-at`)
load-src-valid : RegsReal → ∀ src r (loc : LocState FS) → load-ok? src r loc ≡ true
               → ∀ x → src-rd-to src r loc ≡ reg-rd loc x → ValidReg (regs loc) x
load-src-valid rr src r loc e x q = reg-rd-valid rr loc x (trans (sym q) (∧-l (src-rd-to src r loc) (reg-in r) e))

-- the register a passed store stores, and the one it stores through
-- (`q`: a store the register check covers, `p-at` and `p-slot`; D769: a record
-- word takes the bit, `rec-val-valid`)
store-val-valid : RegsReal → ∀ r p (loc : LocState FS) → store-ok? r p loc ≡ true → st-rd loc r p ≡ reg-rd loc r → ValidReg (regs loc) r
store-val-valid rr r p loc e q = reg-rd-valid rr loc r (trans (sym q) (∧-l (st-rd loc r p) (place-rd p loc) e))

rec-val-valid : RegsReal → ∀ r k (loc : LocState FS) → store-ok? r (p-rec k) loc ≡ true → reg-ok (regs loc) r ≡ true → ValidReg (regs loc) r
rec-val-valid rr Input1 k loc e ok = ok
rec-val-valid rr Output k loc e ok = ok
rec-val-valid rr (Gp i) k loc e ok = rr (Gp i) (∧-l (reg-in (Gp i)) (place-rd (p-rec k) loc) e) , ok

store-at-valid : RegsReal → ∀ r r′ k (loc : LocState FS) → store-ok? r (p-at r′ k) loc ≡ true → ValidReg (regs loc) r′
store-at-valid rr r r′ k loc e = reg-rd-valid rr loc r′ (∧-r (reg-rd loc r) (place-rd (p-at r′ k) loc) e)

-- plan 0.111 S3a (D769): A RECORD WORD STORED DEAD (`SMCore.rec-forget`):
-- the arch stored the register's word, whatever it was, so the word at the
-- record's address is there, and a later load of it reads one (into a
-- register the machine then holds unwritten, `drop-bit`). The address is the
-- record's fixed one (`rec-cell-addr`), so no view change moves it.
RecDef : Memory → ℕ → Set
RecDef m k = RecW k × Σ Word (λ w → readMem m (heap-base + k * slot-size) ≡ just w)

-- …kept by any memory that writes one word: the word there is the written one
-- or the old one
def-write : ∀ (m m′ : Memory) a v → readMem m′ a ≡ just v → (∀ a′ → ¬ (a′ ≡ a) → readMem m′ a′ ≡ readMem m a′)
          → ∀ k → RecDef m k → RecDef m′ k
def-write m m′ a v at off k (rw , w , e) = rw , go (heap-base + k * slot-size ≟ a)
  where
    go : Dec (heap-base + k * slot-size ≡ a) → Σ Word (λ w′ → readMem m′ (heap-base + k * slot-size) ≡ just w′)
    go (yes refl) = v , at
    go (no ne)    = w , trans (off (heap-base + k * slot-size) ne) e

-- D818: THE RECORD WORD AN ARCH KEEPS IN A REGISTER (x86-64's head word in `%r14`, D813). Every other written cell is
-- in memory (`InMem`); with `hd-on` false every cell is.
hd-cell : HeapLocation
hd-cell = heap-loc (mkHeapRef 0) hd-word

InMem : HeapLocation → Set
InMem hl = T hd-on → ¬ (hl ≡ hd-cell)

record FlatCorr (hv : HeapView) (fs : FlatState) (s : State) : Set where
  field
    -- plan 0.111 S3a (D769): `Input1` and `Output` as `gp-eq`: a register the
    -- machine wrote holds its value's encoding. After an external call the
    -- callee has left some word in each (`SMCore.sigop-regs`), and the run
    -- never reads it unwritten (the register check, D641)
    in1-eq  : reg-ok (regs (floc fs)) Input1 ≡ true → rreg s in1-reg ≡ enc-sv hv (readReg (regs (floc fs)) Input1)
    out-eq  : reg-ok (regs (floc fs)) Output ≡ true → rreg s out-reg ≡ enc-sv hv (readReg (regs (floc fs)) Output)
    -- plan 0.159 R4 (D530): THE REGISTER FILE. A realised `Gp i` the machine
    -- wrote holds its value's encoding (an unwritten one holds anything: the
    -- run never reads it, the register gate)
    gp-eq   : ∀ i → Realised (role-gp i) → reg-ok (regs (floc fs)) (Gp i) ≡ true
            → rreg s (reg-of (role-gp i)) ≡ enc-sv hv (readReg (regs (floc fs)) (Gp i))
    -- THE CLOSURE REGISTER (D097). `%r12` mirrors the flat `fclosure`, which is
    -- where the abstract machine keeps the closure pointer (`exec-abstract`
    -- treats `instr-save-closure-reg` as the identity precisely because that
    -- register lives at the FLAT level). Untracked until now, because nothing
    -- READ it — the call does: `call *0x8(%r12)` dereferences it, so without
    -- this field the concrete call's target is unrelated to anything abstract.
    -- (D924) where the arch keeps it in a register of its own; else `CompiledCorr.clos-at` says it, at a call's moves
    clos-eq  : T clos-on → rreg s clos-reg ≡ enc-sv hv (fclosure fs)
    halt-eq : xhalted s ≡ halted (floc fs)
    -- THE STACK ANCHOR (plan 0.61): `%rsp` IS the current frame's base. Frames
    -- move with the stack pointer, so this holds at every step — and it is what
    -- gives a stack POINTER its address (`enc-sv (SV-Ptr (AtStack f k))`).
    sp-eq  : rreg s sp-reg ≡ frame-base (current-frame (falloc fs))
    -- THE FRONTIER: `%r15` (the bump allocator's heap top) IS the view's frontier.
    -- This is what makes the next `instr-alloc-heap` provable: the fresh block's
    -- address is read off the concrete machine, not predicted from the abstract state.
    frontier-eq  : rreg s heap-reg ≡ hfront hv
    -- Every mapped cell belongs to a block the ABSTRACT allocator has handed out
    -- (ref-id below the abstract counter). Together with `dom-below` this is what
    -- makes the next allocation fresh on BOTH sides.
    dom-fresh : ∀ {hl : HeapLocation} → HDom hv hl →
                ref-id (heap-ref hl) < next-heap-ref (falloc fs)
    -- THE CONVERSE COVERAGE (2026-07-30 vacuity fix): every cell the abstract
    -- machine has WRITTEN is in the view's domain. Without it the domain could be
    -- empty while the abstract heap holds data — `heap-eq` only constrains cells
    -- IN the domain — and then "the cell I am about to dereference is mapped" is
    -- simply FALSE. That was `load-indirect-live` / `-suc-live` /
    -- `store-indirect{,-suc}-live`, four postulates whose heap view was
    -- UNIVERSALLY QUANTIFIED and tied to nothing: instantiating them at a view
    -- with `HDom = λ _ → ⊥` derived `⊥` (probed 2026-07-30). They are now
    -- PROJECTIONS of this field, which every step re-establishes.
    dom-written : ∀ (hl : HeapLocation) {w : StoredValue FS}
                → heapMem (floc fs) hl ≡ just w → HDom hv hl
    -- IN-BOUNDS COVERAGE (2026-07-30 vacuity fix, the store side): every cell
    -- WITHIN an allocated block's size is mapped, whether or not it has been
    -- written yet. A store's target is exactly such a cell (the block was just
    -- allocated), so `store-indirect{,-suc}-live` reduce to a STATE-ONLY
    -- in-bounds fact — no view left to instantiate adversarially, which is what
    -- made those two postulates false for any view.
    -- Maintained by `extend-view` alone: the fresh block enters with all `n` of
    -- its cells (`ext-fresh`), and `AllocState.block-size` records the same `n`.
    dom-sized : ∀ (hl : HeapLocation)
              → heap-offset hl < block-size (falloc fs) (ref-id (heap-ref hl))
              → HDom hv hl
    -- ONE DIRECTION ONLY (plan 0.123 A.4 step 4), as the stack's `Window`: the
    -- concrete cell matches wherever the ABSTRACT cell is WRITTEN. An unwritten
    -- cell is never read (reading one faults, and the run never faults —
    -- `RunWF.heap-load-written`), so nothing is claimed about it, and a fresh
    -- block needs no concrete freshness.
    heap-eq : ∀ (hl : HeapLocation) → InMem hl → {v : StoredValue FS} → heapMem (floc fs) hl ≡ just v →
              readMem (memory s) (haddr hv hl) ≡ just (enc-sv hv v)
    -- D818: …and the head word, where the arch keeps it, is in its register
    head-eq : T hd-on → ∀ {v : StoredValue FS} → heapMem (floc fs) hd-cell ≡ just v → rreg s hd-reg ≡ enc-sv hv v
    -- BOUNDED to the current frame's reserved slots (k < frame-slots). An
    -- UNBOUNDED ∀ k would be unsatisfiable (it would claim the CALLER's slots,
    -- above rsp, holding live data, ≡ the abstract `nothing`). The bound is the
    -- current frame's reserved slot count `frame-slots` (Plan 0.63: it lives
    -- with the frame stack, in the AllocState — there used to be a mirror of
    -- it in the register file), NOT the compile-time frontier
    -- next-slot — so frame ops that move rsp (alloc/dealloc-stack) shrink/grow
    -- the bound in lockstep with rsp, and reclaim-to (next-slot only) leaves it
    -- stable. Mirrors heap-eq's LiveIn bound.
    -- THE LAYOUT SEPARATION (plan 0.54 rung D): the heap frontier is at or below
    -- the stack pointer. The heap grows UP from its base (`add r15, n*8`) and the
    -- stack grows DOWN (`sub rsp, n*8`), so this single carried inequality is the
    -- whole of heap/stack disjointness: a live cell is BELOW the frontier
    -- (`dom-below`), hence below `%rsp`, hence below every slot address
    -- `%rsp + 8k`. No maximum stack depth and no concrete addresses are needed —
    -- only the two allocating instructions have to re-establish it, which is
    -- exactly where memory exhaustion lives.
    --
    -- Step 3 splits it in two through the high-water mark: `hfront ≤ lo` is a law
    -- of the view (`front-lo`) and `lo ≤ %rsp` is this field. The derived
    -- composite is the top-level `sep` below, so every disjointness consumer is
    -- unchanged.
    lo-le : lo hv ≤ rreg s sp-reg
    -- D488: THE STACK LIMIT, once the start has set it: record word 0 holds it.
    -- No abstract step writes the word (`RecW`), and every other store lands
    -- above it (`HeapView.dom-above`, the stack above the frontier).
    lim-eq : hstarted hv ≡ true → readMem (memory s) heap-base ≡ just (hlim hv)
    -- plan 0.111 S3a (D769): a record word stored dead is there (`RecDef`)
    rdead-def : ∀ k → InMem (heap-loc (mkHeapRef 0) k) → rdead (floc fs) k ≡ true → RecDef (memory s) k
    -- (`untouched`, the VIRGIN REGION `[hfront, lo)` read as unmapped, STOOD
    -- HERE: an allocation's freshness rested on it. Since `heap-eq` claims only
    -- written cells, a fresh block owes nothing, and it went — plan 0.123 A.4
    -- step 4.)
    -- EVERY LIVE FRAME (Plan 0.63, D085) — see `StackWindows`. The bound per
    -- frame is its OWN reservation (`frame-slots` for the current one, the
    -- remembered count for each saved caller): an unbounded ∀ k would be
    -- unsatisfiable (it would claim the cells beyond the outermost frame,
    -- which the loader owns, are the abstract `nothing`).
    stack-eq : StackWindows (amap hv) (memory s) (stackMem (floc fs))
                            (lo hv) (frames-of (falloc fs))
open FlatCorr

------------------------------------------------------------------------
-- THE POST-STATE, NOT THE UPDATE (Plan 0.65 G1c step 2).
--
-- Every `sim-*` below used to STATE its conclusion over a reconstructed state:
-- `mkstate (xwriteReg (xregs s) rax v) (memory s) (flags s) (pc s + 1)
-- (xhalted s)` — 44 five-field record literals, and the reason this module
-- could not be arch-generic. riscv64's state has four fields and no flags at
-- all, so a core that BUILDS x86-64's state is x86-64's forever.
--
-- The fix is not to parameterise over the update. It is to stop performing one:
-- take the post-state as given and say what must HOLD of it. `ArithSimCore`'s
-- rule, and the reason it is the right one here is visible in what is absent —
-- FLAGS. All 44 literals either preserved `flags s` or took an opaque
-- `newFlags`; not one proof ever read them. Stated this way the core cannot
-- mention flags because it has no state constructor to put them in, and every
-- arch's extra state components (flags, CSRs, whatever) are covered for free.
--
-- The pc is absent for the same reason, and that is a finding rather than an
-- omission: `FlatCorr` has no pc field. The pc discipline lives one layer up,
-- in the block-steps, so a register write's correspondence genuinely does not
-- constrain it.
--
-- INDEXED BY `Role`, not by `Reg`: `off-role` needs "the roles I did not write
-- are unchanged", which over eight named registers is 28 inequalities and over
-- the enum is one `ρ' ≢ ρ` that every call site discharges with `λ ()`.
------------------------------------------------------------------------
record SetsRole (s s' : State) (ρ : Role) (v : Word) : Set where
  field
    at-role    : rreg s' (reg-of ρ) ≡ v
    off-role   : ∀ ρ' → {Realised ρ'} → ¬ (ρ' ≡ ρ)
               → rreg s' (reg-of ρ') ≡ rreg s (reg-of ρ')
    keeps-mem  : memory s' ≡ memory s
    keeps-halt : xhalted s' ≡ xhalted s
open SetsRole

------------------------------------------------------------------------
-- Transporting the fields a role write does not touch. One helper per
-- `FlatCorr` field, so a `sim-*` record literal stays as short as it was when
-- the post-state was concrete — `in1-eq corr` becomes `keep-in1 corr st (λ ())`
-- and the `(λ ())` IS the distinctness the concrete `writeReg` used to supply
-- by reduction.
--
-- `dom-fresh` / `dom-written` / `dom-sized` need no helper: read their
-- signatures and they never mention the machine state at all.
------------------------------------------------------------------------
module _ {hv : HeapView} {fs : FlatState} {s s' : State} {ρ : Role} {v : Word}
         (corr : FlatCorr hv fs s) (st : SetsRole s s' ρ v) where

  keep-in1 : ¬ (role-in1 ≡ ρ) → reg-ok (regs (floc fs)) Input1 ≡ true
           → rreg s' in1-reg ≡ enc-sv hv (readReg (regs (floc fs)) Input1)
  keep-in1 ne ok = trans (off-role st role-in1 ne) (in1-eq corr ok)


  keep-out : ¬ (role-out ≡ ρ) → reg-ok (regs (floc fs)) Output ≡ true
           → rreg s' out-reg ≡ enc-sv hv (readReg (regs (floc fs)) Output)
  keep-out ne ok = trans (off-role st role-out ne) (out-eq corr ok)


  keep-clos : ¬ (role-clos ≡ ρ) → T clos-on → rreg s' clos-reg ≡ enc-sv hv (fclosure fs)
  keep-clos ne on = trans (off-role st role-clos {on} ne) (clos-eq corr on)

  keep-sp : ¬ (role-sp ≡ ρ)
          → rreg s' sp-reg ≡ frame-base (current-frame (falloc fs))
  keep-sp ne = trans (off-role st role-sp ne) (sp-eq corr)

  keep-heap-reg : ¬ (role-heap ≡ ρ) → rreg s' heap-reg ≡ hfront hv
  keep-heap-reg ne = trans (off-role st role-heap ne) (frontier-eq corr)

  keep-halt : xhalted s' ≡ halted (floc fs)
  keep-halt = trans (keeps-halt st) (halt-eq corr)

  keep-gp : (∀ i → ¬ (role-gp i ≡ ρ))
          → ∀ i → Realised (role-gp i) → reg-ok (regs (floc fs)) (Gp i) ≡ true
          → rreg s' (reg-of (role-gp i)) ≡ enc-sv hv (readReg (regs (floc fs)) (Gp i))
  keep-gp ne i re ok = trans (off-role st (role-gp i) {re} (ne i)) (gp-eq corr i re ok)

  keep-heap : ∀ (hl : HeapLocation) → InMem hl → {v : StoredValue FS} → heapMem (floc fs) hl ≡ just v
            → readMem (memory s') (haddr hv hl) ≡ just (enc-sv hv v)
  keep-heap hl im d = trans (cong (λ m → readMem m (haddr hv hl)) (keeps-mem st)) (heap-eq corr hl im d)

  -- D818: a write to another role keeps the head word's register
  keep-head : ¬ (role-hd ≡ ρ) → T hd-on → ∀ {w : StoredValue FS} → heapMem (floc fs) hd-cell ≡ just w
            → rreg s' hd-reg ≡ enc-sv hv w
  keep-head ne on e = trans (off-role st role-hd {on} ne) (head-eq corr on e)

  keep-lo-le : ¬ (role-sp ≡ ρ) → lo hv ≤ rreg s' sp-reg
  keep-lo-le ne = subst (lo hv ≤_) (sym (off-role st role-sp ne)) (lo-le corr)

  keep-stack : StackWindows (amap hv) (memory s') (stackMem (floc fs))
                            (lo hv) (frames-of (falloc fs))
  keep-stack = subst (λ m → StackWindows (amap hv) m (stackMem (floc fs)) (lo hv) (frames-of (falloc fs)))
                     (sym (keeps-mem st)) (stack-eq corr)

  keep-lim : hstarted hv ≡ true → readMem (memory s') heap-base ≡ just (hlim hv)
  keep-lim e = trans (cong (λ m → readMem m heap-base) (keeps-mem st)) (lim-eq corr e)

  keep-dead : ∀ k → InMem (heap-loc (mkHeapRef 0) k) → rdead (floc fs) k ≡ true → RecDef (memory s') k
  keep-dead k im e = subst (λ m → RecDef m k) (sym (keeps-mem st)) (rdead-def corr k im e)

------------------------------------------------------------------------
-- Plan 0.123 A.4: a run that writes NO role's register, nor memory, nor the
-- halt flag (the room check that fits: a scratch register and the flags). The
-- whole correspondence carries over.
------------------------------------------------------------------------
record KeepsRoles (s s' : State) : Set where
  field
    kr-role : ∀ ρ → {Realised ρ} → rreg s' (reg-of ρ) ≡ rreg s (reg-of ρ)
    kr-mem  : memory s' ≡ memory s
    kr-halt : xhalted s' ≡ xhalted s
open KeepsRoles

keep-all : ∀ {hv : HeapView} {fs : FlatState} {s s' : State}
         → FlatCorr hv fs s → KeepsRoles s s' → FlatCorr hv fs s'
keep-all {hv} {fs} corr kr = record
  { in1-eq      = λ ok → trans (kr-role kr role-in1) (in1-eq corr ok)
  ; out-eq      = λ ok → trans (kr-role kr role-out) (out-eq corr ok)
  ; gp-eq       = λ i re ok → trans (kr-role kr (role-gp i) {re}) (gp-eq corr i re ok)
  ; clos-eq     = λ on → trans (kr-role kr role-clos {on}) (clos-eq corr on)
  ; halt-eq     = trans (kr-halt kr) (halt-eq corr)
  ; sp-eq       = trans (kr-role kr role-sp) (sp-eq corr)
  ; frontier-eq = trans (kr-role kr role-heap) (frontier-eq corr)
  ; dom-fresh   = dom-fresh corr
  ; dom-written = dom-written corr
  ; dom-sized   = dom-sized corr
  ; heap-eq     = λ hl im d → trans (cong (λ m → readMem m (haddr hv hl)) (kr-mem kr)) (heap-eq corr hl im d)
  ; head-eq     = λ on e → trans (kr-role kr role-hd {on}) (head-eq corr on e)
  ; lo-le       = subst (lo hv ≤_) (sym (kr-role kr role-sp)) (lo-le corr)
  ; stack-eq    = subst (λ m → StackWindows (amap hv) m (stackMem (floc fs)) (lo hv) (frames-of (falloc fs)))
                        (sym (kr-mem kr)) (stack-eq corr)
  ; lim-eq      = λ e → trans (cong (λ m → readMem m heap-base) (kr-mem kr)) (lim-eq corr e)
  ; rdead-def   = λ k im e → subst (λ m → RecDef m k) (sym (kr-mem kr)) (rdead-def corr k im e)
  }

------------------------------------------------------------------------
-- …and the same for a MEMORY write. `SetsRole`'s mirror: one cell changes,
-- every register and the halt flag do not. `off-addr` is what the concrete
-- `writeMem`'s address `≡ᵇ` test used to give by reduction, and stating it
-- makes the alias reasoning read better rather than worse — the store lemmas
-- below case-split on `hl ≟HL hl'` and then USE the law, where they used to
-- `rewrite ≡ᵇ-refl` / `≢→≡ᵇfalse` through the memory model.
--
-- Note there is no `keeps-regs ρ → ρ ≢ …` premise: a store touches no
-- register at all, so all five roles are preserved unconditionally.
------------------------------------------------------------------------
-- D488: every stack address is above the limit's word: `heap-base` is below
-- the frontier, the frontier at or below the mark, the mark at or below `%rsp`
sp-above : ∀ {hv : HeapView} {fs : FlatState} {s : State} → FlatCorr hv fs s
         → ∀ d → heap-base < rreg s sp-reg + d
sp-above {hv} corr d =
  <-≤-trans (base-front hv) (≤-trans (front-lo hv) (≤-trans (lo-le corr) (m≤m+n _ d)))

record SetsMem (s s' : State) (a : ℕ) (v : Word) : Set where
  field
    at-addr  : readMem (memory s') a ≡ just v
    off-addr : ∀ a' → ¬ (a' ≡ a)
             → readMem (memory s') a' ≡ readMem (memory s) a'
    mem-regs : ∀ ρ → rreg s' (reg-of ρ) ≡ rreg s (reg-of ρ)
    mem-halt : xhalted s' ≡ xhalted s
open SetsMem

module _ {hv : HeapView} {fs : FlatState} {s s' : State} {wa : ℕ} {wv : Word}
         (corr : FlatCorr hv fs s) (sm : SetsMem s s' wa wv) where

  mkeep-in1 : reg-ok (regs (floc fs)) Input1 ≡ true → rreg s' in1-reg ≡ enc-sv hv (readReg (regs (floc fs)) Input1)
  mkeep-in1 ok = trans (mem-regs sm role-in1) (in1-eq corr ok)


  mkeep-out : reg-ok (regs (floc fs)) Output ≡ true → rreg s' out-reg ≡ enc-sv hv (readReg (regs (floc fs)) Output)
  mkeep-out ok = trans (mem-regs sm role-out) (out-eq corr ok)


  mkeep-clos : T clos-on → rreg s' clos-reg ≡ enc-sv hv (fclosure fs)
  mkeep-clos on = trans (mem-regs sm role-clos) (clos-eq corr on)

  mkeep-sp : rreg s' sp-reg ≡ frame-base (current-frame (falloc fs))
  mkeep-sp = trans (mem-regs sm role-sp) (sp-eq corr)

  mkeep-heap-reg : rreg s' heap-reg ≡ hfront hv
  mkeep-heap-reg = trans (mem-regs sm role-heap) (frontier-eq corr)

  mkeep-halt : xhalted s' ≡ halted (floc fs)
  mkeep-halt = trans (mem-halt sm) (halt-eq corr)

  mkeep-gp : ∀ i → Realised (role-gp i) → reg-ok (regs (floc fs)) (Gp i) ≡ true
           → rreg s' (reg-of (role-gp i)) ≡ enc-sv hv (readReg (regs (floc fs)) (Gp i))
  mkeep-gp i re ok = trans (mem-regs sm (role-gp i)) (gp-eq corr i re ok)

  mkeep-lo-le : lo hv ≤ rreg s' sp-reg
  mkeep-lo-le = subst (lo hv ≤_) (sym (mem-regs sm role-sp)) (lo-le corr)

  -- D488: a store above the limit's word keeps it
  mkeep-lim : heap-base < wa → hstarted hv ≡ true → readMem (memory s') heap-base ≡ just (hlim hv)
  mkeep-lim lt e = trans (off-addr sm heap-base (λ eq → <-irrefl eq lt)) (lim-eq corr e)

  mkeep-dead : ∀ k → InMem (heap-loc (mkHeapRef 0) k) → rdead (floc fs) k ≡ true → RecDef (memory s') k
  mkeep-dead k im e = def-write (memory s) (memory s') wa wv (at-addr sm) (off-addr sm) k (rdead-def corr k im e)

  -- D818: a memory write keeps the head word's register (the flat heap's head cell given unchanged)
  mkeep-head : T hd-on → ∀ {w : StoredValue FS} → heapMem (floc fs) hd-cell ≡ just w → rreg s' hd-reg ≡ enc-sv hv w
  mkeep-head on e = trans (mem-regs sm role-hd) (head-eq corr on e)

------------------------------------------------------------------------
-- THE TWO COMBINED SHAPES, and they exist because the ISA does — not because
-- the interface wanted generality. `call` lowers `%rsp` AND stores the return
-- address in the slot it just freed; `alloc-heap`'s two-instruction block
-- writes Output and the frontier. Neither decomposes into two `SetsRole`s,
-- because the INTERMEDIATE state is not something either lemma is given.
--
-- (A single record indexed by "which roles and which address were written"
-- would subsume all four. Worth doing when the module moves into `FlatCore`;
-- not worth doing speculatively here, where four concrete shapes cover 33
-- lemmas and each says exactly what its instruction does.)
------------------------------------------------------------------------
record SetsRoleMem (s s' : State) (ρ : Role) (v : Word) (a : ℕ) (mv : Word) : Set where
  field
    rm-at-role  : rreg s' (reg-of ρ) ≡ v
    rm-off-role : ∀ ρ' → {Realised ρ'} → ¬ (ρ' ≡ ρ)
                → rreg s' (reg-of ρ') ≡ rreg s (reg-of ρ')
    rm-at-addr  : readMem (memory s') a ≡ just mv
    rm-off-addr : ∀ a' → ¬ (a' ≡ a)
                → readMem (memory s') a' ≡ readMem (memory s) a'
    rm-halt     : xhalted s' ≡ xhalted s

record Sets2Roles (s s' : State) (ρ₁ ρ₂ : Role) (v₁ v₂ : Word) : Set where
  field
    at-role₁  : rreg s' (reg-of ρ₁) ≡ v₁
    at-role₂  : rreg s' (reg-of ρ₂) ≡ v₂
    off-roles : ∀ ρ → {Realised ρ} → ¬ (ρ ≡ ρ₁) → ¬ (ρ ≡ ρ₂)
              → rreg s' (reg-of ρ) ≡ rreg s (reg-of ρ)
    keeps-mem₂  : memory s' ≡ memory s
    keeps-halt₂ : xhalted s' ≡ xhalted s
open Sets2Roles

------------------------------------------------------------------------
-- The window a straight-line instruction addresses: the CURRENT frame's,
-- in the `%rsp`-relative form the emitted code uses. This is the head of
-- the frame list, re-anchored through `sp-eq` — i.e. exactly the field
-- `stack-eq` used to BE, now derived.
------------------------------------------------------------------------
-- (`stk`/`f`/`b` are EXPLICIT: `Window` unfolds during conversion, and then
-- `stk f k` with a non-variable `f` is not a Miller pattern — an implicit
-- would just block.)
win-at : ∀ (am : AddrMap) (mem : Memory) (stk : StackMem FS) (f : Frame) (b : ℕ) (base : ℕ)
       → base ≡ frame-base f
       → (∀ (k : Slot) → k < b → ∀ (v : StoredValue FS) → stk f k ≡ just v
            → readMem mem (base + slot-to-disp k) ≡ just (enc-sv-at am v))
       → Window am mem stk f b
win-at am mem stk f b base eq w k k<b v ev rewrite sym eq = w k k<b v ev

win-off : ∀ (am : AddrMap) (mem : Memory) (stk : StackMem FS) (f : Frame) (b : ℕ) (base : ℕ)
        → base ≡ frame-base f → Window am mem stk f b
        → ∀ (k : Slot) → k < b → ∀ (v : StoredValue FS) → stk f k ≡ just v
        → readMem mem (base + slot-to-disp k) ≡ just (enc-sv-at am v)
win-off am mem stk f b base eq w k k<b v ev rewrite eq = w k k<b v ev

-- The current frame's window, as a `Window` (the head of the list).
stack-eq-win : ∀ {hv : HeapView} {fs : FlatState} {s : State} → FlatCorr hv fs s
             → Window (amap hv) (memory s) (stackMem (floc fs))
                      (current-frame (falloc fs)) (frame-slots (falloc fs))
stack-eq-win corr = proj₁ (proj₂ (stack-eq corr))

stack-eq-cur : ∀ {hv : HeapView} {fs : FlatState} {s : State} → FlatCorr hv fs s
             → ∀ (k : Slot) → k < frame-slots (falloc fs)
             → ∀ (v : StoredValue FS)
             → stackMem (floc fs) (current-frame (falloc fs)) k ≡ just v
             → readMem (memory s) (rreg s sp-reg + slot-to-disp k)
               ≡ just (enc-sv hv v)
stack-eq-cur {hv} {fs} {s} corr =
  win-off (amap hv) (memory s) (stackMem (floc fs))
          (current-frame (falloc fs)) (frame-slots (falloc fs))
          (rreg s sp-reg) (sp-eq corr) (stack-eq-win corr)

-- THE LAYOUT SEPARATION, derived: the heap frontier is at or below `%rsp`,
-- through the high-water mark (`front-lo` then `lo-le`). Every heap/stack
-- disjointness consumer uses THIS — the field it replaces had the same type.
sep : ∀ {hv : HeapView} {fs : FlatState} {s : State}
    → FlatCorr hv fs s → hfront hv ≤ rreg s sp-reg
sep {hv} corr = ≤-trans (front-lo hv) (lo-le corr)

-- THE VIRGIN REGION, LOWERED (plan 0.54 rung D step 3). `%rsp` descending below
-- the high-water mark moves the mark down with it; everything else about the view
-- (the address map, the domain, the frontier) is UNCHANGED, so `enc-sv` and
-- `HDom` are definitionally the same at the descended view and every other
-- `FlatCorr` field transports verbatim.
--
-- Lowering is a WEAKENING of `untouched` (a smaller region), which is why no
-- write can break it and why the descending instructions can write below the old
-- `%rsp` at all: they descend first, then write inside `[lo', %rsp)`.
descend-view : (hv : HeapView) (lo' : ℕ) → lo' ≤ lo hv → Floor hv lo' → HeapView
descend-view hv lo' _ front-lo' = record
  { haddr     = haddr hv
  ; caddr     = caddr hv
  ; HDom      = HDom hv
  ; hfront    = hfront hv
  ; haddr-suc = haddr-suc hv
  ; haddr-inj = haddr-inj hv
  ; dom-below = dom-below hv
  ; lo        = lo'
  ; front-lo  = fl-front front-lo'
  ; front-pos = front-pos hv
  ; dom-pos   = dom-pos hv
  ; rec-dom   = rec-dom hv
  ; rec-addr  = rec-addr hv
  ; hlim       = hlim hv
  ; hstarted   = hstarted hv
  ; dom-above  = dom-above hv
  ; base-front = base-front hv
  ; front-slotted = front-slotted hv
  ; dom-slotted   = dom-slotted hv
  }

-- (No encoding-transport lemma is needed across a descent: `descend-view` copies
-- `haddr` verbatim, and the encoding is a function of the map alone — `enc-sv`
-- unfolds to `enc-sv-at (amap hv)` on both sides. That is the whole reason the
-- wrapper above exists.)

-- Plan 0.107: THE HEAP REGISTER AT THE HEAP'S BASE — the start's first half
-- (`lea r15, once_heap_base`; the base is 0 w.l.o.g.). Nothing abstract moves:
-- the view's frontier already IS the base, which the start's caller supplies.
sim-heap-base : {hv : HeapView} (fs : FlatState) (s s' : State) (b : ℕ)
  → FlatCorr hv fs s
  → SetsRole s s' role-heap b
  → hfront hv ≡ b
  → FlatCorr hv fs s'
sim-heap-base {hv} fs s s' b corr st h0 = record
  { gp-eq = keep-gp corr st (λ _ ()) ; in1-eq  = keep-in1 corr st (λ ())
  ; out-eq  = keep-out corr st (λ ())
  ; clos-eq = keep-clos corr st (λ ()) ; halt-eq = keep-halt corr st ; sp-eq = keep-sp corr st (λ ())
  ; frontier-eq = trans (at-role st) (sym h0)
  ; dom-fresh = dom-fresh corr ; dom-written = dom-written corr ; dom-sized = dom-sized corr
  ; heap-eq = keep-heap corr st ; head-eq = keep-head corr st (λ ())
  ; lo-le = keep-lo-le corr st (λ ()) ; stack-eq = keep-stack corr st ; lim-eq = keep-lim corr st ; rdead-def = keep-dead corr st
  }

-- plan 0.108: `instr-reg-op out-nz` (Output := its word's truth, as a tag):
-- the arch computes `word ≠ 0` into the Output role. The premise is the
-- dataflow fact the engine supplies (`RunWF.out-nz-output-word`).
-- (D769: `Output` passed the register check, `ok`, as the step's gate asks)
sim-out-nz : {hv : HeapView} (w : _) (fs : FlatState) (s s' : State) → FlatCorr hv fs s
  → nz-gate (regs (floc fs)) ≡ true
  → readReg (regs (floc fs)) Output ≡ SV-Lit fits-int w
  → SetsRole s s' role-out (if w ≡ᵇ 0 then 0 else 1)
  → FlatCorr hv (flat-step-straight (instr-reg-op out-nz) fs) s'
sim-out-nz {hv} w fs s s' corr ok eq st =
  subst (λ t → FlatCorr hv t s') (sym (straight-pass (instr-reg-op out-nz) fs ok)) (record
  { gp-eq = keep-gp corr st (λ _ ()) ; in1-eq = keep-in1 corr st (λ ())
  ; out-eq = λ _ → trans (at-role st) (cong (λ v → enc-sv hv (sv-nz v)) (sym eq))

  ; clos-eq = keep-clos corr st (λ ()) ; halt-eq = keep-halt corr st ; sp-eq = keep-sp corr st (λ ()) ; frontier-eq = keep-heap-reg corr st (λ ()) ; dom-fresh = dom-fresh corr ; dom-written = dom-written corr ; dom-sized = dom-sized corr ; heap-eq = keep-heap corr st ; head-eq = keep-head corr st (λ ()) ; lo-le = keep-lo-le corr st (λ ()) ; stack-eq = keep-stack corr st ; lim-eq = keep-lim corr st ; rdead-def = keep-dead corr st })


-- (plan 0.159 bool L1) `out-z`: Output := its tag flipped (`sv-z`), past its gate (a tag or an `Int` word)
sim-out-z : {hv : HeapView} (fs : FlatState) (s s' : State) → FlatCorr hv fs s
  → FlatMachine.gate-ok {FS} (instr-reg-op out-z) (floc fs) (falloc fs) ≡ true
  → SetsRole s s' role-out (enc-sv hv (sv-z (readReg (regs (floc fs)) Output)))
  → FlatCorr hv (flat-step-straight (instr-reg-op out-z) fs) s'
sim-out-z {hv} fs s s' corr ok st =
  subst (λ t → FlatCorr hv t s') (sym (straight-pass (instr-reg-op out-z) fs ok)) (record
  { gp-eq = keep-gp corr st (λ _ ()) ; in1-eq = keep-in1 corr st (λ ())
  ; out-eq = λ _ → at-role st
  ; clos-eq = keep-clos corr st (λ ()) ; halt-eq = keep-halt corr st ; sp-eq = keep-sp corr st (λ ()) ; frontier-eq = keep-heap-reg corr st (λ ()) ; dom-fresh = dom-fresh corr ; dom-written = dom-written corr ; dom-sized = dom-sized corr ; heap-eq = keep-heap corr st ; head-eq = keep-head corr st (λ ()) ; lo-le = keep-lo-le corr st (λ ()) ; stack-eq = keep-stack corr st ; lim-eq = keep-lim corr st ; rdead-def = keep-dead corr st })


------------------------------------------------------------------------
-- Boolean bridge for the conditional-branch correspondence (Plan 0.34):
-- the typed `sv-is-zero (SV-Tag n)` and the untyped `n ≡ᵇ 0` agree.
-- (sim-test-scratch / sim-test-tag retired — c-test-*/c-je folded into the
-- single c-branch-* instruction; the branch correspondence is built in the
-- Stage-2 block-step. sv-tag-zero / enc-zero retained for reuse there.)
------------------------------------------------------------------------
sv-tag-zero : ∀ (n : ℕ) → sv-is-zero (SV-Tag {FS} n) ≡ (n ≡ᵇ 0)
sv-tag-zero zero    = refl
sv-tag-zero (suc _) = refl

-- (Over the ADDRESS MAP, like the other encoding lemmas: a `{hv}` used only under
-- `enc-sv`/`haddr` cannot be inferred — see the note at `enc-sv-at`.)
enc-zero : ∀ {am : AddrMap} (v : StoredValue FS) (n : ℕ) → v ≡ SV-Tag n → (enc-sv-at am v ≡ᵇ 0) ≡ sv-is-zero v
enc-zero .(SV-Tag n) n refl = sym (sv-tag-zero n)

------------------------------------------------------------------------
-- Heap load: load-indirect-suc (Output := *(sucLoc Input1)) ↔
-- `mov rax, [rdi + slot-size]`. Hypotheses (cata cursor + live child
-- cell): Input1 = SV-Ptr (AtDynamic hl),  heapMem (sucHL hl) = just w.
-- The x86 ADDRESS law (haddr hv (sucHL hl) = haddr hv hl + slot-size) is a
-- separate concern (proving execInstr REACHES this post-state); here we
-- relate the read VALUES: new rax = enc-sv hv w = enc-sv hv (new Output).
------------------------------------------------------------------------

------------------------------------------------------------------------
-- Heap load (no offset): load-indirect (Output := *Input1) ↔
-- `mov rax, [rdi]`. Sibling of load-indirect-suc; reads the cell Input1
-- points to directly. Same reduce-then-correspond structure.
------------------------------------------------------------------------

------------------------------------------------------------------------
-- Heap STORES (Plan 0.32 Phase D). A heap write ↔ x86 `mov [addr], reg`.
-- The crux: relate the typed heap update `writeHeapMem` (decides cells by
-- ≟HL) to the x86 memory update `writeMem` (decides addresses by ≡ᵇ).
-- They agree because haddr hv is INJECTIVE (the memory injection).
------------------------------------------------------------------------
-- The store correspondence: writing `v` at heap cell `hl` (x86: haddr hv hl)
-- preserves the heap agreement at every other cell, and installs enc-sv v
-- at `hl`. Case-split on ≟HL; enc-hl-inj turns cell-distinctness into
-- address-distinctness so the x86 `≡ᵇ` test resolves the same way.
-- store-heap-eq now works over LIVE cells only: the write target `hl` is live,
-- and the correspondence + result quantify over live `hl'`. Distinctness for the
-- no-alias case is `enc-hl-inj-live` (the allocator's `blocks-disjoint` on live
-- blocks) — dead cells are never compared.
store-heap-eq : ∀ (hv : HeapView) (hl : HeapLocation) (v : StoredValue FS) (s s' : State) (ls : LocState FS)
  → SetsMem s s' (haddr hv hl) (enc-sv hv v)
  → HDom hv hl
  → (∀ (hl' : HeapLocation) {w : StoredValue FS} → heapMem ls hl' ≡ just w → HDom hv hl')
  → (∀ hl' → InMem hl' → ∀ {w} → heapMem ls hl' ≡ just w → readMem (memory s) (haddr hv hl') ≡ just (enc-sv hv w))
  → ∀ hl' → InMem hl' → ∀ {w} → writeHeapMem (heapMem ls) hl v hl' ≡ just w
  → readMem (memory s') (haddr hv hl') ≡ just (enc-sv hv w)
-- (writeHeapMem is with-free now, so the `with hl ≟HL hl'` below reduces
-- it directly — no read-after-write accessor lemmas needed.)
store-heap-eq hv hl v s s' ls sm live-hl dw pre hl' im eq with hl ≟HL hl'
store-heap-eq hv hl v s s' ls sm live-hl dw pre .hl im refl | yes refl = at-addr sm
... | no ¬p = trans (off-addr sm (haddr hv hl')
                      (λ q → ¬p (sym (haddr-inj hv (dw hl' eq) live-hl q))))
                    (pre hl' im eq)

-- COVERAGE under a HEAP store (2026-07-30 vacuity fix): the written cell is in the
-- domain by the store's own liveness premise, every other cell is unchanged. Same
-- `with hl ≟HL hl'` shape as `store-heap-eq` (writeHeapMem is with-free, so the
-- decision reduces it).
store-dom-written : ∀ (hv : HeapView) (hl : HeapLocation) (v : StoredValue FS) (ls : LocState FS)
  → HDom hv hl
  → (∀ (hl' : HeapLocation) {w : StoredValue FS} → heapMem ls hl' ≡ just w → HDom hv hl')
  → ∀ (hl' : HeapLocation) {w : StoredValue FS}
  → writeHeapMem (heapMem ls) hl v hl' ≡ just w → HDom hv hl'
store-dom-written hv hl v ls live pre hl' eq with hl ≟HL hl'
... | yes refl = live
... | no ¬p    = pre hl' eq

-- plan 0.111 S3a (D769): a record word stored dead — the cell holds none
-- after, every other is unchanged
forget-heap-eq : ∀ (hv : HeapView) (hl : HeapLocation) (s s' : State) (ls : LocState FS) {v′ : Word}
  → SetsMem s s' (haddr hv hl) v′
  → HDom hv hl
  → (∀ (hl' : HeapLocation) {w : StoredValue FS} → heapMem ls hl' ≡ just w → HDom hv hl')
  → (∀ hl' → InMem hl' → ∀ {w} → heapMem ls hl' ≡ just w → readMem (memory s) (haddr hv hl') ≡ just (enc-sv hv w))
  → ∀ hl' → InMem hl' → ∀ {w} → forgetHeapMem (heapMem ls) hl hl' ≡ just w
  → readMem (memory s') (haddr hv hl') ≡ just (enc-sv hv w)
forget-heap-eq hv hl s s' ls sm live-hl dw pre hl' im {w} eq = go (hl ≟HL hl') eq
  where
    go : (d : Dec (hl ≡ hl')) → forgetHeapMem-aux {hl} {hl'} d (heapMem ls hl') ≡ just w
       → readMem (memory s') (haddr hv hl') ≡ just (enc-sv hv w)
    go (yes _) ()
    go (no ¬p) e = trans (off-addr sm (haddr hv hl') (λ q → ¬p (sym (haddr-inj hv (dw hl' e) live-hl q)))) (pre hl' im e)

forget-dom-written : ∀ (hv : HeapView) (hl : HeapLocation) (ls : LocState FS)
  → (∀ (hl' : HeapLocation) {w : StoredValue FS} → heapMem ls hl' ≡ just w → HDom hv hl')
  → ∀ (hl' : HeapLocation) {w : StoredValue FS}
  → forgetHeapMem (heapMem ls) hl hl' ≡ just w → HDom hv hl'
forget-dom-written hv hl ls pre hl' {w} eq = go (hl ≟HL hl') eq
  where
    go : (d : Dec (hl ≡ hl')) → forgetHeapMem-aux {hl} {hl'} d (heapMem ls hl') ≡ just w → HDom hv hl'
    go (yes _) ()
    go (no _)  e = pre hl' e

------------------------------------------------------------------------
-- THE FRAME-LIST TRANSPORTS (Plan 0.63, D085). Every step re-establishes
-- `stack-eq` through one of these four.
------------------------------------------------------------------------

-- A write that misses `a` leaves the read at `a` alone.
-- …and the cell the write DID land on (D098: the call reads back what it just
-- pushed, one step later, on the return).
read-write-hit : ∀ (mem : Memory) (waddr : ℕ) (v' : Word)
               → readMem (writeMem mem waddr v') waddr ≡ just v'
read-write-hit mem waddr v' rewrite ≡ᵇ-refl waddr = refl

read-write-miss : ∀ (mem : Memory) (waddr : ℕ) (v' : Word) (a : ℕ) → (a ≡ waddr → ⊥)
                → readMem (writeMem mem waddr v') a ≡ readMem mem a
read-write-miss mem waddr v' a ne rewrite ≢⇒≡ᵇfalse a waddr ne = refl

-- THE FLOOR IS ONLY EVER READ AT THE HEAD, so replacing it there is the whole
-- of both frame moves: `enter-frame` conses (the tail's floor becomes the
-- caller's base), `leave-frame` drops the head (the floor drops back to `lo`).
windows-reanchor : ∀ {am : AddrMap} {mem : Memory} {stk : StackMem FS}
                     (fl fl' : ℕ) (f : Frame) (b : ℕ) (fr : List (Frame × ℕ))
                 → fl' ≤ frame-base f
                 → StackWindows am mem stk fl  ((f , b) ∷ fr)
                 → StackWindows am mem stk fl' ((f , b) ∷ fr)
windows-reanchor fl fl' f b fr le (_ , win , rest) = le , win , rest

-- LOWER THE FLOOR of a whole frame list. The floor is only ever a LOWER bound
-- (`fl ≤ frame-base f`), and each tail's floor is computed from its own head,
-- so dropping the initial floor weakens the head's bound and touches nothing
-- else. `c-thunk` needs it: growing a frame re-anchors the SAVED frames at the
-- grown window's end, which sits at or below where they were anchored before.
windows-lower : ∀ {am : AddrMap} {mem : Memory} {stk : StackMem FS}
                  (fl fl' : ℕ) (fr : List (Frame × ℕ))
              → fl' ≤ fl → StackWindows am mem stk fl fr → StackWindows am mem stk fl' fr
windows-lower fl fl' []             le w                = tt
windows-lower fl fl' ((f , b) ∷ fr) le (bd , win , rest) = ≤-trans le bd , win , rest

-- A STORE THAT ONLY FORGETS preserves every window. Direct consequence of
-- `Window` being one-directional: it constrains a cell only where the abstract
-- side holds a value, so removing values can never invalidate it. `c-thunk`'s
-- frame clear is the instance — the saved frames' windows ride across it
-- without any frame-distinctness argument.
windows-forget : ∀ {am : AddrMap} {mem : Memory} (stk stk' : StackMem FS)
                   (fl : ℕ) (fr : List (Frame × ℕ))
               → (∀ (f : Frame) (k : Slot) (v : StoredValue FS) → stk' f k ≡ just v → stk f k ≡ just v)
               → StackWindows am mem stk fl fr → StackWindows am mem stk' fl fr
windows-forget stk stk' fl []             kept w                 = tt
windows-forget {am} {mem} stk stk' fl ((f , b) ∷ fr) kept (bd , win , rest) =
  bd
  , (λ k k<b v ev → win k k<b v (kept f k v ev))
  , windows-forget {am} {mem} stk stk' (frame-base f + slots b) fr kept rest

-- LEAVE: the epilogue DROPS THE HEAD, so the caller's window is the TAIL of
-- the pre-state's evidence. This is the payoff of scoping `stack-eq` over the
-- whole frame stack: `sim-dealloc-stack`'s `caller-window` premise — the
-- explicit statement of the gap D084 exposed — becomes a theorem, and it is
-- the same evidence `c-ret`'s block-step will need. The floor drops back to
-- `lo` (a weakening — the caller's base is above the callee's window end).
-- J-style on the frame stack so `leave-frame-aux` reduces.
windows-leave : ∀ {am : AddrMap} {mem : Memory} {stk : StackMem FS}
                  (alloc : AllocState {FS}) (fl : ℕ)
              → StackWindows am mem stk fl (frames-of alloc)
              → StackWindows am mem stk fl (frames-of (leave-frame alloc))
windows-leave {am} {mem} {stk} alloc fl w = go (saved-frames alloc) refl w
  where
    go : ∀ (sf : List (Frame × ℕ)) → saved-frames alloc ≡ sf
       → StackWindows am mem stk fl ((current-frame alloc , frame-slots alloc) ∷ sf)
       → StackWindows am mem stk fl (frames-of (leave-frame-aux sf alloc))
    go []              eq w'                          rewrite eq = w'
    go ((f , b) ∷ rst) eq (bd , _ , (bd' , win' , rest')) =
      ≤-trans bd (≤-trans (m≤m+n (frame-base (current-frame alloc))
                                 (slots (frame-slots alloc))) bd')
      , win' , rest'

-- TRANSPORT: anything that leaves every cell AT OR ABOVE THE FLOOR alone —
-- concretely (the x86 memory) and abstractly (the frame's slots) — preserves
-- every window. Both the heap store (it writes strictly below `lo`) and the
-- TAIL of a stack store (it writes strictly below the caller's floor) are
-- instances; so is a view whose address map only changed off the stack.
windows-above : ∀ {am : AddrMap} (mem mem' : Memory) (stk stk' : StackMem FS)
                  (fl : ℕ) (fr : List (Frame × ℕ))
              → (∀ (a : ℕ) → fl ≤ a → readMem mem' a ≡ readMem mem a)
              → (∀ (f : Frame) → fl ≤ frame-base f → ∀ (k : Slot) → stk' f k ≡ stk f k)
              → StackWindows am mem stk fl fr → StackWindows am mem' stk' fl fr
windows-above mem mem' stk stk' fl []             ag ab w = tt
windows-above {am} mem mem' stk stk' fl ((f , b) ∷ fr) ag ab (bd , win , rest) =
  bd
  , (λ k k<b v ev → trans (ag (frame-base f + slot-to-disp k)
                              (≤-trans bd (m≤m+n (frame-base f) (slot-to-disp k))))
                          (win k k<b v (trans (sym (ab f bd k)) ev)))
  , windows-above {am} mem mem' stk stk' (frame-base f + slots b) fr
      (λ a le  → ag a  (≤-trans up le))
      (λ f' le → ab f' (≤-trans up le))
      rest
  where up : fl ≤ frame-base f + slots b
        up = ≤-trans bd (m≤m+n (frame-base f) (slots b))

-- A STORE AT THE GAP CELL PRESERVES EVERY WINDOW (plan 0.65 G2, 2026-08-16).
--
-- riscv64's body marker SPILLS — `sd ra, 8b(sp)` — and the cell it writes is
-- the current frame's window END: the slot D086 gave the CALL. The head's own
-- window stops one slot short of it, and the CALLER's base is one slot past it.
--
-- That last half is `GapNext` and nothing weaker. `StackWindows` threads its
-- floor as a `≤`, so from the windows alone the caller could start EXACTLY on
-- the cell being written, and the store would be clobbering its slot 0. So the
-- marker's store is legal precisely because the call reserved that cell — and
-- `RetAddrs`, not `StackWindows`, is where that is recorded. x86-64 never met
-- this: its marker writes no memory at all.
window-store-above : ∀ {am : AddrMap} (mem : Memory) (stk : StackMem FS)
                       (a : ℕ) (v : Word) (f : Frame) (b : ℕ)
                   → frame-base f + slots b ≤ a
                   → Window am mem stk f b
                   → Window am (writeMem mem a v) stk f b
window-store-above mem stk a v f b le win k k<b sv st =
  trans (read-write-miss mem a v (frame-base f + slot-to-disp k)
          (<⇒≢ (<-≤-trans (+-monoʳ-< (frame-base f) (*-monoˡ-< slot-size k<b)) le)))
        (win k k<b sv st)

windows-store-gap : ∀ {am : AddrMap} (mem : Memory) (stk : StackMem FS) (v : Word)
                      (fl : ℕ) (f : Frame) (b : ℕ) (fr : List (Frame × ℕ))
                  → GapNext (frame-base f + slots b) fr
                  → StackWindows am mem stk fl ((f , b) ∷ fr)
                  → StackWindows am (writeMem mem (frame-base f + slots b) v) stk fl
                                  ((f , b) ∷ fr)
windows-store-gap mem stk v fl f b [] gn (bd , win , rest) =
  bd , window-store-above mem stk (frame-base f + slots b) v f b ≤-refl win , tt
windows-store-gap {am} mem stk v fl f b ((f₀ , b₀) ∷ fr) gn (bd , win , rest) =
  bd , window-store-above mem stk a v f b ≤-refl win
     , windows-lower (frame-base f₀) a ((f₀ , b₀) ∷ fr) a≤next
         (windows-above mem (writeMem mem a v) stk stk (frame-base f₀) ((f₀ , b₀) ∷ fr)
            (λ c le → read-write-miss mem a v c
                        (λ eq → <⇒≢ (<-≤-trans a<next le) (sym eq)))
            (λ _ _ _ → refl)
            (windows-reanchor a (frame-base f₀) f₀ b₀ fr ≤-refl rest))
  where
    a : ℕ
    a = frame-base f + slots b
    -- the caller's base is ONE SLOT past the cell — `GapNext`, and this is the
    -- half `StackWindows` cannot supply
    a<next : a < frame-base f₀
    a<next = subst (a <_) gn (m<m+n a slot-size>0)
    a≤next : a ≤ frame-base f₀
    a≤next = <⇒≤ a<next

-- A write strictly BELOW the floor is invisible to every window: the heap
-- store's case, where the floor is `lo` and the target is a mapped cell.
windows-write-below : ∀ {am : AddrMap} {s s' : State} (stk : StackMem FS)
                        (waddr : ℕ) (v' : Word) (fl : ℕ) (fr : List (Frame × ℕ))
                    → SetsMem s s' waddr v'
                    → waddr < fl
                    → StackWindows am (memory s) stk fl fr
                    → StackWindows am (memory s') stk fl fr
windows-write-below {am} {s} {s'} stk waddr v' fl fr sm lt =
  windows-above {am} (memory s) (memory s') stk stk fl fr
    (λ a fl≤a → off-addr sm a (λ eq → <⇒≢ (<-≤-trans lt fl≤a) (sym eq)))
    (λ _ _ _ → refl)

-- STACK preservation under a HEAP store, derived rather than assumed: the
-- written cell is mapped, so it is below the frontier (`dom-below`), which is
-- at or below the high-water mark (`front-lo`), which is the frame list's
-- floor. This is what retires the per-site `disj` premise the heap stores used
-- to take — the same argument as the old one-frame `sep`, now for EVERY frame.
windows-heap-store : ∀ {hv : HeapView} {fs : FlatState} {s s' : State}
                       (hl : HeapLocation) (v' : Word) → HDom hv hl
                   → (corr : FlatCorr hv fs s)
                   → SetsMem s s' (haddr hv hl) v'
                   → StackWindows (amap hv) (memory s')
                                  (stackMem (floc fs)) (lo hv) (frames-of (falloc fs))
windows-heap-store {hv} {fs} {s} hl v' d corr sm =
  windows-write-below (stackMem (floc fs)) (haddr hv hl) v'
    (lo hv) (frames-of (falloc fs)) sm (<-≤-trans (dom-below hv d) (front-lo hv)) (stack-eq corr)

-- store-indirect: *Input1 := Output ↔ `mov [rdi], rax`. Hypotheses:
--   Input1 = SV-Ptr (AtDynamic hl)   (destination is a heap cell)
--   the value is heap-storable (writeLoc reduces to writeLocToHeap) — the
--   caller discharges this by `refl` for any non-stack-pointer value (all
--   cata-stored values: tags + heap pointers).

-- store-indirect-suc: *(sucLoc Input1) := Output ↔ `mov [rdi+slot], rax`.

------------------------------------------------------------------------
-- plan 0.123 B.4 α: THE OFFSET FORMS. The address law at any offset is the
-- slot law iterated (a block is contiguous); the value correspondences are the
-- `-suc` ones at `offsetHL hl k`.
------------------------------------------------------------------------
haddr-offset : ∀ (hv : HeapView) (hl : HeapLocation) (k : ℕ)
             → haddr hv (offsetHL hl k) ≡ haddr hv hl + k * slot-size
haddr-offset hv (heap-loc r o) zero    = sym (+-identityʳ (haddr hv (heap-loc r o)))
haddr-offset hv (heap-loc r o) (suc k) =
  trans (haddr-suc hv (heap-loc r (k + o)))
        (trans (cong (_+ slot-size) (haddr-offset hv (heap-loc r o) k))
               (trans (+-assoc (haddr hv (heap-loc r o)) (k * slot-size) slot-size)
                      (cong (haddr hv (heap-loc r o) +_) (+-comm (k * slot-size) slot-size))))

------------------------------------------------------------------------
-- D470/D472: THE ALLOCATOR RECORD'S WORDS. The record is mapped (`rec-dom`), so
-- the abstract counter is past it (`dom-fresh`) and the record's gate passes;
-- a load reads a written cell, a store writes a mapped one, at the cell's
-- address (`rec-addr`: the record's symbol, plus the word's offset).
------------------------------------------------------------------------

rec-cell : ℕ → HeapLocation
rec-cell k = heap-loc (mkHeapRef 0) k

rec-gate-open : ∀ (hv : HeapView) {fs : FlatState} {s : State} → FlatCorr hv fs s
              → ∀ k → rec-gate (falloc fs) k ≡ just (AtDynamic (rec-cell k))
rec-gate-open hv {fs} corr k = go (next-heap-ref (falloc fs)) (dom-fresh corr (rec-dom hv 1 (s≤s (s≤s z≤n))))
  where
    go : ∀ n → 0 < n → rec-at n k ≡ just (AtDynamic (rec-cell k))
    go (suc _) _ = refl

-- D488: word 0 is the arch's, never mapped: were it, it would sit at
-- `heap-base` (one word under word 1), which every mapped address is above
rec0-unmapped : ∀ (hv : HeapView) → HDom hv (rec-cell 0) → ⊥
rec0-unmapped hv d = <-irrefl (sym at0) (dom-above hv d)
  where
    at0 : haddr hv (rec-cell 0) ≡ heap-base
    at0 = +-cancelʳ-≡ slot-size (haddr hv (rec-cell 0)) heap-base
            (trans (sym (haddr-suc hv (rec-cell 0))) (rec-addr hv))

-- D818: THE RECORD HAS NO SIZE. Were word 0 of block 0 in bounds it would be mapped (`dom-sized`), and word 0 is
-- never mapped; so no cell in bounds of its block is a record word — in particular not the head word an arch keeps
-- in a register (`InMem`). A pointer's cell is in bounds (`in-block?`), so loads and stores through one stay in memory.
rec-unsized : ∀ {hv : HeapView} {fs : FlatState} {s : State} → FlatCorr hv fs s → ∀ o → o < block-size (falloc fs) 0 → ⊥
rec-unsized {hv} corr o lt = rec0-unmapped hv (dom-sized corr (rec-cell 0) (≤-<-trans z≤n lt))

sized-inmem : ∀ {hv : HeapView} {fs : FlatState} {s : State} → FlatCorr hv fs s
            → ∀ hl → heap-offset hl < block-size (falloc fs) (ref-id (heap-ref hl)) → InMem hl
sized-inmem corr .hd-cell lt _ refl = rec-unsized corr hd-word lt

-- …and a cell of the same block as an in-bounds pointer's (`FlatPtrBounds.PtrB`) is not one either, at any offset
ptr-inmem : ∀ {hv : HeapView} {fs : FlatState} {s : State} → FlatCorr hv fs s
          → ∀ hl → heap-offset hl < block-size (falloc fs) (ref-id (heap-ref hl)) → ∀ k → InMem (offsetHL hl k)
ptr-inmem {fs = fs} corr (heap-loc r o) lt k _ q =
  rec-unsized corr o (subst (λ i → o < block-size (falloc fs) i) (cong (λ l → ref-id (heap-ref l)) q) lt)

ptr-inmem-suc : ∀ {hv : HeapView} {fs : FlatState} {s : State} → FlatCorr hv fs s
              → ∀ hl → heap-offset hl < block-size (falloc fs) (ref-id (heap-ref hl)) → InMem (sucHL hl)
ptr-inmem-suc {fs = fs} corr (heap-loc r o) lt _ q =
  rec-unsized corr o (subst (λ i → o < block-size (falloc fs) i) (cong (λ l → ref-id (heap-ref l)) q) lt)

-- D818: NO REGISTER POINTS INTO THE RECORD — a read through one stays in memory, at any offset. From the machine's
-- pointer bounds (`FlatPtrBounds.PtrBoundsWF`, the run's invariant) and the record's size of 0.
RegsOff : FlatState → Set
RegsOff fs = ∀ r hl → readReg (regs (floc fs)) r ≡ SV-Ptr (AtDynamic hl) → ∀ k → InMem (offsetHL hl k)

inmem-0 : ∀ hl → InMem (offsetHL hl 0) → InMem hl
inmem-0 (heap-loc r o) im = im

regs-off : ∀ {hv : HeapView} {fs : FlatState} {s : State} → FlatCorr hv fs s → PtrBoundsWF fs → RegsOff fs
regs-off {fs = fs} corr wf r hl e k = ptr-inmem corr hl (ptr-bounds-cell fs r hl wf e) k

live-inmem : ∀ {hv : HeapView} {fs : FlatState} {s : State} → FlatCorr hv fs s
           → ∀ hl → in-block? (live-size (falloc fs)) (AtDynamic hl) ≡ true → InMem hl
live-inmem {hv} {fs} corr .hd-cell ib _ refl = go (AllocState.freed (falloc fs) 0) ib
  where
    go : ∀ b → (hd-word <ᵇ (if b then 0 else block-size (falloc fs) 0)) ≡ true → ⊥
    go true  ()
    go false e = rec-unsized corr hd-word (<ᵇ⇒< hd-word (block-size (falloc fs) 0) (subst T (sym e) tt))

rec-cell-addr : ∀ (hv : HeapView) k → HDom hv (rec-cell k) → haddr hv (rec-cell k) ≡ heap-base + k * slot-size
rec-cell-addr hv zero    d = ⊥-elim (rec0-unmapped hv d)
rec-cell-addr hv (suc k) _ =
  trans (cong (haddr hv) (cong (heap-loc (mkHeapRef 0)) (+-comm 1 k)))
  (trans (haddr-offset hv (heap-loc (mkHeapRef 0) 1) k)
        (trans (cong (_+ k * slot-size) (rec-addr hv)) (+-assoc heap-base slot-size (k * slot-size))))

------------------------------------------------------------------------
-- D488: THE START SETS THE STACK LIMIT. Its view is the old one with the limit
-- set; the store of record word 0 misses every written cell and every window
-- (all above `heap-base`), so the whole correspondence carries over.
------------------------------------------------------------------------
-- (its check put the frontier at or below `L`)
start-view : (hv : HeapView) (L : ℕ) → HeapView
start-view hv L = record hv { hlim = L ; hstarted = true }

-- the limit's word is below the high-water mark
base-lo : ∀ (hv : HeapView) → heap-base < lo hv
base-lo hv = <-≤-trans (base-front hv) (front-lo hv)

sim-set-lim : {hv : HeapView} (fs : FlatState) (s s' : State) (L : ℕ)
  → FlatCorr hv fs s → SetsMem s s' heap-base L → FlatCorr (start-view hv L) fs s'
sim-set-lim {hv} fs s s' L corr sm = record
  { gp-eq = mkeep-gp corr sm ; in1-eq = mkeep-in1 corr sm ; out-eq = mkeep-out corr sm ; clos-eq = mkeep-clos corr sm
  ; halt-eq = mkeep-halt corr sm ; sp-eq = mkeep-sp corr sm ; frontier-eq = mkeep-heap-reg corr sm
  ; dom-fresh = dom-fresh corr ; dom-written = dom-written corr ; dom-sized = dom-sized corr
  ; heap-eq = λ hl im d → trans (off-addr sm (haddr hv hl) (λ e → <-irrefl (sym e) (dom-above hv (dom-written corr hl d))))
                             (heap-eq corr hl im d)
  ; lo-le = mkeep-lo-le corr sm
  ; stack-eq = windows-above (memory s) (memory s') (stackMem (floc fs)) (stackMem (floc fs)) (lo hv)
                 (frames-of (falloc fs))
                 (λ a le → off-addr sm a (λ e → <-irrefl (sym e) (<-≤-trans (base-lo hv) le)))
                 (λ _ _ _ → refl) (stack-eq corr)
  ; head-eq = mkeep-head corr sm
  ; lim-eq = λ _ → at-addr sm ; rdead-def = mkeep-dead corr sm }

------------------------------------------------------------------------
-- STACK STORE: `store-at-slot slot` (stack[current-frame, slot] := Output) ↔
-- `mov [rsp + slot-to-disp slot], rax`. The write UPDATES the current-frame
-- stack correspondence; distinct slots map to distinct x86 addresses (slot-to-
-- disp injective under +-cancel/*-cancel), so the x86 `≡ᵇ` address test and the
-- abstract `slot ≟ k` decision agree cell-by-cell — the rsp-relative analogue of
-- `store-heap-eq`. A stack write must also leave the HEAP correspondence intact,
-- which needs stack/heap address-disjointness (`disj`, a layout invariant).
------------------------------------------------------------------------

-- slot-address injectivity: same base ⇒ equal x86 slot addresses ⇒ equal slots.
slot-addr-inj : ∀ (base : ℕ) (k slot : Slot)
              → (base + slot-to-disp k ≡ base + slot-to-disp slot) → k ≡ slot
slot-addr-inj base k slot eq =
  *-cancelʳ-≡ k slot slot-size (+-cancelˡ-≡ base (slot-to-disp k) (slot-to-disp slot) eq)

atstack-slot-inj : ∀ (cf : Frame) {a b : Slot} → AtStack {FS} cf a ≡ AtStack cf b → a ≡ b
atstack-slot-inj cf refl = refl

atstack-frame-inj : ∀ {f g : Frame} {a b : Slot} → AtStack {FS} f a ≡ AtStack g b → f ≡ g
atstack-frame-inj refl = refl

-- HEAP preservation under a STACK store: symmetric to store-stack-eq — writing at
-- the stack address `waddr` leaves every live heap cell `haddr hv hl'` unchanged,
-- given stack/heap disjointness (`disj`).
store-slot-heap-eq : ∀ (hv : HeapView) (waddr : ℕ) (v' : Word) (s s' : State) (ls : LocState FS)
  → SetsMem s s' waddr v'
  → (∀ (hl' : HeapLocation) {w : StoredValue FS} → heapMem ls hl' ≡ just w → HDom hv hl')
  → (∀ hl' → InMem hl' → ∀ {w} → heapMem ls hl' ≡ just w → readMem (memory s) (haddr hv hl') ≡ just (enc-sv hv w))
  → (∀ hl' → HDom hv hl' → (waddr ≡ haddr hv hl') → ⊥)
  → ∀ hl' → InMem hl' → ∀ {w} → heapMem ls hl' ≡ just w → readMem (memory s') (haddr hv hl') ≡ just (enc-sv hv w)
store-slot-heap-eq hv waddr v' s s' ls sm dw pre disj hl' im eq =
  trans (off-addr sm (haddr hv hl') (λ q → disj hl' (dw hl' eq) (sym q))) (pre hl' im eq)

-- STACK read-back under the stack store: reading slot `k` after writing slot `slot`
-- (same current frame `cf`) — `k ≡ slot` ⇒ the written value; else the old value.
-- The x86 side (writeMem/≡ᵇ) and abstract side (writeLoc/≟) agree via slot-addr-inj.
-- J-style aux over the slot decision (passed as a value, NOT `with`): a `with slot ≟ k`
-- would abstract the scrutinee inside the abstract `writeStackMem-aux (… ≟F …) (slot ≟ k)`
-- as `yes refl`, diverging from the read-back lemma's `slot ≟ slot` form. Feeding the
-- Dec to `go` keeps the goal's readLoc/writeLoc intact so the lemmas apply.
-- ONE-DIRECTION form (Plan 0.54 rung D): the hypothesis and the conclusion both
-- speak only about WRITTEN cells. The `k ≡ slot` case no longer has to say the
-- concrete cell was previously unmapped — it just reads back what was written,
-- which is why this survives frame re-entry over dirty memory.
store-slot-stack-eq : ∀ {am : AddrMap} {s s' : State} (base : ℕ) (slot : Slot) (Out : StoredValue FS) (ls : LocState FS) (cf : Frame) (bound : ℕ)
  → SetsMem s s' (base + slot-to-disp slot) (enc-sv-at am Out)
  → (∀ k → k < bound → ∀ (v : StoredValue FS) → stackMem ls cf k ≡ just v
       → readMem (memory s) (base + slot-to-disp k) ≡ just (enc-sv-at am v))
  → ∀ k → k < bound → ∀ (v : StoredValue FS)
  → readLoc (writeLoc ls (AtStack cf slot) Out) (AtStack cf k) ≡ just v
  → readMem (memory s') (base + slot-to-disp k) ≡ just (enc-sv-at am v)
store-slot-stack-eq {am} {s} {s'} base slot Out ls cf bound sm old k k<b v ev = go (k ≟ slot) ev
  where
    just-inj : ∀ {x y : StoredValue FS} → just x ≡ just y → x ≡ y
    just-inj refl = refl
    go : Dec (k ≡ slot)
       → readLoc (writeLoc ls (AtStack cf slot) Out) (AtStack cf k) ≡ just v
       → readMem (memory s') (base + slot-to-disp k) ≡ just (enc-sv-at am v)
    go (yes refl) ev' =
      trans (at-addr sm)
            (cong (λ w → just (enc-sv-at am w))
                  (just-inj (trans (sym (writeLoc-read-same-stack ls cf slot Out)) ev')))
    go (no  p)    ev' =
      trans (off-addr sm (base + slot-to-disp k)
              (λ eq → p (slot-addr-inj base k slot eq)))
            (old k k<b v (trans (sym (writeLoc-preserves-other ls (AtStack cf slot) (AtStack cf k) Out
                                        (λ eq → p (sym (atstack-slot-inj cf eq))))) ev'))

-- THE WHOLE FRAME LIST under a stack store at the CURRENT frame's slot. The
-- head window is updated cell by cell (`store-slot-stack-eq`); every OLDER
-- frame is untouched — and BOTH halves of that need `slot < b`:
--   concretely, the write lands strictly below `frame-base cf + slots b`,
--   which is the caller's floor;
--   abstractly, a caller's base is then strictly above `cf`'s, so it is a
--   DIFFERENT FRAME and `writeLoc-preserves-other` applies.
-- Without the bound the claim is FALSE, not merely unprovable: a store past
-- its own reservation is a store into the caller's window. That is why
-- `sim-store-at-slot` now takes it — the emitted-code discipline
-- (`slot-read-in-frame`) supplies it at every call site.
windows-slot-store : ∀ {am : AddrMap} {s s' : State} (ls : LocState FS) (cf : Frame)
                       (b : ℕ) (slot : Slot) (Out : StoredValue FS)
                       (fl : ℕ) (fr : List (Frame × ℕ))
                   → SetsMem s s' (frame-base cf + slot-to-disp slot) (enc-sv-at am Out)
                   → slot < b
                   → StackWindows am (memory s) (stackMem ls) fl ((cf , b) ∷ fr)
                   → StackWindows am (memory s')
                                     (stackMem (writeLoc ls (AtStack cf slot) Out)) fl ((cf , b) ∷ fr)
windows-slot-store {am} {s} {s'} ls cf b slot Out fl fr sm slot<b (bd , win , rest) =
  bd
  , store-slot-stack-eq {am} (frame-base cf) slot Out ls cf b sm win
  , windows-above {am} (memory s) (memory s') (stackMem ls) (stackMem (writeLoc ls (AtStack cf slot) Out))
      (frame-base cf + slots b) fr
      (λ a le → off-addr sm a (λ eq → <⇒≢ (<-≤-trans w<fl le) (sym eq)))
      (λ f' le k → writeLoc-preserves-other ls (AtStack cf slot) (AtStack f' k) Out
                     (λ eq → <-irrefl (cong frame-base (atstack-frame-inj eq)) (base< le)))
      rest
  where
    waddr = frame-base cf + slot-to-disp slot
    w<fl : waddr < frame-base cf + slots b
    w<fl = +-monoʳ-< (frame-base cf) (*-monoˡ-< slot-size slot<b)
    base< : ∀ {f' : Frame} → frame-base cf + slots b ≤ frame-base f' → frame-base cf < frame-base f'
    base< le = <-≤-trans (m<m+n (frame-base cf) (*-monoˡ-< slot-size (≤-<-trans z≤n slot<b))) le

------------------------------------------------------------------------
-- STACK ALLOCATION: `instr-alloc-stack n` (reserve n slots) ↔ `sub rsp, n*8`.
-- The abstract advances the slot frontier (next-slot += n) and the frame-slots
-- counter; the x86 lowers rsp by n*8. Because alloc-stack sits at a FRAME
-- ENTRY (`next-slot ≡ 0`, WF), the bounded stack-eq covers ONLY the fresh new
-- slots k < n — no existing slots to re-anchor across the rsp shift. Those
-- fresh slots are uninitialised on BOTH sides (abstract stackMem = nothing;
-- the fresh x86 stack region below rsp is unwritten), so the new correspondence
-- is `nothing ≡ nothing`. The 4 tracked registers, halt, and heap are untouched
-- (heap liveness is invariant under a next-slot change — `liveinv`). Flags are
-- clobbered by `sub` but FlatCorr is flag-free, so the post is flag-parametric.
------------------------------------------------------------------------

------------------------------------------------------------------------
-- THE CLOSURE BODY'S RESERVATION: `c-thunk _ b` ↔ `label (thunk _) ; sub rsp, 8b`.
--
-- D086: this GROWS the frame the CALL already entered rather than pushing a new
-- one — the concrete `call` already consumed one slot for the return address,
-- and that slot is not abstractly addressable (it holds a code address, which
-- lives in the ghost `fret`). So `grow-frame` shifts the current frame and
-- resets its reservation, leaving `saved-frames` ALONE.
--
-- The window story differs from `sim-alloc-stack` accordingly: there is no new
-- saved frame, the OLD current window is simply replaced, and the saved frames
-- are re-anchored at the grown window's END — which `fits` places exactly at
-- the old base, so `windows-lower` carries them across.
--
-- Unblocked by the one-directional `Window` (Plan 0.54 rung D): this used to be
-- unprovable because the callee's window demanded UNMAPPED concrete cells, and
-- a closure applied twice at one depth re-enters over its predecessor's data.
-- The head window is now vacuous from `fresh-abs` alone.
------------------------------------------------------------------------
sim-thunk : {hv : HeapView} (b : ℕ)
            (fs : FlatState) (s s' : State) → FlatCorr hv fs s
  -- NO `fresh-abs` PREMISE (Plan 0.54 rung D): `do-thunk` CLEARS the entered
  -- frame, so the callee window is vacuous by COMPUTATION rather than by
  -- assumption. Postulating freshness here would have been assuming something
  -- false — a re-entered frame keeps the previous incarnation's writes unless
  -- the machine clears them, which is why the fix belongs in `do-thunk`.
  → (lo' : ℕ) (lo'≤lo : lo' ≤ lo hv) (front-lo' : Floor hv lo')
  → lo' ≤ rreg s sp-reg ∸ slots b
  → slots b ≤ rreg s sp-reg
  → SetsRole s s' role-sp (rreg s sp-reg ∸ slots b)
  → FlatCorr (descend-view hv lo' lo'≤lo front-lo') (do-thunk b fs) s'
sim-thunk {hv} b fs s s' corr lo' lo'≤lo front-lo' lo'≤sp-reg fits st = record
  { gp-eq = keep-gp corr st (λ _ ()) ; in1-eq = keep-in1 corr st (λ ()) ; out-eq = keep-out corr st (λ ())
  ; clos-eq = keep-clos corr st (λ ()) ; halt-eq = keep-halt corr st
  ; sp-eq = trans (at-role st) newbase
  ; frontier-eq = keep-heap-reg corr st (λ ()) ; dom-fresh = dom-fresh corr ; dom-written = dom-written corr
  ; dom-sized = dom-sized corr
  ; heap-eq = keep-heap corr st ; head-eq = keep-head corr st (λ ())
  ; lo-le = subst (lo' ≤_) (sym (at-role st)) lo'≤sp-reg
  ; stack-eq = subst (λ m → StackWindows (amap hv) m (stackMem (floc (do-thunk b fs))) lo'
                                          (frames-of (falloc (do-thunk b fs))))
                     (sym (keeps-mem st)) windows-s
  ; lim-eq = keep-lim corr st ; rdead-def = keep-dead corr st }
  where
    cf = current-frame (falloc fs)
    nothing≢just : ∀ {A : Set} {x : A} → nothing ≡ just x → ⊥
    nothing≢just ()
    -- the entered frame reads `nothing` below its reservation, by `clear-frame`
    head-window : ∀ (k : Slot) → k < b → ∀ (v : StoredValue FS)
                → stackMem (floc (do-thunk b fs)) (shift-frame cf b) k ≡ just v
                → readMem (memory s) (frame-base (shift-frame cf b) + slot-to-disp k)
                    ≡ just (enc-sv-at (amap (descend-view hv lo' lo'≤lo front-lo')) v)
    head-window k k<b v ev with FrameSemantics._≟F_ FS (shift-frame cf b) (shift-frame cf b) | Data.Nat.Properties._<?_ k b
    ... | yes _ | yes _ = ⊥-elim (nothing≢just ev)
    ... | yes _ | no ¬p = ⊥-elim (¬p k<b)
    ... | no ¬q | _     = ⊥-elim (¬q refl)
    newbase : rreg s sp-reg ∸ slots b ≡ frame-base (shift-frame cf b)
    newbase = trans (cong (_∸ slots b) (sp-eq corr))
                    (trans (cong (λ w → frame-base cf ∸ b * w) (sym word-eq))
                           (sym (shift-base cf b)))
    tail-le : frame-base (shift-frame cf b) + slots b ≤ frame-base cf
    tail-le = ≤-reflexive (trans (cong (_+ slots b) (sym newbase))
                                 (trans (m∸n+n≡m fits) (sp-eq corr)))
    windows-s = subst (lo' ≤_) newbase lo'≤sp-reg
              , head-window
              , windows-forget (stackMem (floc fs)) (stackMem (floc (do-thunk b fs)))
                  (frame-base (shift-frame cf b) + slots b) (saved-frames (falloc fs))
                  (λ f' k' v' → MemOps.clear-frame-just (stackMem (floc fs))
                                  (shift-frame cf b) b f' k' v')
                  (windows-lower (frame-base cf + slots (frame-slots (falloc fs)))
                     (frame-base (shift-frame cf b) + slots b)
                     (saved-frames (falloc fs))
                     (≤-trans tail-le (m≤m+n (frame-base cf) (slots (frame-slots (falloc fs)))))
                     (proj₂ (proj₂ (stack-eq corr))))

------------------------------------------------------------------------
-- THE CALL (D098): `instr-call-closure` ↔ `call *0x8(%r12)`.
--
-- The concrete call does three things at once — lower `%rsp` by a slot, STORE
-- the return address in it, and transfer control — and the abstract
-- `enter-call` mirrors the first (D086: a frame one slot down, reserving
-- nothing) while the ghost `fret` takes the third's residue. This lemma is the
-- data half; the pc is `CompiledCorr`'s business, so the target enters as `j`.
--
-- The written cell is BELOW every live frame's base, so nothing already
-- corresponded to it: the head window of the entered frame is vacuous (0
-- slots), and the caller's windows are untouched by a write under them. That is
-- the same separation `ret-write-in-frame` uses, read from the other side.
------------------------------------------------------------------------
-- THE CALL'S FRAME EFFECT, and ONLY that (plan 0.65 G2, 2026-08-16).
--
-- This used to be `sim-call`, which took a `SetsRoleMem` — it assumed the call
-- WRITES the return address to the reserved cell, which is x86-64's ABI and not
-- RISC-V's (`jalr` writes `ra` and touches no memory). What the two arches
-- share is the FRAME DESCENT: one slot, the entered frame reserving nothing.
--
-- The arch that also stores composes `corr-store-gap` on top — and the cell it
-- writes IS the post-state's gap cell, so the same lemma the body marker uses
-- covers it. The core cannot do that composition itself: `State` is abstract,
-- so only an arch can name the intermediate state.

------------------------------------------------------------------------
-- THE CALL'S FRAME EFFECT, and ONLY that (plan 0.65 G2, 2026-08-16).
--
-- This used to be `sim-call`, which took a `SetsRoleMem` — it assumed the call
-- WRITES the return address to the reserved cell, which is x86-64's ABI and not
-- RISC-V's (`jalr` writes `ra` and touches no memory). What the two arches
-- share is the FRAME DESCENT: one slot, the entered frame reserving nothing.
--
-- The arch that also stores composes `corr-store-gap` on top — and the cell it
-- writes IS the post-state's gap cell, so the same lemma the body marker uses
-- covers it. The core cannot do that composition itself: `State` is abstract,
-- so only an arch can name the intermediate state.
------------------------------------------------------------------------
sim-call-frame : {hv : HeapView} (jₐ : ℕ) (fs : FlatState) (s s' : State) → FlatCorr hv fs s
  → (lo' : ℕ) (lo'≤lo : lo' ≤ lo hv) (front-lo' : Floor hv lo')
  → lo' ≤ rreg s sp-reg ∸ slot-size
  -- ROOM FOR THE RETURN ADDRESS: the one slot the call spends. Same class as
  -- `StackRoom` (D087) and supplied the same way.
  → slot-size ≤ rreg s sp-reg
  → SetsRole s s' role-sp (rreg s sp-reg ∸ slot-size)
  → FlatCorr (descend-view hv lo' lo'≤lo front-lo')
             (record fs { falloc = enter-call (falloc fs)
                        ; fret   = suc (fpc fs) ∷ fret fs
                        -- THE LINK: the call writes it on every arch, and it is
                        -- what `RetAddrs`' head row reads until the callee's
                        -- marker spills it.
                        ; flink  = just (suc (fpc fs))
                        ; fpc    = jₐ })
             s'
sim-call-frame {hv} jₐ fs s s' corr lo' lo'≤lo front-lo' lo'≤sp-reg fits st = record
  { gp-eq = keep-gp corr st (λ _ ()) ; in1-eq = keep-in1 corr st (λ ())
  ; out-eq = keep-out corr st (λ ())
  ; clos-eq = keep-clos corr st (λ ())
  ; halt-eq = keep-halt corr st
  ; sp-eq = trans (at-role st) newbase
  ; frontier-eq = keep-heap-reg corr st (λ ())
  ; dom-fresh = dom-fresh corr ; dom-written = dom-written corr
  ; dom-sized = dom-sized corr
  ; heap-eq = λ hl im d → trans (cong (λ m → readMem m (haddr hv hl)) (keeps-mem st))
                             (heap-eq corr hl im d)
  ; head-eq = keep-head corr st (λ ())
  ; lo-le = subst (lo' ≤_) (sym (at-role st)) lo'≤sp-reg
  ; stack-eq = subst (lo' ≤_) newbase lo'≤sp-reg
             , (λ k ())
             , windows-reanchor (frame-base cf) (frame-base (shift-frame cf 1) + slots 0)
                 cf (frame-slots (falloc fs)) (saved-frames (falloc fs))
                 tail-floor
                 (windows-above (memory s) (memory s')
                    (stackMem (floc fs)) (stackMem (floc fs))
                    (frame-base cf) ((cf , frame-slots (falloc fs)) ∷ saved-frames (falloc fs))
                    (λ a le → cong (λ m → readMem m a) (keeps-mem st))
                    (λ _ _ _ → refl)
                    (windows-reanchor (lo hv) (frame-base cf) cf (frame-slots (falloc fs))
                       (saved-frames (falloc fs)) ≤-refl (stack-eq corr)))
  ; lim-eq = keep-lim corr st ; rdead-def = keep-dead corr st }
  where
    cf    = current-frame (falloc fs)
    newbase : rreg s sp-reg ∸ slot-size ≡ frame-base (shift-frame cf 1)
    newbase = trans (cong (_∸ slot-size) (sp-eq corr))
                    (trans (cong (frame-base cf ∸_) (sym (*-identityˡ slot-size)))
                    (trans (cong (λ w → frame-base cf ∸ 1 * w) (sym word-eq))
                           (sym (shift-base cf 1))))
    -- the tail's floor is the entered frame's window END, and that frame
    -- reserves NOTHING — so the floor is its own base, one slot under the
    -- caller's, which is the gap the return address occupies (D086)
    tail-floor : frame-base (shift-frame cf 1) + slots 0 ≤ frame-base cf
    tail-floor =
      ≤-trans (≤-reflexive (trans (+-identityʳ (frame-base (shift-frame cf 1))) (sym newbase)))
              (≤-trans (m∸n≤m (rreg s sp-reg) slot-size)
                       (≤-reflexive (sp-eq corr)))

------------------------------------------------------------------------
-- (plan 0.159 C3) A WORD PUSHED: the frame descends one slot, and the new frame's slot 0 holds the word. The
-- arch's push is a stack-pointer write (`mid`) and then the cell's (`s'`); the abstract one is `push-word`.
------------------------------------------------------------------------
sim-push-word : {hv : HeapView} (v : StoredValue FS) (fs : FlatState) (s mid s' : State) → FlatCorr hv fs s
  → (lo' : ℕ) (lo'≤lo : lo' ≤ lo hv) (front-lo' : Floor hv lo')
  → lo' ≤ rreg s sp-reg ∸ slot-size
  → slot-size ≤ rreg s sp-reg
  → SetsRole s mid role-sp (rreg s sp-reg ∸ slot-size)
  → SetsMem mid s' (rreg s sp-reg ∸ slot-size) (enc-sv hv v)
  → FlatCorr (descend-view hv lo' lo'≤lo front-lo') (push-word v fs) s'
sim-push-word {hv} v fs s mid s' corr lo' lo'≤lo front-lo' lo'≤a fits st sm = record
  { gp-eq = λ i re ok → trans (mem-regs sm (role-gp i)) (keep-gp corr st (λ _ ()) i re ok)
  ; in1-eq = λ ok → trans (mem-regs sm role-in1) (keep-in1 corr st (λ ()) ok)
  ; out-eq = λ ok → trans (mem-regs sm role-out) (keep-out corr st (λ ()) ok)
  ; clos-eq = λ on → trans (mem-regs sm role-clos) (keep-clos corr st (λ ()) on)
  ; halt-eq = trans (mem-halt sm) (keep-halt corr st)
  ; sp-eq = trans (mem-regs sm role-sp) (trans (at-role st) newbase)
  ; frontier-eq = trans (mem-regs sm role-heap) (keep-heap-reg corr st (λ ()))
  ; dom-fresh = dom-fresh corr ; dom-written = dom-written corr
  ; dom-sized = dom-sized corr
  ; heap-eq = λ hl im d → trans (below (haddr hv hl) (<-≤-trans (dom-below hv (dom-written corr hl d)) front≤a))
                             (heap-eq corr hl im d)
  ; head-eq = λ on e → trans (mem-regs sm role-hd) (keep-head corr st (λ ()) on e)
  ; lo-le = subst (lo' ≤_) (sym (trans (mem-regs sm role-sp) (at-role st))) lo'≤a
  ; stack-eq = subst (lo' ≤_) newbase lo'≤a
             , win
             , windows-above (memory s) (memory s') (stackMem (floc fs)) stk′
                 (frame-base nf + slots 1) ((cf , frame-slots (falloc fs)) ∷ saved-frames (falloc fs))
                 (λ a′ le → above a′ (<-≤-trans a<nf1 le))
                 (λ f′ le k → writeLoc-preserves-other (floc fs) (AtStack nf 0) (AtStack f′ k) v
                                (λ eq → <⇒≢ (<-≤-trans nf<nf1 le) (cong frame-base (atstack-frame-inj eq))))
                 (windows-reanchor (lo hv) (frame-base nf + slots 1) cf (frame-slots (falloc fs))
                    (saved-frames (falloc fs)) (≤-reflexive nf1≡cf) (stack-eq corr))
  ; lim-eq = λ e → trans (below heap-base (<-≤-trans (base-front hv) front≤a)) (lim-eq corr e)
  ; rdead-def = λ k im e → def-write (memory s) (memory s') a (enc-sv hv v) (at-addr sm)
                             (λ a′ ne → below′ a′ ne) k (rdead-def corr k im e) }
  where
    cf = current-frame (falloc fs)
    nf = shift-frame cf 1
    a  = rreg s sp-reg ∸ slot-size
    stk′ = stackMem (writeLocToStack (floc fs) nf 0 v)
    newbase : a ≡ frame-base nf
    newbase = trans (cong (_∸ slot-size) (sp-eq corr))
                    (trans (cong (frame-base cf ∸_) (sym (*-identityˡ slot-size)))
                    (trans (cong (λ w → frame-base cf ∸ 1 * w) (sym word-eq))
                           (sym (shift-base cf 1))))
    front≤a : hfront hv ≤ a
    front≤a = ≤-trans (fl-front front-lo') lo'≤a
    -- the cell written is the only one changed (the stack-pointer write keeps memory)
    below′ : ∀ a′ → ¬ (a′ ≡ a) → readMem (memory s') a′ ≡ readMem (memory s) a′
    below′ a′ ne = trans (off-addr sm a′ ne) (cong (λ m → readMem m a′) (keeps-mem st))
    below : ∀ a′ → a′ < a → readMem (memory s') a′ ≡ readMem (memory s) a′
    below a′ lt = below′ a′ (<⇒≢ lt)
    above : ∀ a′ → a < a′ → readMem (memory s') a′ ≡ readMem (memory s) a′
    above a′ lt = below′ a′ (λ eq → <⇒≢ lt (sym eq))
    nf1≡cf : frame-base nf + slots 1 ≡ frame-base cf
    nf1≡cf = trans (cong (_+ slots 1) (sym newbase))
               (trans (cong (a +_) (*-identityˡ slot-size))
                      (trans (m∸n+n≡m fits) (sp-eq corr)))
    a<nf1 : a < frame-base nf + slots 1
    a<nf1 = subst (a <_) (cong (_+ slots 1) newbase)
              (m<m+n a (*-monoˡ-< slot-size (s≤s (z≤n {0}))))
    nf<nf1 : frame-base nf < frame-base nf + slots 1
    nf<nf1 = subst (λ x → x < frame-base nf + slots 1) newbase a<nf1
    win : Window (amap hv) (memory s') stk′ nf 1
    win zero (s≤s z≤n) w ev =
      trans (cong (λ x → readMem (memory s') x) (trans (+-identityʳ (frame-base nf)) (sym newbase)))
            (trans (at-addr sm) (cong (λ w′ → just (enc-sv hv w′)) (just-inj (trans (sym (writeLoc-read-same-stack (floc fs) nf 0 v)) ev))))
      where just-inj : ∀ {x y : StoredValue FS} → just x ≡ just y → x ≡ y
            just-inj refl = refl

------------------------------------------------------------------------
-- DEALLOC-STACK, and the premise D085 DELETED.
-- (D084), the post-state's bound was `frame-slots ∸ n`, which a full-frame exit
-- made `0`, so this obligation was VACUOUS and the question never came up. With
-- the bound the restored frame's own `frame-slots`, the post genuinely has to
-- say something about the CALLER's window — which the one-frame `stack-eq`
-- could not supply, so it was an explicit `caller-window` PREMISE naming the
-- gap. Now `stack-eq` is scoped over the whole frame stack and the premise IS
-- the tail of the pre-state's evidence: `windows-leave`, a theorem. The
-- premise is deleted rather than left for call sites to supply.
--
-- The 4 tracked regs / halt / heap are untouched (dealloc changes neither
-- falloc's heap fields nor stackMem). Flag-parametric.
------------------------------------------------------------------------


-- (`sim-call` STOOD HERE and is DELETED, 2026-08-16. It took a `SetsRoleMem`,
-- i.e. it assumed the call WRITES the return address to the reserved cell —
-- x86-64's ABI, not RISC-V's. What the arches share is `sim-call-frame` above;
-- the arch that also stores composes `corr-store-gap`, and the cell it writes
-- IS the post-state's gap cell, so no new lemma was needed. x86-64's
-- `block-step-call` now does exactly that and is unchanged in strength.)

------------------------------------------------------------------------
-- Plan 0.65 G1c step 2: the post-state used to write `%rsp` TWICE, nested —
-- once for the `add` and once for the `ret`'s pop. As a claim about the state
-- AFTER the pair, that is one write of the final value, and the nesting
-- disappears with the literal.
sim-ret : {hv : HeapView} (b rpc : ℕ) (rest : List ℕ)
          (fs : FlatState) (s s' : State) → FlatCorr hv fs s
        → fret fs ≡ rpc ∷ rest
        → by-call (AllocState.marks (falloc fs)) ≡ true
        → b ≡ frame-slots (falloc fs)
        → rreg s sp-reg + slots b + slot-size
            ≡ frame-base (current-frame (leave-frame (falloc fs)))
        → SetsRole s s' role-sp (rreg s sp-reg + slots b + slot-size)
        → FlatCorr hv (do-ret b (fret fs) fs) s'
sim-ret {hv} b rpc rest fs s s' corr req ceq beq restores st rewrite ret-pass b fs rpc rest req ceq beq = record
  { gp-eq = keep-gp corr st (λ _ ()) ; in1-eq = keep-in1 corr st (λ ()) ; out-eq = keep-out corr st (λ ())
  ; clos-eq = keep-clos corr st (λ ()) ; halt-eq = keep-halt corr st ; sp-eq = trans (at-role st) restores ; frontier-eq = keep-heap-reg corr st (λ ())
  -- `%rsp` only RISES, so the high-water mark stays below it and the freed
  -- cells keep their contents — the dead memory the mark exists to remember.
  ; lo-le = subst (lo hv ≤_) (sym (at-role st))
              (≤-trans (lo-le corr)
                (≤-trans (m≤m+n (rreg s sp-reg) (slots b))
                         (m≤m+n (rreg s sp-reg + slots b) slot-size)))
  ; dom-fresh = λ {hl} d → subst (λ m → ref-id (heap-ref hl) < m)
                                 (sym (leave-frame-heap-ref (falloc fs))) (dom-fresh corr d)
  ; dom-written = dom-written corr
  ; dom-sized = λ hl lt → dom-sized corr hl
                  (subst (λ szs → heap-offset hl < szs (ref-id (heap-ref hl)))
                         (leave-frame-block-size (falloc fs)) lt)
  ; heap-eq = keep-heap corr st ; head-eq = keep-head corr st (λ ())
  -- drop the callee's frame and the caller's window is what is left
  ; stack-eq = subst (λ m → StackWindows (amap hv) m (stackMem (floc fs)) (lo hv)
                                          (frames-of (leave-frame (falloc fs))))
                     (sym (keeps-mem st)) (windows-leave (falloc fs) (lo hv) (stack-eq corr))
  ; lim-eq = keep-lim corr st ; rdead-def = keep-dead corr st }

------------------------------------------------------------------------
-- FRAME PUSH / POP: the `%rbp` frame model is a FOSSIL — `sim-push-frame`
-- and `sim-pop-frame` were deleted 2026-08-04 together with their
-- block-steps. The live model is frameless and `%rsp`-relative; Plan 0.63's
-- closure frames ride on `sim-alloc-stack`/`sim-dealloc-stack` above.
------------------------------------------------------------------------

------------------------------------------------------------------------
-- SAVE CLOSURE REG: `instr-save-closure-reg` ↔ `mov r12, rdi`.
--
-- This USED to be "the correspondence is unchanged" — `%r12` was untracked and
-- the abstract side was the identity. Both halves moved: D092 made the flat
-- machine write `fclosure`, and D097 made `FlatCorr` track `%r12`. So the step
-- now has real content, and it is exactly the same equation twice: what `%rdi`
-- holds is what `Input1` holds, before and after the pair of copies.
------------------------------------------------------------------------
sim-save-closure-reg : {hv : HeapView} (fs : FlatState) (s s' : State) → FlatCorr hv fs s
  → reg-ok (regs (floc fs)) Input1 ≡ true
  → SetsRole s s' role-clos (rreg s in1-reg)
  → FlatCorr hv (flat-exec-instr instr-save-closure-reg [] fs) s'
sim-save-closure-reg {hv} fs s s' corr ok st = subst (λ b → FlatCorr hv (save-closure-at b fs) s') (sym ok) (record
  { gp-eq = keep-gp corr st (λ _ ()) ; in1-eq = keep-in1 corr st (λ ()) ; out-eq = keep-out corr st (λ ())
  ; clos-eq = (λ _ → trans (at-role st) (in1-eq corr ok)) ; halt-eq = keep-halt corr st ; sp-eq = keep-sp corr st (λ ()) ; frontier-eq = keep-heap-reg corr st (λ ()) ; dom-fresh = dom-fresh corr ; dom-written = dom-written corr ; dom-sized = dom-sized corr ; heap-eq = keep-heap corr st ; head-eq = keep-head corr st (λ ()) ; lo-le = keep-lo-le corr st (λ ()) ; stack-eq = keep-stack corr st ; lim-eq = keep-lim corr st ; rdead-def = keep-dead corr st })


------------------------------------------------------------------------
-- HEAP ALLOCATION: `instr-alloc-heap n` ↔ `mov rax, r15 ; add r15, n*8`.
--
-- THE step the carried view exists for. The abstract allocator hands out block
-- `st = next-heap-ref` — an ID carrying NO address; the concrete bump allocator
-- puts that block at the current frontier `%r15`. So the post-state correspondence
-- is at the EXTENDED view: the fresh block's cells map to `hfront + 8·offset`, the
-- frontier moves to `hfront + 8·n`, and every previously-mapped cell KEEPS its
-- address (its ref-id is below `st`, by `dom-fresh`) — a genuine memory-injection
-- EXTENSION, not a re-choice.
------------------------------------------------------------------------

-- The extended address map, aux-style on the ref decision so downstream proofs
-- reduce it by feeding the `Dec` (a `with` would not reduce under the callers).
ext-addr-aux : (hv : HeapView) (hl : HeapLocation) (st : ℕ)
             → Dec (ref-id (heap-ref hl) ≡ st) → ℕ
ext-addr-aux hv hl st (yes _) = hfront hv + slot-to-disp (heap-offset hl)
ext-addr-aux hv hl st (no  _) = haddr hv hl

ext-addr : (hv : HeapView) (st : ℕ) → HeapLocation → ℕ
ext-addr hv st hl = ext-addr-aux hv hl st (ref-id (heap-ref hl) ≟ st)

-- The extended domain: the old cells, plus the fresh block's `n` in-bounds slots.
data ExtDom (hv : HeapView) (st n : ℕ) (hl : HeapLocation) : Set where
  ext-old   : HDom hv hl → ExtDom hv st n hl
  ext-fresh : ref-id (heap-ref hl) ≡ st → heap-offset hl < n → ExtDom hv st n hl

-- Below the fresh ref the map is UNCHANGED — this is what makes it an extension.
ext-addr-old : ∀ (hv : HeapView) (st : ℕ) (hl : HeapLocation)
             → ref-id (heap-ref hl) < st → ext-addr hv st hl ≡ haddr hv hl
ext-addr-old hv st hl lt = go (ref-id (heap-ref hl) ≟ st)
  where go : ∀ (d : Dec (ref-id (heap-ref hl) ≡ st)) → ext-addr-aux hv hl st d ≡ haddr hv hl
        go (yes p) = ⊥-elim (<-irrefl p lt)
        go (no  _) = refl

-- … and AT the fresh ref it is the frontier-relative layout.
ext-addr-fresh : ∀ (hv : HeapView) (st : ℕ) (hl : HeapLocation) → ref-id (heap-ref hl) ≡ st
               → ext-addr hv st hl ≡ hfront hv + slot-to-disp (heap-offset hl)
ext-addr-fresh hv st hl req = go (ref-id (heap-ref hl) ≟ st)
  where go : ∀ (d : Dec (ref-id (heap-ref hl) ≡ st))
           → ext-addr-aux hv hl st d ≡ hfront hv + slot-to-disp (heap-offset hl)
        go (yes _) = refl
        go (no  p) = ⊥-elim (p req)

-- The fresh block's BASE sits exactly at the frontier — the equation `out-eq`
-- rides at the allocation step.
ext-addr-base : ∀ (hv : HeapView) (st : ℕ)
              → ext-addr hv st (heap-loc (mkHeapRef st) 0) ≡ hfront hv
ext-addr-base hv st =
  trans (ext-addr-fresh hv st (heap-loc (mkHeapRef st) 0) refl) (+-comm (hfront hv) 0)

-- m + k is never < m — the frontier-ordering fact the extension laws lean on.
+-not-< : ∀ (m k : ℕ) → m + k < m → ⊥
+-not-< m k lt = <-irrefl refl (≤-<-trans (m≤m+n m k) lt)

ext-suc-aux : ∀ (hv : HeapView) (st : ℕ) (r : HeapRef) (o : ℕ)
              (d : Dec (ref-id r ≡ st))
            → ext-addr-aux hv (heap-loc r (suc o)) st d
              ≡ ext-addr-aux hv (heap-loc r o) st d + slot-size
ext-suc-aux hv st r o (yes _) =
  trans (cong (hfront hv +_) (+-comm slot-size (o * slot-size)))
        (sym (+-assoc (hfront hv) (o * slot-size) slot-size))
ext-suc-aux hv st r o (no  _) = haddr-suc hv (heap-loc r o)

ext-suc : ∀ (hv : HeapView) (st : ℕ) (hl : HeapLocation)
        → ext-addr hv st (sucHL hl) ≡ ext-addr hv st hl + slot-size
ext-suc hv st (heap-loc r o) = ext-suc-aux hv st r o (ref-id r ≟ st)

-- THE EXTENDED VIEW. `fresh` (every mapped cell's ref-id is below the fresh ref —
-- FlatCorr's `dom-fresh`) is what keeps the extension injective: old cells stay
-- put BELOW the frontier, the new block starts AT it.
-- `room`: the `n` words the bump claims stay below the new view's floor `lo'`.
-- This is the HEAP EXHAUSTION premise (`heap-room`), and it is what makes the
-- extended view a legal one (`front-lo`). The floor is the caller's choice:
-- `sim-alloc-heap` raises it to the current `%rsp` (plan 0.123 A.4 step 4 —
-- with `heap-eq` on written cells only, nothing below `%rsp` needs to be
-- unmapped any more, so the heap may grow up to the stack pointer itself).
extend-view : (hv : HeapView) (st n : ℕ)
            → (∀ {hl : HeapLocation} → HDom hv hl → ref-id (heap-ref hl) < st)
            → {lo' : ℕ} → Fresh hv n lo'
            → HeapView
extend-view hv st n fresh {lo'} rm = record
  { haddr     = ext-addr hv st
  -- D096: an allocation extends the HEAP map; the code map is a property of
  -- the PROGRAM, so it rides through untouched.
  ; caddr     = caddr hv
  ; HDom      = ExtDom hv st n
  ; hfront    = hfront hv + slots n
  ; haddr-suc = ext-suc hv st
  ; haddr-inj = inj
  ; dom-below = below
  ; lo        = lo'
  ; front-lo  = fr-room rm
  ; front-pos = <-≤-trans (front-pos hv) (m≤m+n (hfront hv) (slots n))
  ; dom-pos   = pos
  -- D472: the record is an old block (ref 0, below the fresh ref)
  ; rec-dom   = λ k lt → ext-old (rec-dom hv k lt)
  ; rec-addr  = trans (ext-addr-old hv st (heap-loc (mkHeapRef 0) 1) (fresh (rec-dom hv 1 (s≤s (s≤s z≤n))))) (rec-addr hv)
  ; hlim       = hlim hv
  ; hstarted   = hstarted hv
  ; dom-above  = above
  ; base-front = <-≤-trans (base-front hv) (m≤m+n (hfront hv) (slots n))
  ; front-slotted = slotted-+ n (front-slotted hv)
  ; dom-slotted   = slot
  }
  where
    slot : ∀ {hl : HeapLocation} → ExtDom hv st n hl → Slotted (ext-addr hv st hl)
    slot {hl} (ext-old d) = subst Slotted (sym (ext-addr-old hv st hl (fresh d))) (dom-slotted hv d)
    slot {hl} (ext-fresh req _) =
      subst Slotted (sym (ext-addr-fresh hv st hl req)) (slotted-+ (heap-offset hl) (front-slotted hv))
    above : ∀ {hl : HeapLocation} → ExtDom hv st n hl → heap-base < ext-addr hv st hl
    above {hl} (ext-old d) =
      subst (heap-base <_) (sym (ext-addr-old hv st hl (fresh d))) (dom-above hv d)
    above {hl} (ext-fresh req _) =
      subst (heap-base <_) (sym (ext-addr-fresh hv st hl req))
            (<-≤-trans (base-front hv) (m≤m+n (hfront hv) (slot-to-disp (heap-offset hl))))
    pos : ∀ {hl : HeapLocation} → ExtDom hv st n hl → 0 < ext-addr hv st hl
    pos {hl} (ext-old d) =
      subst (0 <_) (sym (ext-addr-old hv st hl (fresh d))) (dom-pos hv d)
    pos {hl} (ext-fresh req _) =
      subst (0 <_) (sym (ext-addr-fresh hv st hl req))
            (<-≤-trans (front-pos hv) (m≤m+n (hfront hv) (slot-to-disp (heap-offset hl))))
    below : ∀ {hl : HeapLocation} → ExtDom hv st n hl → ext-addr hv st hl < hfront hv + slots n
    below {hl} (ext-old d) =
      subst (_< hfront hv + slots n) (sym (ext-addr-old hv st hl (fresh d)))
            (<-≤-trans (dom-below hv d) (m≤m+n (hfront hv) (slots n)))
    below {hl} (ext-fresh req o<n) =
      subst (_< hfront hv + slots n) (sym (ext-addr-fresh hv st hl req))
            (+-monoʳ-< (hfront hv) (*-monoˡ-< slot-size o<n))
    -- old ↔ fresh can never collide: the old address is BELOW the frontier, the
    -- fresh one is at-or-above it.
    cross : ∀ (a b : HeapLocation) → HDom hv a → ref-id (heap-ref b) ≡ st
          → ext-addr hv st a ≡ ext-addr hv st b → ⊥
    cross a b da rb eq =
      +-not-< (hfront hv) (slot-to-disp (heap-offset b))
        (subst (_< hfront hv)
               (trans (sym (ext-addr-old hv st a (fresh da))) (trans eq (ext-addr-fresh hv st b rb)))
               (dom-below hv da))
    inj : ∀ {a b : HeapLocation} → ExtDom hv st n a → ExtDom hv st n b
        → ext-addr hv st a ≡ ext-addr hv st b → a ≡ b
    inj {a} {b} (ext-old da) (ext-old db) eq =
      haddr-inj hv da db
        (trans (sym (ext-addr-old hv st a (fresh da)))
               (trans eq (ext-addr-old hv st b (fresh db))))
    inj {a} {b} (ext-old da)        (ext-fresh rb _) eq = ⊥-elim (cross a b da rb eq)
    inj {a} {b} (ext-fresh ra _)    (ext-old db)     eq = ⊥-elim (cross b a db ra (sym eq))
    inj {heap-loc ra oa} {heap-loc rb ob} (ext-fresh ra≡ _) (ext-fresh rb≡ _) eq =
      cong₂ heap-loc (cong mkHeapRef (trans ra≡ (sym rb≡))) off-eq
      where
        addr-eq : hfront hv + slot-to-disp oa ≡ hfront hv + slot-to-disp ob
        addr-eq = trans (sym (ext-addr-fresh hv st (heap-loc ra oa) ra≡))
                        (trans eq (ext-addr-fresh hv st (heap-loc rb ob) rb≡))
        off-eq : oa ≡ ob
        off-eq = *-cancelʳ-≡ oa ob slot-size
                   (+-cancelˡ-≡ (hfront hv) (slot-to-disp oa) (slot-to-disp ob) addr-eq)

-- "NO FORWARD POINTERS" (`sv-below`, from `Once.CCC.Machine.FlatStoreWF`): a
-- stored value never references a block the abstract allocator has not handed
-- out yet. This is the store-WF side-condition the extension needs — the only
-- values whose ENCODING an extension could move are pointers into the fresh
-- ref, and a well-formed flat state has none (`FlatStoreWF.flat-wf-step`).

-- Encoding stability across the extension, for every value that is below the
-- fresh ref: the extension only ADDS addresses.
enc-ext : ∀ (hv : HeapView) (st n : ℕ)
            (pf : ∀ {hl : HeapLocation} → HDom hv hl → ref-id (heap-ref hl) < st)
            {lo' : ℕ} (rm : Fresh hv n lo')
            (v : StoredValue FS) → sv-below st v
        → enc-sv (extend-view hv st n pf rm) v ≡ enc-sv hv v
enc-ext hv st n pf rm (SV-Ptr (AtDynamic hl)) lt = ext-addr-old hv st hl lt
enc-ext hv st n pf rm (SV-Ptr (AtStack _ _))  _  = refl
enc-ext hv st n pf rm (SV-Tag _)              _  = refl
enc-ext hv st n pf rm (SV-Lit fits-int v)     _  = refl
enc-ext hv st n pf rm (SV-Lit fits-float v)   _  = refl
enc-ext hv st n pf rm (SV-Code _)             _  = refl

enc-ext-maybe : ∀ (hv : HeapView) (st n : ℕ)
                  (pf : ∀ {hl : HeapLocation} → HDom hv hl → ref-id (heap-ref hl) < st)
                  {lo' : ℕ} (rm : Fresh hv n lo')
                  (mv : Maybe (StoredValue FS)) → svm-below st mv
              → enc-maybe (extend-view hv st n pf rm) mv ≡ enc-maybe hv mv
enc-ext-maybe hv st n pf rm (just v) wf = cong just (enc-ext hv st n pf rm v wf)
enc-ext-maybe hv st n pf rm nothing  _  = refl

-- …and every window survives the extension, for the same reason: the only
-- values whose encoding could move are pointers into the fresh ref, and a
-- well-formed state has none ANYWHERE — the store-WF invariant is already
-- quantified over all frames (`FlatWF.wf-stack`), so this needs no new fact.
windows-enc-ext : ∀ (hv : HeapView) (st n : ℕ)
                    (pf : ∀ {hl : HeapLocation} → HDom hv hl → ref-id (heap-ref hl) < st)
                    {lo' : ℕ} (rm : Fresh hv n lo')
                    (mem : Memory) (stk : StackMem FS) (fl : ℕ) (fr : List (Frame × ℕ))
                → (∀ (f : Frame) (k : Slot) → svm-below st (stk f k))
                → StackWindows (amap hv) mem stk fl fr
                → StackWindows (amap (extend-view hv st n pf rm)) mem stk fl fr
windows-enc-ext hv st n pf rm mem stk fl []             wf w = tt
windows-enc-ext hv st n pf rm mem stk fl ((f , b) ∷ fr) wf (bd , win , rest) =
  bd
  , (λ k k<b v ev → trans (win k k<b v ev)
                          (cong just (sym (enc-ext hv st n pf rm v
                                             (subst (svm-below st) ev (wf f k))))))
  , windows-enc-ext hv st n pf rm mem stk (frame-base f + slots b) fr wf rest


-- THE ALLOCATION STEP. The abstract `instr-alloc-heap n` writes a fresh
-- `SV-Ptr (AtDynamic (block st))` to Output and bumps the block counter; the x86
-- `mov rax, r15 ; add r15, n*8` writes the frontier to rax and bumps it. The post
-- correspondence is at the EXTENDED view, where the fresh block sits exactly at
-- the old frontier — so `out-eq` is `frontier-eq` transported by `ext-addr-base`.
-- The store-WF premises are what make the extension INVISIBLE to everything else
-- (no live value referenced the not-yet-allocated ref).
-- (plan 0.159) a register the allocation leaves valid: its destination (the fresh block's base, the old
-- frontier), or a general register other than it (untouched, its value's encoding at the extended view)
private
  alloc-reg-by : ∀ {hv : HeapView} d n (fs : FlatState) (s s' : State) (corr : FlatCorr hv fs s) (rm : Fresh hv n (rreg s sp-reg))
    → (∀ i → sv-below (next-heap-ref (falloc fs)) (readReg (regs (floc fs)) (Gp i)))
    → Sets2Roles s s' (role-of d) role-heap (rreg s heap-reg) (rreg s heap-reg + slots n)
    → ∀ r → (∀ i → r ≡ Gp i → Realised (role-gp i))
    → reg-ok (writeReg (dropScratch d (regs (floc fs))) d (SV-Ptr (AtDynamic (heap-loc (mkHeapRef (next-heap-ref (falloc fs))) 0)))) r ≡ true
    → (r ≡ d) ⊎ Σ ℕ (λ i → (r ≡ Gp i) × ¬ (Gp i ≡ d))
    → rreg s' (reg-of (role-of r))
      ≡ enc-sv (extend-view hv (next-heap-ref (falloc fs)) n (dom-fresh corr) rm)
               (readReg (writeReg (dropScratch d (regs (floc fs))) d (SV-Ptr (AtDynamic (heap-loc (mkHeapRef (next-heap-ref (falloc fs))) 0)))) r)
  alloc-reg-by {hv} d n fs s s' corr rm wfgp s2 .d re ok (inj₁ refl) =
    trans (at-role₁ s2)
      (trans (frontier-eq corr)
        (sym (trans (cong (enc-sv (extend-view hv (next-heap-ref (falloc fs)) n (dom-fresh corr) rm))
                          (After.a-read (after-alloc d (SV-Ptr (AtDynamic (heap-loc (mkHeapRef (next-heap-ref (falloc fs))) 0))) (regs (floc fs)))))
                    (ext-addr-base hv (next-heap-ref (falloc fs))))))
  alloc-reg-by {hv} d n fs s s' corr rm wfgp s2 .(Gp i) re ok (inj₂ (i , refl , ne)) =
    let A = after-alloc d (SV-Ptr (AtDynamic (heap-loc (mkHeapRef (next-heap-ref (falloc fs))) 0))) (regs (floc fs)) in
    trans (off-roles s2 (role-gp i) {re i refl} (λ e → ne (sym (role-of-gp d i (sym e)))) (λ ()))
      (trans (gp-eq corr i (re i refl) (trans (sym (After.a-gpok A i ne)) ok))
        (sym (trans (cong (enc-sv (extend-view hv (next-heap-ref (falloc fs)) n (dom-fresh corr) rm)) (After.a-gp A i ne))
                    (enc-ext hv (next-heap-ref (falloc fs)) n (dom-fresh corr) rm (readReg (regs (floc fs)) (Gp i)) (wfgp i)))))

alloc-reg : ∀ {hv : HeapView} d n (fs : FlatState) (s s' : State) (corr : FlatCorr hv fs s) (rm : Fresh hv n (rreg s sp-reg))
  → (∀ i → sv-below (next-heap-ref (falloc fs)) (readReg (regs (floc fs)) (Gp i)))
  → Sets2Roles s s' (role-of d) role-heap (rreg s heap-reg) (rreg s heap-reg + slots n)
  → ∀ r → (∀ i → r ≡ Gp i → Realised (role-gp i))
  → reg-ok (writeReg (dropScratch d (regs (floc fs))) d (SV-Ptr (AtDynamic (heap-loc (mkHeapRef (next-heap-ref (falloc fs))) 0)))) r ≡ true
  → rreg s' (reg-of (role-of r))
    ≡ enc-sv (extend-view hv (next-heap-ref (falloc fs)) n (dom-fresh corr) rm)
             (readReg (writeReg (dropScratch d (regs (floc fs))) d (SV-Ptr (AtDynamic (heap-loc (mkHeapRef (next-heap-ref (falloc fs))) 0)))) r)
alloc-reg d n fs s s' corr rm wfgp s2 r re ok =
  alloc-reg-by d n fs s s' corr rm wfgp s2 r re ok
    (after-valid (after-alloc d (SV-Ptr (AtDynamic (heap-loc (mkHeapRef (next-heap-ref (falloc fs))) 0))) (regs (floc fs))) r ok)

sim-alloc-heap : ∀ {hv : HeapView} (d : AbstractReg) (n : ℕ)
                 (fs : FlatState) (s s' : State) (corr : FlatCorr hv fs s)
  → sv-below (next-heap-ref (falloc fs)) (readReg (regs (floc fs)) Input1)
  -- …and the CLOSURE REGISTER (D097): it is a `FlatState` field rather than a
  -- register, so `FlatWF` does not cover it — the run invariant supplies this
  -- one, exactly as it supplies the one above.
  → sv-below (next-heap-ref (falloc fs)) (fclosure fs)
  -- …and the register file (D530), as `FlatWF.wf-regs` has it
  → (∀ i → sv-below (next-heap-ref (falloc fs)) (readReg (regs (floc fs)) (Gp i)))
  → (∀ hl → HDom hv hl → svm-below (next-heap-ref (falloc fs)) (heapMem (floc fs) hl))
  -- Plan 0.63 (D085): over EVERY frame, not just the current one — which is
  -- the form `FlatWF.wf-stack` already has, so the call sites got shorter.
  → (∀ (f : Frame) (k : Slot) → svm-below (next-heap-ref (falloc fs)) (stackMem (floc fs) f k))
  → (∀ hl → ref-id (heap-ref hl) ≡ next-heap-ref (falloc fs) → heapMem (floc fs) hl ≡ nothing)
  -- ROOM (plan 0.54 rung D; plan 0.123 A.4 step 4): the bump does not run the
  -- heap up into the stack. Measured against the CURRENT `%rsp`: a region the
  -- stack has visited may keep its contents, and that is harmless now that
  -- `heap-eq` claims only written cells. This is HEAP EXHAUSTION. The extended
  -- view's floor `lo` rises to `%rsp` with it.
  → (rm : Fresh hv n (rreg s sp-reg))
  -- the two-instruction block writes the destination `d` (the block's base; plan 0.159: any register, the
  -- other scratch ones dropped) and then the frontier; `Sets2Roles` is what says the OTHER roles survive both.
  → Sets2Roles s s' (role-of d) role-heap
               (rreg s heap-reg)
               (rreg s heap-reg + slots n)
  → FlatCorr (extend-view hv (next-heap-ref (falloc fs)) n (dom-fresh corr) rm)
             (straight-go (instr-alloc-heap d n) fs) s'
sim-alloc-heap {hv} d n fs s s' corr wf1 wfcl wfgp wf-heap wf-stack fresh-abs rm s2 = record
  { gp-eq   = λ i re ok → alloc-reg d n fs s s' corr rm wfgp s2 (Gp i) (λ j e → subst (λ q → Realised (role-of q)) e re) ok
  ; in1-eq  = λ ok → alloc-reg d n fs s s' corr rm wfgp s2 Input1 (λ i ()) ok
  ; out-eq  = λ ok → alloc-reg d n fs s s' corr rm wfgp s2 Output (λ i ()) ok
  ; clos-eq  = λ on → trans (trans (off-roles s2 role-clos {on} (clos≢role d) (λ ())) (clos-eq corr on)) (sym (enc-ext hv st n dfr rm (fclosure fs) wfcl))
  ; halt-eq = trans (keeps-halt₂ s2) (halt-eq corr)
  ; sp-eq  = trans (off-roles s2 role-sp (sp≢role d) (λ ())) (sp-eq corr)
  ; frontier-eq  = trans (at-role₂ s2) (cong (_+ slots n) (frontier-eq corr))
  ; dom-fresh = df
  -- the bump writes no heap cell, so anything written was covered BEFORE and
  -- enters the extended domain as an old cell
  ; dom-written = λ hl eq → ext-old (dom-written corr hl eq)
  ; dom-sized = ds
  ; heap-eq = hp
  ; head-eq = λ on {v} e → trans (trans (off-roles s2 role-hd {on} (hd≢role d) (λ ())) (head-eq corr on e))
                                 (sym (enc-ext hv st n dfr rm v (subst (svm-below st) e (wf-heap hd-cell (dom-written corr hd-cell e)))))
  -- %rsp is untouched by the bump, and the new floor IS %rsp; the windows are
  -- re-anchored there (`%rsp` is the current frame's base, `sp-eq`).
  ; lo-le = ≤-reflexive (sym (off-roles s2 role-sp (sp≢role d) (λ ())))
  ; stack-eq = subst (λ m → StackWindows (amap (extend-view hv st n dfr rm)) m
                                          (stackMem (floc fs)) (rreg s sp-reg) (frames-of (falloc fs)))
                     (sym (keeps-mem₂ s2))
                     (windows-reanchor (lo hv) (rreg s sp-reg) (current-frame (falloc fs))
                        (frame-slots (falloc fs)) (saved-frames (falloc fs)) (≤-reflexive (sp-eq corr))
                        (windows-enc-ext hv st n dfr rm (memory s) (stackMem (floc fs))
                           (lo hv) (frames-of (falloc fs)) wf-stack (stack-eq corr)))
  ; lim-eq = λ e → trans (cong (λ m → readMem m heap-base) (keeps-mem₂ s2)) (lim-eq corr e)
  ; rdead-def = λ k im e → subst (λ m → RecDef m k) (sym (keeps-mem₂ s2)) (rdead-def corr k im e)
  }
  where
    st  = next-heap-ref (falloc fs)
    dfr = dom-fresh corr
    -- IN-BOUNDS COVERAGE across the allocation: the fresh block's `n` cells are
    -- exactly what `block-size` now records for it (`size-with`), and they are
    -- exactly what `extend-view` put in the domain (`ext-fresh`); older blocks
    -- keep their sizes and ride `ext-old`. J-style on the ref decision so
    -- `size-with` reduces.
    ds : ∀ (hl : HeapLocation)
       → heap-offset hl < size-with n st (block-size (falloc fs)) (ref-id (heap-ref hl))
       → ExtDom hv st n hl
    ds hl lt = go (ref-id (heap-ref hl) ≟ st) lt
      where go : ∀ (d : Dec (ref-id (heap-ref hl) ≡ st))
               → heap-offset hl < size-with-aux n {ref-id (heap-ref hl)} {st}
                                    (block-size (falloc fs)) d
               → ExtDom hv st n hl
            go (yes req) o<n = ext-fresh req o<n
            go (no  _)   o<b = ext-old (dom-sized corr hl o<b)
    hv' = extend-view hv st n dfr rm
    df : ∀ {hl : HeapLocation} → ExtDom hv st n hl → ref-id (heap-ref hl) < suc st
    df (ext-old d)       = m<n⇒m<1+n (dfr d)
    df (ext-fresh req _) = subst (_< suc st) (sym req) ≤-refl
    -- the bump touches no memory and writes no heap cell, so the extended heap
    -- agreement is the old one carried across `keeps-mem₂`. Only WRITTEN cells
    -- are claimed (plan 0.123 A.4 step 4), and a written cell is an OLD one: the
    -- fresh block is unwritten (`fresh-abs`), so it owes nothing — no concrete
    -- freshness, no virgin region.
    hp : ∀ (hl : HeapLocation) → InMem hl → {v : StoredValue FS} → heapMem (floc fs) hl ≡ just v
       → readMem (memory s') (ext-addr hv st hl) ≡ just (enc-sv hv' v)
    hp hl im {v} eq =
      trans (cong (λ m → readMem m (ext-addr hv st hl)) (keeps-mem₂ s2))
      (trans (cong (readMem (memory s)) (ext-addr-old hv st hl (dfr dw)))
            (trans (heap-eq corr hl im eq)
                   (sym (enc-ext-maybe hv st n dfr rm (just v) (subst (svm-below st) eq (wf-heap hl dw))))))
      where dw = dom-written corr hl eq

-- Load through a STACK pointer (plan 0.61): `Input1` holds `SV-Ptr (AtStack f k)`
-- and the slot holds `w`. Structurally identical to `sim-load-indirect`; only the
-- residence differs, and it is only expressible at all because a stack pointer
-- now denotes `slot-addr f k` instead of the old placeholder `0`.

-- Second cell through a STACK pointer: `sucLoc (AtStack f k) = AtStack f (suc k)`,
-- so this is `sim-load-indirect-stack` one slot along.

-- STORE through a stack pointer: `writeLoc … (AtStack f k)` IS the plain stack
-- write (the cross-region guard only concerns the heap branch), so this reuses
-- the same read-back/disjointness machinery as `sim-store-at-slot` — the only
-- difference is that the address comes from `Input1` rather than the instruction.

-- …and the SECOND cell. `sucLoc (AtStack cf k) = AtStack cf (suc k)` reduces, so
-- this is literally the same proof at slot `suc k` — `store-slot-stack-eq` is
-- generic in the written slot, and the pair's second slot belongs to the same
-- frame the prologue reserved (`stack-ptr-current-suc`).

-- …AND THE WHOLE CORRESPONDENCE SURVIVES THAT STORE (plan 0.65 G2, 2026-08-16).
-- The record-level form of `windows-store-gap`, which is what riscv64's body
-- marker consumes: it spills `ra` onto the gap cell and changes NOTHING else,
-- so every register field rides across and the three memory fields each get the
-- same miss — the gap cell is at or above the current frame's base, hence above
-- the high-water mark, hence above the whole heap and the virgin region.
-- A WRITE THE CORRESPONDENCE CANNOT SEE (plan 0.65 G2, 2026-08-16): every ROLE
-- register keeps its value, memory and the halt flag are untouched, and the pc
-- is not a `FlatCorr` field. riscv64's return needs it — its `ld ra, 8b(sp)`
-- writes the LINK register, which is nobody's role, and x86-64 has no such
-- instruction because its `ret` pops straight into the pc.
corr-regs-agree : ∀ {hv : HeapView} (fs : FlatState) (s s' : State)
                → FlatCorr hv fs s
                → (∀ (ρ : Role) → rreg s' (reg-of ρ) ≡ rreg s (reg-of ρ))
                → memory s' ≡ memory s → xhalted s' ≡ xhalted s
                → FlatCorr hv fs s'
corr-regs-agree {hv} fs s s' corr rr mm hh = record
  { in1-eq = λ ok → trans (rr role-in1) (in1-eq corr ok)
  ; gp-eq = λ i re ok → trans (rr (role-gp i)) (gp-eq corr i re ok)
  ; out-eq = λ ok → trans (rr role-out) (out-eq corr ok)
  ; clos-eq = λ on → trans (rr role-clos) (clos-eq corr on)
  ; halt-eq = trans hh (halt-eq corr)
  ; sp-eq = trans (rr role-sp) (sp-eq corr)
  ; frontier-eq = trans (rr role-heap) (frontier-eq corr)
  ; dom-fresh = dom-fresh corr ; dom-written = dom-written corr
  ; dom-sized = dom-sized corr
  ; heap-eq = λ hl im d → trans (cong (λ m → readMem m (haddr hv hl)) mm) (heap-eq corr hl im d)
  ; head-eq = λ on e → trans (rr role-hd) (head-eq corr on e)
  ; lo-le = subst (lo hv ≤_) (sym (rr role-sp)) (lo-le corr)
  ; stack-eq = subst (λ m → StackWindows (amap hv) m (stackMem (floc fs))
                                         (lo hv) (frames-of (falloc fs)))
                     (sym mm) (stack-eq corr)
  ; lim-eq = λ e → trans (cong (λ m → readMem m heap-base) mm) (lim-eq corr e)
  ; rdead-def = λ k im e → subst (λ m → RecDef m k) (sym mm) (rdead-def corr k im e) }

corr-store-gap : ∀ {hv : HeapView} (fs : FlatState) (s s' : State) (v : Word)
               → FlatCorr hv fs s
               → (∀ (r : Reg) → rreg s' r ≡ rreg s r)
               → xhalted s' ≡ xhalted s
               → memory s' ≡ writeMem (memory s)
                              (frame-base (current-frame (falloc fs))
                               + slots (frame-slots (falloc fs))) v
               → GapNext (frame-base (current-frame (falloc fs))
                          + slots (frame-slots (falloc fs))) (saved-frames (falloc fs))
               → FlatCorr hv fs s'
corr-store-gap {hv} fs s s' v corr rr hh mm gn = record
  { in1-eq = λ ok → trans (rr in1-reg) (in1-eq corr ok)
  ; gp-eq = λ i re ok → trans (rr (reg-of (role-gp i))) (gp-eq corr i re ok)
  ; out-eq = λ ok → trans (rr out-reg) (out-eq corr ok)
  ; clos-eq = λ on → trans (rr clos-reg) (clos-eq corr on)
  ; halt-eq = trans hh (halt-eq corr)
  ; sp-eq = trans (rr sp-reg) (sp-eq corr)
  ; frontier-eq = trans (rr heap-reg) (frontier-eq corr)
  ; dom-fresh = dom-fresh corr ; dom-written = dom-written corr
  ; dom-sized = dom-sized corr
  ; head-eq = λ on e → trans (rr hd-reg) (head-eq corr on e)
  ; heap-eq = λ hl im d → trans (cong (λ m → readMem m (haddr hv hl)) mm)
                       (trans (read-write-miss (memory s) a v (haddr hv hl)
                                (<⇒≢ (<-≤-trans (dom-below hv (dom-written corr hl d)) front≤a)))
                              (heap-eq corr hl im d))
  ; lo-le = subst (lo hv ≤_) (sym (rr sp-reg)) (lo-le corr)
  ; stack-eq = subst (λ m → StackWindows (amap hv) m (stackMem (floc fs))
                                         (lo hv) (frames-of (falloc fs)))
                     (sym mm)
                     (windows-store-gap (memory s) (stackMem (floc fs)) v (lo hv)
                        (current-frame (falloc fs)) (frame-slots (falloc fs))
                        (saved-frames (falloc fs)) gn (stack-eq corr))
  ; lim-eq = λ e → trans (cong (λ m → readMem m heap-base) mm)
                     (trans (read-write-miss (memory s) a v heap-base
                              (<⇒≢ (<-≤-trans (base-front hv) front≤a)))
                            (lim-eq corr e))
  ; rdead-def = λ k im e → subst (λ m → RecDef m k) (sym mm)
                  (def-write (memory s) (writeMem (memory s) a v) a v (read-write-hit (memory s) a v)
                     (λ a′ ne → read-write-miss (memory s) a v a′ ne) k (rdead-def corr k im e)) }
  where
    a : ℕ
    a = frame-base (current-frame (falloc fs)) + slots (frame-slots (falloc fs))
    -- the gap cell is at or above the current frame's base, and the base is at
    -- or above the high-water mark — which is above the heap
    lo≤a : lo hv ≤ a
    lo≤a = ≤-trans (subst (lo hv ≤_) (sp-eq corr) (lo-le corr))
                   (m≤m+n (frame-base (current-frame (falloc fs)))
                          (slots (frame-slots (falloc fs))))
    front≤a : hfront hv ≤ a
    front≤a = ≤-trans (front-lo hv) lo≤a

-- THE PENDING RETURNS SURVIVE A WRITE THAT MISSES THEM (D093), in the two
-- shapes the emitted code produces. Both mirror `windows-above` — a return
-- cell is a frame's window END, hence at or above that frame's base, hence
-- above the floor the frame list threads.
--
-- (1) A change confined BELOW the floor — every heap store, since a live heap
-- cell is under `hfront ≤ lo ≤ %rsp`.
--
-- THE HEAD ROW TRAVELS BY ITS OWN PREMISE (2026-08-16). When `lk` is `just`
-- the head claim is the ARCH's, not a memory read, so the memory agreement
-- says nothing about it and a second premise carries it — guarded by the same
-- `fl ≤ a` the memory one uses, since the head cell is at or above the floor.
-- x86-64 discharges it from `ag` itself (its `LK` IS the memory read); riscv64
-- from a register-preservation fact, ignoring the address.
ret-agree-above : ∀ (xoff : ℕ → ℕ) {am : AddrMap} (mem mem' : Memory)
                    (LK LK' : ℕ → ℕ → Set) (lk : Maybe ℕ) (stk : StackMem FS)
                    (fl : ℕ) (fr : List (Frame × ℕ)) (ms : List Bool) (rs : List ℕ)
                → (∀ (a : ℕ) → fl ≤ a → readMem mem' a ≡ readMem mem a)
                → (∀ (a v : ℕ) → fl ≤ a → LK a v → LK' a v)
                → StackWindows am mem stk fl fr
                → RetAddrs xoff mem LK lk fr ms rs → RetAddrs xoff mem' LK' lk fr ms rs
agree-row : ∀ c (xoff : ℕ → ℕ) {am : AddrMap} (mem mem' : Memory)
              (LK LK' : ℕ → ℕ → Set) (lk : Maybe ℕ) (stk : StackMem FS)
              (fl : ℕ) (f : Frame) (b : ℕ) (fr : List (Frame × ℕ)) (ms : List Bool) (x : ℕ) (rs : List ℕ)
          → (∀ (a : ℕ) → fl ≤ a → readMem mem' a ≡ readMem mem a)
          → (∀ (a v : ℕ) → fl ≤ a → LK a v → LK' a v)
          → StackWindows am mem stk fl ((f , b) ∷ fr)
          → RowAt c xoff mem LK lk f b fr ms x rs → RowAt c xoff mem' LK' lk f b fr ms x rs
ret-agree-above xoff mem mem' LK LK' lk stk fl fr             ms []       ag lag sw r = tt
ret-agree-above xoff mem mem' LK LK' lk stk fl []             ms (x ∷ rs) ag lag sw ()
ret-agree-above xoff mem mem' LK LK' lk stk fl ((f , b) ∷ fr) ms (x ∷ rs) ag lag sw p =
  agree-row (mhd ms) xoff mem mem' LK LK' lk stk fl f b fr (mtl ms) x rs ag lag sw p
agree-row false xoff mem mem' LK LK' (just _) stk fl f b fr ms x rs ag lag sw ()
agree-row false xoff mem mem' LK LK' nothing  stk fl f b fr ms x rs ag lag (bd , win , rest) p =
  ret-agree-above xoff mem mem' LK LK' nothing stk (frame-base f + slots b) fr ms (x ∷ rs)
    (λ a le → ag a (≤-trans (≤-trans bd (m≤m+n (frame-base f) (slots b))) le))
    (λ a v le → lag a v (≤-trans (≤-trans bd (m≤m+n (frame-base f) (slots b))) le))
    rest p
agree-row true  xoff mem mem' LK LK' (just _) stk fl f b fr ms x rs ag lag (bd , win , rest) (h , g , t) =
  lag (frame-base f + slots b) (xoff x) (≤-trans bd (m≤m+n (frame-base f) (slots b))) h
  , g
  , ret-agree-above xoff mem mem' LK LK' nothing stk (frame-base f + slots b) fr ms rs
      (λ a le → ag a (≤-trans (≤-trans bd (m≤m+n (frame-base f) (slots b))) le))
      (λ a v le → lag a v (≤-trans (≤-trans bd (m≤m+n (frame-base f) (slots b))) le))
      rest t
agree-row true  xoff mem mem' LK LK' nothing  stk fl f b fr ms x rs ag lag (bd , win , rest) (h , g , t) =
  trans (ag (frame-base f + slots b) (≤-trans bd (m≤m+n (frame-base f) (slots b)))) h
  , g
  , ret-agree-above xoff mem mem' LK LK' nothing stk (frame-base f + slots b) fr ms rs
      (λ a le → ag a (≤-trans (≤-trans bd (m≤m+n (frame-base f) (slots b))) le))
      (λ a v le → lag a v (≤-trans (≤-trans bd (m≤m+n (frame-base f) (slots b))) le))
      rest t

-- (2) A write INSIDE the current frame's window — every stack store, whose
-- slot is below the reservation (`slot < b`, the emitted-code discipline). The
-- head's own cell is the window END, strictly above the write; everything
-- older is above that end by the floor thread. This is the D086 gap doing its
-- job: the return address sits in it, and nothing the frame writes can reach.
private
  in-frame-row : ∀ c (xoff : ℕ → ℕ) {am : AddrMap} (mem : Memory)
                   (LK LK' : ℕ → ℕ → Set) (lk : Maybe ℕ) (stk : StackMem FS)
                   (a : ℕ) (v : Word) (fl : ℕ) (f : Frame) (b : ℕ)
                   (fr : List (Frame × ℕ)) (ms : List Bool) (x : ℕ) (rs : List ℕ)
               → a < frame-base f + slots b
               → (∀ (c w : ℕ) → a < c → LK c w → LK' c w)
               → StackWindows am mem stk fl ((f , b) ∷ fr)
               → RowAt c xoff mem LK lk f b fr ms x rs
               → RowAt c xoff (writeMem mem a v) LK' lk f b fr ms x rs
  in-frame-row false xoff mem LK LK' (just _) stk a v fl f b fr ms x rs lt lag sw ()
  in-frame-row false xoff mem LK LK' nothing  stk a v fl f b fr ms x rs lt lag (bd , win , rest) p =
    ret-agree-above xoff mem (writeMem mem a v) LK LK' nothing stk (frame-base f + slots b) fr ms (x ∷ rs)
      (λ c le → read-write-miss mem a v c (λ eq → <⇒≢ (<-≤-trans lt le) (sym eq)))
      (λ c w le → lag c w (<-≤-trans lt le))
      rest p
  in-frame-row true  xoff mem LK LK' (just _) stk a v fl f b fr ms x rs lt lag (bd , win , rest) (h , g , t) =
    lag (frame-base f + slots b) (xoff x) lt h
    , g
    , ret-agree-above xoff mem (writeMem mem a v) LK LK' nothing stk (frame-base f + slots b) fr ms rs
        (λ c le → read-write-miss mem a v c (λ eq → <⇒≢ (<-≤-trans lt le) (sym eq)))
        (λ c w le → lag c w (<-≤-trans lt le))
        rest t
  in-frame-row true  xoff mem LK LK' nothing  stk a v fl f b fr ms x rs lt lag (bd , win , rest) (h , g , t) =
    trans (read-write-miss mem a v (frame-base f + slots b) (λ eq → <⇒≢ lt (sym eq))) h
    , g
    , ret-agree-above xoff mem (writeMem mem a v) LK LK' nothing stk (frame-base f + slots b) fr ms rs
        (λ c le → read-write-miss mem a v c (λ eq → <⇒≢ (<-≤-trans lt le) (sym eq)))
        (λ c w le → lag c w (<-≤-trans lt le))
        rest t

ret-write-in-frame : ∀ (xoff : ℕ → ℕ) {am : AddrMap} (mem : Memory)
                       (LK LK' : ℕ → ℕ → Set) (lk : Maybe ℕ) (stk : StackMem FS)
                       (a : ℕ) (v : Word) (fl : ℕ) (f : Frame) (b : ℕ)
                       (fr : List (Frame × ℕ)) (ms : List Bool) (rs : List ℕ)
                   → a < frame-base f + slots b
                   → (∀ (c w : ℕ) → a < c → LK c w → LK' c w)
                   → StackWindows am mem stk fl ((f , b) ∷ fr)
                   → RetAddrs xoff mem LK lk ((f , b) ∷ fr) ms rs
                   → RetAddrs xoff (writeMem mem a v) LK' lk ((f , b) ∷ fr) ms rs
ret-write-in-frame xoff mem LK LK' lk stk a v fl f b fr ms []       lt lag sw r = tt
ret-write-in-frame xoff mem LK LK' lk stk a v fl f b fr ms (x ∷ rs) lt lag sw p =
  in-frame-row (mhd ms) xoff mem LK LK' lk stk a v fl f b fr (mtl ms) x rs lt lag sw p

-- A CHANGE THE OLDER ROWS DO NOT SEE, with no claim transport to supply. Once
-- the head is `nothing` the arch's claim never appears again, so demanding
-- `LK → LK'` (as `ret-agree-above` must, for its head) would be asking for a
-- witness that is not available and not needed.
ret-agree-nothing : ∀ (xoff : ℕ → ℕ) {am : AddrMap} (mem mem' : Memory)
                      (LK LK' : ℕ → ℕ → Set) (stk : StackMem FS)
                      (fl : ℕ) (fr : List (Frame × ℕ)) (ms : List Bool) (rs : List ℕ)
                  → (∀ (a : ℕ) → fl ≤ a → readMem mem' a ≡ readMem mem a)
                  → StackWindows am mem stk fl fr
                  → RetAddrs xoff mem LK nothing fr ms rs
                  → RetAddrs xoff mem' LK' nothing fr ms rs
nothing-row : ∀ c (xoff : ℕ → ℕ) {am : AddrMap} (mem mem' : Memory)
                (LK LK' : ℕ → ℕ → Set) (stk : StackMem FS)
                (fl : ℕ) (f : Frame) (b : ℕ) (fr : List (Frame × ℕ)) (ms : List Bool) (x : ℕ) (rs : List ℕ)
            → (∀ (a : ℕ) → fl ≤ a → readMem mem' a ≡ readMem mem a)
            → StackWindows am mem stk fl ((f , b) ∷ fr)
            → RowAt c xoff mem LK nothing f b fr ms x rs
            → RowAt c xoff mem' LK' nothing f b fr ms x rs
ret-agree-nothing xoff mem mem' LK LK' stk fl fr             ms []       ag sw rr = tt
ret-agree-nothing xoff mem mem' LK LK' stk fl []             ms (x ∷ rs) ag sw ()
ret-agree-nothing xoff mem mem' LK LK' stk fl ((f , b) ∷ fr) ms (x ∷ rs) ag sw p =
  nothing-row (mhd ms) xoff mem mem' LK LK' stk fl f b fr (mtl ms) x rs ag sw p
nothing-row false xoff mem mem' LK LK' stk fl f b fr ms x rs ag (bd , win , rest) p =
  ret-agree-nothing xoff mem mem' LK LK' stk (frame-base f + slots b) fr ms (x ∷ rs)
    (λ a le → ag a (≤-trans (≤-trans bd (m≤m+n (frame-base f) (slots b))) le))
    rest p
nothing-row true  xoff mem mem' LK LK' stk fl f b fr ms x rs ag (bd , win , rest) (h , g , t) =
  trans (ag (frame-base f + slots b) (≤-trans bd (m≤m+n (frame-base f) (slots b)))) h
  , g
  , ret-agree-nothing xoff mem mem' LK LK' stk (frame-base f + slots b) fr ms rs
      (λ a le → ag a (≤-trans (≤-trans bd (m≤m+n (frame-base f) (slots b))) le))
      rest t

-- THE SPILL AS ONE STEP, which is what an arch whose head-row conversion is a
-- STORE needs. The two halves cannot be separated: BEFORE the store the head
-- cell holds nothing usable, AFTER it the `just` row is gone — so `ret-unlink`
-- alone (which keeps the memory fixed) cannot express it.
--
-- The older rows survive by `GapNext`, which the input's own head carries: the
-- next frame's base is one slot ABOVE the cell being written, so every older
-- return cell is too. This is the `RetAddrs` twin of `windows-store-gap`, and
-- the same D086 reservation is what makes both true. (Under the link claim the head is a call's: a pushed row is ⊥.)
ret-nil-frames : ∀ (xoff : ℕ → ℕ) (mem mem' : Memory) (LK LK' : ℕ → ℕ → Set)
                   (ms : List Bool) (rs : List ℕ)
               → RetAddrs xoff mem LK nothing [] ms rs
               → RetAddrs xoff mem' LK' nothing [] ms rs
ret-nil-frames xoff mem mem' LK LK' ms []       r = tt
ret-nil-frames xoff mem mem' LK LK' ms (x ∷ rs) ()

private
  spill-row : ∀ c (xoff : ℕ → ℕ) {am : AddrMap} (mem : Memory) (LK LK' : ℕ → ℕ → Set)
                (stk : StackMem FS) (r : ℕ) (f : Frame) (b : ℕ) (v : Word)
                (fr : List (Frame × ℕ)) (ms : List Bool) (x : ℕ) (rs : List ℕ)
            → StackWindows am mem stk (frame-base f + slots b) fr
            → (∀ (w : ℕ) → LK (frame-base f + slots b) w → v ≡ w)
            → RowAt c xoff mem LK (just r) f b fr ms x rs
            → RowAt c xoff (writeMem mem (frame-base f + slots b) v) LK' nothing f b fr ms x rs
  spill-row false xoff mem LK LK' stk r f b v fr ms x rs sw val ()
  spill-row true  xoff mem LK LK' stk r f b v [] ms x rs sw val (h , g , t) =
    trans (read-write-hit mem (frame-base f + slots b) v) (cong just (val (xoff x) h))
    , g
    , ret-nil-frames xoff mem (writeMem mem (frame-base f + slots b) v) LK LK' ms rs t
  spill-row true  xoff {am} mem LK LK' stk r f b v ((f₀ , b₀) ∷ fr) ms x rs sw val (h , g , t) =
    trans (read-write-hit mem (frame-base f + slots b) v) (cong just (val (xoff x) h))
    , g
    , ret-agree-nothing xoff mem (writeMem mem (frame-base f + slots b) v) LK LK' stk
        (frame-base f₀) ((f₀ , b₀) ∷ fr) ms rs
        (λ c le → read-write-miss mem (frame-base f + slots b) v c
                    (λ eq → <⇒≢ (<-≤-trans a<next le) (sym eq)))
        (windows-reanchor (frame-base f + slots b) (frame-base f₀) f₀ b₀ fr ≤-refl sw)
        t
    where
      a<next : frame-base f + slots b < frame-base f₀
      a<next = subst (frame-base f + slots b <_) g
                     (m<m+n (frame-base f + slots b) slot-size>0)

ret-spill : ∀ (xoff : ℕ → ℕ) {am : AddrMap} (mem : Memory) (LK LK' : ℕ → ℕ → Set)
              (stk : StackMem FS) (r : ℕ) (f : Frame) (b : ℕ) (v : Word)
              (fr : List (Frame × ℕ)) (ms : List Bool) (rs : List ℕ)
          → StackWindows am mem stk (frame-base f + slots b) fr
          → (∀ (w : ℕ) → LK (frame-base f + slots b) w → v ≡ w)
          → RetAddrs xoff mem LK (just r) ((f , b) ∷ fr) ms rs
          → RetAddrs xoff (writeMem mem (frame-base f + slots b) v) LK' nothing
                     ((f , b) ∷ fr) ms rs
ret-spill xoff mem LK LK' stk r f b v fr ms []       sw val rr = tt
ret-spill xoff mem LK LK' stk r f b v fr ms (x ∷ rs) sw val p =
  spill-row (mhd ms) xoff mem LK LK' stk r f b v fr (mtl ms) x rs sw val p

------------------------------------------------------------------------
-- D454: AN ACCESS THROUGH A STACK POINTER, IN ANY LIVE WINDOW.
--
-- The frame gate passes a stack location only inside a live frame's window
-- (`in-window` over `live-frames`, which is `frames-of`). `StackWindows`
-- relates every live window to memory, its floors separating the frames:
-- so a read finds its word there, and a store into one window keeps every
-- other (each lies wholly below the next one's floor).
------------------------------------------------------------------------
open ExecFinal {FS} using (in-window; live-frames; stack-gate-true)
open FrameSemantics FS using (_≟F_)
import Data.Bool
import Data.Bool.Properties
import Data.Nat
import Data.Nat.Properties

private
  ∨-true : ∀ (a b : Data.Bool.Bool) → (a Data.Bool.∨ b) ≡ true → (a ≡ true) ⊎ (b ≡ true)
  ∨-true true  b _ = inj₁ refl
  ∨-true false b e = inj₂ e

  ltᵇ⇒< : ∀ m n → (m Data.Nat.<ᵇ n) ≡ true → m < n
  ltᵇ⇒< m n e = Data.Nat.Properties.<ᵇ⇒< m n (subst Data.Bool.T (sym e) tt)

-- the frame a passed slot lies in is at or above the floor
window-floor : ∀ {am : AddrMap} {mem : Memory} {stk : StackMem FS} (fl : ℕ) (fr : List (Frame × ℕ)) (f : Frame) (j : Slot)
             → in-window fr f j ≡ true → StackWindows am mem stk fl fr → fl ≤ frame-base f
window-floor-at : ∀ {am : AddrMap} {mem : Memory} {stk : StackMem FS} (fl : ℕ) (g : Frame) (b : ℕ) (fr : List (Frame × ℕ)) (f : Frame) (j : Slot)
                → (d : Dec (g ≡ f)) → win-pick d (j Data.Nat.<ᵇ b) (in-window fr f j) ≡ true
                → StackWindows am mem stk fl ((g , b) ∷ fr) → fl ≤ frame-base f
window-floor fl [] f j () sw
window-floor fl ((g , b) ∷ fr) f j w sw = window-floor-at fl g b fr f j (g ≟F f) w sw
window-floor-at fl g b fr .g j (yes refl) w (bd , win , rest) = bd
window-floor-at fl g b fr f j (no _) w (bd , win , rest) =
  ≤-trans (≤-trans bd (m≤m+n (frame-base g) (slots b))) (window-floor (frame-base g + slots b) fr f j w rest)

-- a written slot of a live window reads its encoding
window-read : ∀ {am : AddrMap} {mem : Memory} {stk : StackMem FS} (fl : ℕ) (fr : List (Frame × ℕ)) (f : Frame) (j : Slot)
            → in-window fr f j ≡ true → StackWindows am mem stk fl fr
            → ∀ (v : StoredValue FS) → stk f j ≡ just v
            → readMem mem (frame-base f + slot-to-disp j) ≡ just (enc-sv-at am v)
window-read-at : ∀ {am : AddrMap} {mem : Memory} {stk : StackMem FS} (fl : ℕ) (g : Frame) (b : ℕ) (fr : List (Frame × ℕ)) (f : Frame) (j : Slot)
               → (d : Dec (g ≡ f)) → win-pick d (j Data.Nat.<ᵇ b) (in-window fr f j) ≡ true
               → StackWindows am mem stk fl ((g , b) ∷ fr)
               → ∀ (v : StoredValue FS) → stk f j ≡ just v
               → readMem mem (frame-base f + slot-to-disp j) ≡ just (enc-sv-at am v)
window-read-here : ∀ {am : AddrMap} {mem : Memory} {stk : StackMem FS} (fl : ℕ) (f : Frame) (b : ℕ) (fr : List (Frame × ℕ)) (j : Slot)
                 → ((j Data.Nat.<ᵇ b) ≡ true) ⊎ (in-window fr f j ≡ true)
                 → StackWindows am mem stk fl ((f , b) ∷ fr)
                 → ∀ (v : StoredValue FS) → stk f j ≡ just v
                 → readMem mem (frame-base f + slot-to-disp j) ≡ just (enc-sv-at am v)
window-read fl [] f j () sw v ev
window-read fl ((g , b) ∷ fr) f j w sw v ev = window-read-at fl g b fr f j (g ≟F f) w sw v ev
window-read-at fl g b fr .g j (yes refl) w sw v ev = window-read-here fl g b fr j (∨-true (j Data.Nat.<ᵇ b) _ w) sw v ev
window-read-at fl g b fr f j (no _) w (bd , win , rest) v ev = window-read (frame-base g + slots b) fr f j w rest v ev
window-read-here fl f b fr j (inj₁ lt) (bd , win , rest) v ev = win j (ltᵇ⇒< j b lt) v ev
window-read-here fl f b fr j (inj₂ w) (bd , win , rest) v ev = window-read (frame-base f + slots b) fr f j w rest v ev

-- a window the store lands beyond is kept: its cells lie below the store's
-- address, and it is not the written cell's frame at a slot it holds
window-keep : ∀ {am : AddrMap} {s s' : State} (ls : LocState FS) (g : Frame) (b : ℕ) (f : Frame) (j : Slot) (Out : StoredValue FS)
            → SetsMem s s' (frame-base f + slot-to-disp j) (enc-sv-at am Out)
            → frame-base g + slots b ≤ frame-base f
            → (∀ k → k < b → ¬ (AtStack {FS} f j ≡ AtStack g k))
            → Window am (memory s) (stackMem ls) g b
            → Window am (memory s') (stackMem (writeLoc ls (AtStack f j) Out)) g b
window-keep {am} {s} {s'} ls g b f j Out sm le ne win k k<b v ev =
  trans (off-addr sm (frame-base g + slot-to-disp k) (λ e → <⇒≢ below e))
        (win k k<b v (trans (sym (writeLoc-preserves-other ls (AtStack f j) (AtStack g k) Out (ne k k<b))) ev))
  where
    below : frame-base g + slot-to-disp k < frame-base f + slot-to-disp j
    below = <-≤-trans (+-monoʳ-< (frame-base g) (*-monoˡ-< slot-size k<b))
              (≤-trans le (m≤m+n (frame-base f) (slot-to-disp j)))

-- …so a store into any live window keeps them all
windows-store-in : ∀ {am : AddrMap} {s s' : State} (ls : LocState FS) (fl : ℕ) (fr : List (Frame × ℕ)) (f : Frame) (j : Slot) (Out : StoredValue FS)
                 → in-window fr f j ≡ true
                 → SetsMem s s' (frame-base f + slot-to-disp j) (enc-sv-at am Out)
                 → StackWindows am (memory s) (stackMem ls) fl fr
                 → StackWindows am (memory s') (stackMem (writeLoc ls (AtStack f j) Out)) fl fr
windows-store-at : ∀ {am : AddrMap} {s s' : State} (ls : LocState FS) (fl : ℕ) (g : Frame) (b : ℕ) (fr : List (Frame × ℕ)) (f : Frame) (j : Slot) (Out : StoredValue FS)
                 → (d : Dec (g ≡ f)) → win-pick d (j Data.Nat.<ᵇ b) (in-window fr f j) ≡ true
                 → SetsMem s s' (frame-base f + slot-to-disp j) (enc-sv-at am Out)
                 → StackWindows am (memory s) (stackMem ls) fl ((g , b) ∷ fr)
                 → StackWindows am (memory s') (stackMem (writeLoc ls (AtStack f j) Out)) fl ((g , b) ∷ fr)
windows-store-here : ∀ {am : AddrMap} {s s' : State} (ls : LocState FS) (fl : ℕ) (f : Frame) (b : ℕ) (fr : List (Frame × ℕ)) (j : Slot) (Out : StoredValue FS)
                   → ((j Data.Nat.<ᵇ b) ≡ true) ⊎ (in-window fr f j ≡ true)
                   → SetsMem s s' (frame-base f + slot-to-disp j) (enc-sv-at am Out)
                   → StackWindows am (memory s) (stackMem ls) fl ((f , b) ∷ fr)
                   → StackWindows am (memory s') (stackMem (writeLoc ls (AtStack f j) Out)) fl ((f , b) ∷ fr)
windows-store-in ls fl [] f j Out () sm sw
windows-store-in ls fl ((g , b) ∷ fr) f j Out w sm sw = windows-store-at ls fl g b fr f j Out (g ≟F f) w sm sw
windows-store-at ls fl g b fr .g j Out (yes refl) w sm sw = windows-store-here ls fl g b fr j Out (∨-true (j Data.Nat.<ᵇ b) _ w) sm sw
windows-store-at {am} ls fl g b fr f j Out (no ne) w sm (bd , win , rest) =
  bd
  , window-keep ls g b f j Out sm (window-floor (frame-base g + slots b) fr f j w rest)
      (λ k _ e → ne (sym (atstack-frame-inj e))) win
  , windows-store-in ls (frame-base g + slots b) fr f j Out w sm rest
windows-store-here ls fl f b fr j Out (inj₁ lt) sm sw = windows-slot-store ls f b j Out fl fr sm (ltᵇ⇒< j b lt) sw
windows-store-here {am} ls fl f b fr j Out (inj₂ w) sm (bd , win , rest) =
  bd
  -- the slot lies in a later window, so this one's floor is at its own base:
  -- it holds no slot at all
  , (λ k k<b → ⊥-elim (<-irrefl refl (<-≤-trans (m<m+n (frame-base f) (*-monoˡ-< slot-size (≤-<-trans z≤n k<b)))
                                                  (window-floor (frame-base f + slots b) fr f j w rest))))
  , windows-store-in ls (frame-base f + slots b) fr f j Out w sm rest

-- the gate's outcome at a stack location: the slot is inside a live window
gate-win : ∀ (al : AllocState {FS}) (k : ℕ) (f : Frame) (j : Slot)
         → frame-gate al k (just (AtStack f j)) ≡ just (AtStack f j)
         → in-window (frames-of al) f (k + j) ≡ true
gate-win al k f j g = stack-gate-true (in-window (live-frames al) f (k + j)) (AtStack f j) g

-- the register correspondence, for either abstract register
reg-eq : ∀ {hv : HeapView} {fs : FlatState} {s : State} → FlatCorr hv fs s
       → ∀ r → {ValidReg (regs (floc fs)) r} → rreg s (areg r) ≡ enc-sv hv (readReg (regs (floc fs)) r)
reg-eq corr Output {ok} = out-eq corr ok
reg-eq corr Input1 {ok} = in1-eq corr ok
reg-eq corr (Gp i) {re , ok} = gp-eq corr i re ok

-- the address an offset through a stack pointer reaches: the slot's
stack-addr : ∀ {hv : HeapView} {fs : FlatState} {s : State} (r′ : AbstractReg) {vr : ValidReg (regs (floc fs)) r′} (k : ℕ) (f : Frame) (j : Slot) → FlatCorr hv fs s
           → readReg (regs (floc fs)) r′ ≡ SV-Ptr (AtStack f j)
           → rreg s (areg r′) + slot-to-disp k ≡ frame-base f + slot-to-disp (k + j)
stack-addr {hv} {fs} {s} r′ {vr} k f j corr i-eq =
  trans (cong (_+ slot-to-disp k)
          (trans (reg-eq corr r′ {vr}) (trans (cong (enc-sv hv) i-eq)
            (trans (slot-addr-linear f j) (cong (λ w → frame-base f + j * w) word-eq)))))
    (trans (+-assoc (frame-base f) (j * slot-size) (k * slot-size))
      (cong (frame-base f +_) (trans (+-comm (j * slot-size) (k * slot-size))
                                     (sym (Data.Nat.Properties.*-distribʳ-+ slot-size k j)))))

-- …and the word there, a written slot of a live window
stack-read : ∀ {hv : HeapView} {fs : FlatState} {s : State} (r′ : AbstractReg) {vr : ValidReg (regs (floc fs)) r′} (k : ℕ) (f : Frame) (j : Slot) (w : StoredValue FS) → FlatCorr hv fs s
           → readReg (regs (floc fs)) r′ ≡ SV-Ptr (AtStack f j)
           → frame-gate (falloc fs) k (just (AtStack f j)) ≡ just (AtStack f j)
           → stackMem (floc fs) f (k + j) ≡ just w
           → readMem (memory s) (rreg s (areg r′) + slot-to-disp k) ≡ just (enc-sv hv w)
stack-read {hv} {fs} {s} r′ {vr} k f j w corr i-eq g h-eq =
  trans (cong (readMem (memory s)) (stack-addr r′ {vr} k f j corr i-eq))
        (window-read (lo hv) (frames-of (falloc fs)) f (k + j) (gate-win (falloc fs) k f j g) (stack-eq corr) w h-eq)

-- a stack slot of a live window is above every mapped heap cell
stack-above-heap : ∀ {hv : HeapView} {fs : FlatState} {s : State} (f : Frame) (j : Slot) → FlatCorr hv fs s
                 → in-window (frames-of (falloc fs)) f j ≡ true
                 → ∀ (hl : HeapLocation) → HDom hv hl → ¬ (frame-base f + slot-to-disp j ≡ haddr hv hl)
stack-above-heap {hv} {fs} f j corr w hl d e =
  <⇒≢ (<-≤-trans (dom-below hv d)
         (≤-trans (front-lo hv) (≤-trans (window-floor (lo hv) (frames-of (falloc fs)) f j w (stack-eq corr))
                                          (m≤m+n (frame-base f) (slot-to-disp j)))))
      (sym e)

-- D488: …and above the limit's word
window-above-base : ∀ {hv : HeapView} {fs : FlatState} {s : State} (f : Frame) (j : Slot) → FlatCorr hv fs s
                  → in-window (frames-of (falloc fs)) f j ≡ true
                  → heap-base < frame-base f + slot-to-disp j
window-above-base {hv} {fs} f j corr w =
  <-≤-trans (base-front hv)
    (≤-trans (front-lo hv) (≤-trans (window-floor (lo hv) (frames-of (falloc fs)) f j w (stack-eq corr))
                                     (m≤m+n (frame-base f) (slot-to-disp j))))

-- D454: A STORE INTO ANY LIVE WINDOW MISSES EVERY PENDING RETURN. Into the
-- target frame's window it is `ret-write-in-frame`; a younger frame's return
-- cell is its window END, one slot below the next frame's base (`GapNext`), so
-- strictly below the target frame and the store.
private
  -- a frame further down the list is at or above the first one's base
  head-floor : ∀ {am : AddrMap} {mem : Memory} {stk : StackMem FS} (fl : ℕ) (g : Frame) (b : ℕ) (fr : List (Frame × ℕ)) (f : Frame) (j : Slot)
             → in-window ((g , b) ∷ fr) f j ≡ true → StackWindows am mem stk fl ((g , b) ∷ fr) → frame-base g ≤ frame-base f
  head-floor fl g b fr f j w (bd , win , rest) = window-floor (frame-base g) ((g , b) ∷ fr) f j w (≤-refl , win , rest)

ret-write-in-window : ∀ (xoff : ℕ → ℕ) {am : AddrMap} (mem : Memory)
                        (LK LK' : ℕ → ℕ → Set) (lk : Maybe ℕ) (stk : StackMem FS)
                        (v : Word) (fl : ℕ) (fr : List (Frame × ℕ)) (ms : List Bool) (rs : List ℕ) (f : Frame) (j : Slot)
                    → in-window fr f j ≡ true
                    → (∀ (c w : ℕ) → ¬ (c ≡ frame-base f + slot-to-disp j) → LK c w → LK' c w)
                    → StackWindows am mem stk fl fr
                    → RetAddrs xoff mem LK lk fr ms rs
                    → RetAddrs xoff (writeMem mem (frame-base f + slot-to-disp j) v) LK' lk fr ms rs
ret-write-at : ∀ (xoff : ℕ → ℕ) {am : AddrMap} (mem : Memory)
                 (LK LK' : ℕ → ℕ → Set) (lk : Maybe ℕ) (stk : StackMem FS)
                 (v : Word) (fl : ℕ) (g : Frame) (b : ℕ) (fr : List (Frame × ℕ)) (ms : List Bool) (rs : List ℕ) (f : Frame) (j : Slot)
             → (d : Dec (g ≡ f)) → win-pick d (j Data.Nat.<ᵇ b) (in-window fr f j) ≡ true
             → (∀ (c w : ℕ) → ¬ (c ≡ frame-base f + slot-to-disp j) → LK c w → LK' c w)
             → StackWindows am mem stk fl ((g , b) ∷ fr)
             → RetAddrs xoff mem LK lk ((g , b) ∷ fr) ms rs
             → RetAddrs xoff (writeMem mem (frame-base f + slot-to-disp j) v) LK' lk ((g , b) ∷ fr) ms rs
ret-write-here : ∀ (xoff : ℕ → ℕ) {am : AddrMap} (mem : Memory)
                   (LK LK' : ℕ → ℕ → Set) (lk : Maybe ℕ) (stk : StackMem FS)
                   (v : Word) (fl : ℕ) (f : Frame) (b : ℕ) (fr : List (Frame × ℕ)) (ms : List Bool) (rs : List ℕ) (j : Slot)
               → ((j Data.Nat.<ᵇ b) ≡ true) ⊎ (in-window fr f j ≡ true)
               → (∀ (c w : ℕ) → ¬ (c ≡ frame-base f + slot-to-disp j) → LK c w → LK' c w)
               → StackWindows am mem stk fl ((f , b) ∷ fr)
               → RetAddrs xoff mem LK lk ((f , b) ∷ fr) ms rs
               → RetAddrs xoff (writeMem mem (frame-base f + slot-to-disp j) v) LK' lk ((f , b) ∷ fr) ms rs
-- past the head: the head's return cell is below the target frame
ret-write-past : ∀ (xoff : ℕ → ℕ) {am : AddrMap} (mem : Memory)
                   (LK LK' : ℕ → ℕ → Set) (lk : Maybe ℕ) (stk : StackMem FS)
                   (v : Word) (fl : ℕ) (g : Frame) (b : ℕ) (fr : List (Frame × ℕ)) (ms : List Bool) (rs : List ℕ) (f : Frame) (j : Slot)
               → in-window fr f j ≡ true
               → (∀ (c w : ℕ) → ¬ (c ≡ frame-base f + slot-to-disp j) → LK c w → LK' c w)
               → StackWindows am mem stk fl ((g , b) ∷ fr)
               → RetAddrs xoff mem LK lk ((g , b) ∷ fr) ms rs
               → RetAddrs xoff (writeMem mem (frame-base f + slot-to-disp j) v) LK' lk ((g , b) ∷ fr) ms rs
past-row : ∀ c (xoff : ℕ → ℕ) {am : AddrMap} (mem : Memory)
             (LK LK' : ℕ → ℕ → Set) (lk : Maybe ℕ) (stk : StackMem FS)
             (v : Word) (fl : ℕ) (g : Frame) (b : ℕ) (fr₁ : List (Frame × ℕ)) (ms : List Bool)
             (x : ℕ) (rs : List ℕ) (f : Frame) (j : Slot)
         → in-window fr₁ f j ≡ true
         → (∀ (c w : ℕ) → ¬ (c ≡ frame-base f + slot-to-disp j) → LK c w → LK' c w)
         → StackWindows am mem stk fl ((g , b) ∷ fr₁)
         → RowAt c xoff mem LK lk g b fr₁ ms x rs
         → RowAt c xoff (writeMem mem (frame-base f + slot-to-disp j) v) LK' lk g b fr₁ ms x rs
ret-write-in-window xoff mem LK LK' lk stk v fl [] ms rs f j () lag sw r
ret-write-in-window xoff mem LK LK' lk stk v fl ((g , b) ∷ fr) ms rs f j w lag sw r =
  ret-write-at xoff mem LK LK' lk stk v fl g b fr ms rs f j (g ≟F f) w lag sw r
ret-write-at xoff mem LK LK' lk stk v fl g b fr ms rs .g j (yes refl) w lag sw r =
  ret-write-here xoff mem LK LK' lk stk v fl g b fr ms rs j (∨-true (j Data.Nat.<ᵇ b) _ w) lag sw r
ret-write-at xoff mem LK LK' lk stk v fl g b fr ms rs f j (no _) w lag sw r =
  ret-write-past xoff mem LK LK' lk stk v fl g b fr ms rs f j w lag sw r
ret-write-here xoff mem LK LK' lk stk v fl f b fr ms rs j (inj₁ lt) lag sw r =
  ret-write-in-frame xoff mem LK LK' lk stk (frame-base f + slot-to-disp j) v fl f b fr ms rs
    (+-monoʳ-< (frame-base f) (*-monoˡ-< slot-size (ltᵇ⇒< j b lt)))
    (λ c w a<c → lag c w (λ e → <⇒≢ a<c (sym e))) sw r
ret-write-here xoff mem LK LK' lk stk v fl f b fr ms rs j (inj₂ w) lag sw r =
  ret-write-past xoff mem LK LK' lk stk v fl f b fr ms rs f j w lag sw r
ret-write-past xoff mem LK LK' lk stk v fl g b fr ms [] f j w lag sw r = tt
ret-write-past xoff mem LK LK' lk stk v fl g b [] ms (x ∷ rs) f j () lag sw r
ret-write-past xoff mem LK LK' lk stk v fl g b ((g′ , b′) ∷ fr) ms (x ∷ rs) f j w lag sw p =
  past-row (mhd ms) xoff mem LK LK' lk stk v fl g b ((g′ , b′) ∷ fr) (mtl ms) x rs f j w lag sw p
past-row c     xoff mem LK LK' lk       stk v fl g b [] ms x rs f j () lag sw p
past-row false xoff mem LK LK' (just _) stk v fl g b ((g′ , b′) ∷ fr) ms x rs f j w lag sw ()
past-row false xoff mem LK LK' nothing  stk v fl g b ((g′ , b′) ∷ fr) ms x rs f j w lag (bd , win , rest) p =
  ret-write-in-window xoff mem LK LK' nothing stk v (frame-base g + slots b) ((g′ , b′) ∷ fr) ms (x ∷ rs) f j w lag rest p
past-row true  xoff {am} mem LK LK' (just _) stk v fl g b ((g′ , b′) ∷ fr) ms x rs f j w lag (bd , win , rest) (h , gp , t) =
  lag (frame-base g + slots b) (xoff x) (λ e → <⇒≢ (cell<a) e) h
  , gp
  , ret-write-in-window xoff mem LK LK' nothing stk v (frame-base g + slots b) ((g′ , b′) ∷ fr) ms rs f j w lag rest t
  where
    cell<a : frame-base g + slots b < frame-base f + slot-to-disp j
    cell<a = <-≤-trans (subst (frame-base g + slots b <_) gp (m<m+n (frame-base g + slots b) slot-size>0))
               (≤-trans (head-floor (frame-base g + slots b) g′ b′ fr f j w rest) (m≤m+n (frame-base f) (slot-to-disp j)))
past-row true  xoff {am} mem LK LK' nothing  stk v fl g b ((g′ , b′) ∷ fr) ms x rs f j w lag (bd , win , rest) (h , gp , t) =
  trans (read-write-miss mem (frame-base f + slot-to-disp j) v (frame-base g + slots b) (λ e → <⇒≢ cell<a e)) h
  , gp
  , ret-write-in-window xoff mem LK LK' nothing stk v (frame-base g + slots b) ((g′ , b′) ∷ fr) ms rs f j w lag rest t
  where
    cell<a : frame-base g + slots b < frame-base f + slot-to-disp j
    cell<a = <-≤-trans (subst (frame-base g + slots b <_) gp (m<m+n (frame-base g + slots b) slot-size>0))
               (≤-trans (head-floor (frame-base g + slots b) g′ b′ fr f j w rest) (m≤m+n (frame-base f) (slot-to-disp j)))
------------------------------------------------------------------------
-- D454 (d): A SIGOP'S COMPOUND ARGUMENT AT A STACK ADDRESS. Its step's check
-- (`sigop-gate`) passed at the value's last word; a window is a prefix of its
-- frame, so every word of the value is in it, and reads its encoding at or
-- above the stack pointer (every live frame is).
------------------------------------------------------------------------
open ExecFinal {FS} using (range-ok; stack-gate)

private
  tb : ∀ b → Data.Bool.T b → b ≡ true
  tb true _ = refl

window-down : ∀ (fr : List (Frame × ℕ)) (f : Frame) (i i′ : Slot) → i′ ≤ i
            → in-window fr f i ≡ true → in-window fr f i′ ≡ true
window-down-at : ∀ (g : Frame) (b : ℕ) (fr : List (Frame × ℕ)) (f : Frame) (i i′ : Slot) → i′ ≤ i
               → (d : Dec (g ≡ f)) → win-pick d (i Data.Nat.<ᵇ b) (in-window fr f i) ≡ true
               → win-pick d (i′ Data.Nat.<ᵇ b) (in-window fr f i′) ≡ true
window-down-here : ∀ (b : ℕ) (fr : List (Frame × ℕ)) (f : Frame) (i i′ : Slot) → i′ ≤ i
                 → ((i Data.Nat.<ᵇ b) ≡ true) ⊎ (in-window fr f i ≡ true)
                 → ((i′ Data.Nat.<ᵇ b) Data.Bool.∨ in-window fr f i′) ≡ true
window-down [] f i i′ le ()
window-down ((g , b) ∷ fr) f i i′ le w = window-down-at g b fr f i i′ le (g ≟F f) w
window-down-at g b fr f i i′ le (yes _) w = window-down-here b fr f i i′ le (∨-true (i Data.Nat.<ᵇ b) _ w)
window-down-at g b fr f i i′ le (no _)  w = window-down fr f i i′ le w
window-down-here b fr f i i′ le (inj₁ lt) =
  cong (Data.Bool._∨ in-window fr f i′) (tb _ (Data.Nat.Properties.<⇒<ᵇ (≤-<-trans le (ltᵇ⇒< i b lt))))
window-down-here b fr f i i′ le (inj₂ w) =
  trans (cong ((i′ Data.Nat.<ᵇ b) Data.Bool.∨_) (window-down fr f i i′ le w)) (Data.Bool.Properties.∨-zeroʳ _)

-- the words of a range the check passed are in the window
range-win : ∀ (fr : List (Frame × ℕ)) (n : ℕ) (f : Frame) (j k : Slot) → k < n
          → range-ok fr n (SV-Ptr (AtStack f j)) ≡ true → in-window fr f (k + j) ≡ true
range-win fr zero    f j k ()        w
range-win fr (suc n) f j k (s≤s le) w = window-down fr f (n + j) (k + j) (Data.Nat.Properties.+-monoˡ-≤ j le) w

-- …so each reads its slot's encoding, at or above the stack pointer
stack-arg-read : ∀ {hv : HeapView} {fs : FlatState} {s : State} (k : ℕ) (f : Frame) (j : Slot) (w : StoredValue FS)
               → FlatCorr hv fs s
               → reg-ok (regs (floc fs)) Input1 ≡ true
               → readReg (regs (floc fs)) Input1 ≡ SV-Ptr (AtStack f j)
               → in-window (frames-of (falloc fs)) f (k + j) ≡ true
               → stackMem (floc fs) f (k + j) ≡ just w
               → (readMem (memory s) (rreg s in1-reg + slot-to-disp k) ≡ just (enc-sv hv w))
                 × (rreg s sp-reg ≤ rreg s in1-reg + slot-to-disp k)
stack-arg-read {hv} {fs} {s} k f j w corr ok i-eq win h-eq =
  stack-read Input1 {ok} k f j w corr i-eq (cong (λ b → stack-gate b (AtStack f j)) win) h-eq ,
  subst (rreg s sp-reg ≤_) (sym (stack-addr Input1 {ok} k f j corr i-eq))
    (≤-trans (window-floor (rreg s sp-reg) (frames-of (falloc fs)) f (k + j) win sw-sp)
             (m≤m+n (frame-base f) (slot-to-disp (k + j))))
  where
    sw-sp : StackWindows (amap hv) (memory s) (stackMem (floc fs)) (rreg s sp-reg) (frames-of (falloc fs))
    sw-sp = windows-reanchor (lo hv) (rreg s sp-reg) (current-frame (falloc fs)) (frame-slots (falloc fs))
              (saved-frames (falloc fs)) (≤-reflexive (sp-eq corr)) (stack-eq corr)

------------------------------------------------------------------------
-- ★ D527: THE MOVES, GENERIC IN THE REGISTER. A load writes one abstract register
-- `r`, whose machine register is `areg r` (its role's); a store reads one. The
-- address of `at r′ k` is the pointer register `r′`'s. One lemma per `Src` /
-- `Place` form; the register write itself is `sim-set`, one split on `r`.
------------------------------------------------------------------------

-- a register written with a value whose encoding the machine register now holds
sim-set : {hv : HeapView} (fs : FlatState) (s s' : State) (n : ℕ) (r : AbstractReg) (v : StoredValue FS) {w : Word}
  → FlatCorr hv fs s → SetsRole s s' (role-of r) w → w ≡ enc-sv hv v
  → FlatCorr hv (record fs { floc = record (floc fs) { regs = writeReg (regs (floc fs)) r v } ; fpc = n }) s'
sim-set {hv} fs s s' n Output v corr st e = record
  { in1-eq = keep-in1 corr st (λ ()) ; out-eq = λ _ → trans (at-role st) e ; gp-eq = keep-gp corr st (λ _ ())
  ; clos-eq = keep-clos corr st (λ ()) ; halt-eq = keep-halt corr st ; sp-eq = keep-sp corr st (λ ()) ; frontier-eq = keep-heap-reg corr st (λ ()) ; dom-fresh = dom-fresh corr ; dom-written = dom-written corr ; dom-sized = dom-sized corr ; heap-eq = keep-heap corr st ; head-eq = keep-head corr st (λ ()) ; lo-le = keep-lo-le corr st (λ ()) ; stack-eq = keep-stack corr st ; lim-eq = keep-lim corr st ; rdead-def = keep-dead corr st }
sim-set {hv} fs s s' n Input1 v corr st e = record
  { in1-eq = λ _ → trans (at-role st) e ; out-eq = keep-out corr st (λ ()) ; gp-eq = keep-gp corr st (λ _ ())
  ; clos-eq = keep-clos corr st (λ ()) ; halt-eq = keep-halt corr st ; sp-eq = keep-sp corr st (λ ()) ; frontier-eq = keep-heap-reg corr st (λ ()) ; dom-fresh = dom-fresh corr ; dom-written = dom-written corr ; dom-sized = dom-sized corr ; heap-eq = keep-heap corr st ; head-eq = keep-head corr st (λ ()) ; lo-le = keep-lo-le corr st (λ ()) ; stack-eq = keep-stack corr st ; lim-eq = keep-lim corr st ; rdead-def = keep-dead corr st }
-- plan 0.159 R4 (D530): a `Gp i` — its value at `i`, every other one kept
sim-set {hv} fs s s' n (Gp i) v corr st e = record
  { in1-eq = keep-in1 corr st (λ ()) ; out-eq = keep-out corr st (λ ()) ; gp-eq = gpe
  ; clos-eq = keep-clos corr st (λ ()) ; halt-eq = keep-halt corr st ; sp-eq = keep-sp corr st (λ ()) ; frontier-eq = keep-heap-reg corr st (λ ()) ; dom-fresh = dom-fresh corr ; dom-written = dom-written corr ; dom-sized = dom-sized corr ; heap-eq = keep-heap corr st ; head-eq = keep-head corr st (λ ()) ; lo-le = keep-lo-le corr st (λ ()) ; stack-eq = keep-stack corr st ; lim-eq = keep-lim corr st ; rdead-def = keep-dead corr st }
  where
    rg = regs (floc fs)
    gpe : ∀ j → Realised (role-gp j) → reg-ok (writeReg rg (Gp i) v) (Gp j) ≡ true
        → rreg s' (reg-of (role-gp j)) ≡ enc-sv hv (readReg (writeReg rg (Gp i) v) (Gp j))
    gpe j re ok = by (j ≟ i)
      where
        by : Dec (j ≡ i) → rreg s' (reg-of (role-gp j)) ≡ enc-sv hv (readReg (writeReg rg (Gp i) v) (Gp j))
        by (yes refl) = trans (at-role st) (trans e (cong (enc-sv hv) (sym (writeReg-same rg (Gp i) v))))
        by (no ne) =
          trans (off-role st (role-gp j) {re} (λ { refl → ne refl }))
            (trans (gp-eq corr j re (trans (sym (gp-upd-other i j true (Registers.gp-ok rg) ne)) ok))
                   (cong (enc-sv hv) (sym (writeReg-preserves rg (Gp i) (Gp j) v (λ { refl → ne refl })))))

------------------------------------------------------------------------
-- (plan 0.159 build-proto, decision b) A ROLE WRITE AFTER A KILL. A register SigOp whose code writes
-- `Output`/`Input1` (x86's divide, `FrameSemantics.fs-rkill`) kills both before writing its answer
-- (`SMCore.rkill`), so the machine owes them nothing: the other roles are kept (`Spared`), those two not.
------------------------------------------------------------------------
Spared : Bool → Role → Set
Spared false ρ            = ⊤
Spared true  role-out     = ⊥
Spared true  role-in1     = ⊥
Spared true  role-sp      = ⊤
Spared true  role-clos    = ⊤
Spared true  role-heap    = ⊤
Spared true  (role-gp i)  = ⊤
Spared true  role-hd      = ⊤

record SetsRoleK (k : Bool) (s s' : State) (ρ : Role) (v : Word) : Set where
  field
    k-at   : rreg s' (reg-of ρ) ≡ v
    k-off  : ∀ ρ' → {Realised ρ'} → ¬ (ρ' ≡ ρ) → Spared k ρ' → rreg s' (reg-of ρ') ≡ rreg s (reg-of ρ')
    k-mem  : memory s' ≡ memory s
    k-halt : xhalted s' ≡ xhalted s
open SetsRoleK

-- with no kill, a role write
sets-unkilled : ∀ {s s' ρ v} → SetsRoleK false s s' ρ v → SetsRole s s' ρ v
sets-unkilled st = record { at-role = k-at st ; off-role = λ ρ' {re} ne → k-off st ρ' {re} ne tt ; keeps-mem = k-mem st ; keeps-halt = k-halt st }

private
  no-sp : ∀ r → ¬ (role-sp ≡ role-of r)
  no-sp Input1 ()
  no-sp Output ()
  no-sp (Gp i) ()

  no-clos : ∀ r → ¬ (role-clos ≡ role-of r)
  no-clos Input1 ()
  no-clos Output ()
  no-clos (Gp i) ()

  no-heap : ∀ r → ¬ (role-heap ≡ role-of r)
  no-heap Input1 ()
  no-heap Output ()
  no-heap (Gp i) ()

  -- the killed registers: the answer's, or nothing owed
  kill-in1 : {hv : HeapView} (fs : FlatState) (s' : State) (r : AbstractReg) (v : StoredValue FS) {w : Word}
           → rreg s' (reg-of (role-of r)) ≡ w → w ≡ enc-sv hv v
           → reg-ok (writeReg (rkill true (regs (floc fs))) r v) Input1 ≡ true
           → rreg s' in1-reg ≡ enc-sv hv (readReg (writeReg (rkill true (regs (floc fs))) r v) Input1)
  kill-in1 fs s' Input1 v at e _ = trans at e
  kill-in1 fs s' Output v at e ()
  kill-in1 fs s' (Gp i) v at e ()

  kill-out : {hv : HeapView} (fs : FlatState) (s' : State) (r : AbstractReg) (v : StoredValue FS) {w : Word}
           → rreg s' (reg-of (role-of r)) ≡ w → w ≡ enc-sv hv v
           → reg-ok (writeReg (rkill true (regs (floc fs))) r v) Output ≡ true
           → rreg s' out-reg ≡ enc-sv hv (readReg (writeReg (rkill true (regs (floc fs))) r v) Output)
  kill-out fs s' Output v at e _ = trans at e
  kill-out fs s' Input1 v at e ()
  kill-out fs s' (Gp i) v at e ()

  kill-gp-at : {hv : HeapView} (fs : FlatState) (s s' : State) (i : ℕ) (v : StoredValue FS) {w : Word}
             → FlatCorr hv fs s → SetsRoleK true s s' (role-gp i) w → w ≡ enc-sv hv v
             → ∀ j → Realised (role-gp j) → reg-ok (writeReg (rkill true (regs (floc fs))) (Gp i) v) (Gp j) ≡ true → Dec (j ≡ i)
             → rreg s' (reg-of (role-gp j)) ≡ enc-sv hv (readReg (writeReg (rkill true (regs (floc fs))) (Gp i) v) (Gp j))
  kill-gp-at {hv} fs s s' i v corr st e j re ok (yes refl) =
    trans (k-at st) (trans e (cong (enc-sv hv) (sym (writeReg-same (rkill true (regs (floc fs))) (Gp i) v))))
  kill-gp-at {hv} fs s s' i v corr st e j re ok (no ne) =
    trans (k-off st (role-gp j) {re} (λ { refl → ne refl }) tt)
      (trans (gp-eq corr j re (trans (sym (gp-upd-other i j true (Registers.gp-ok (regs (floc fs))) ne)) ok))
             (cong (enc-sv hv) (sym (writeReg-preserves (rkill true (regs (floc fs))) (Gp i) (Gp j) v (λ { refl → ne refl })))))

  kill-gp : {hv : HeapView} (fs : FlatState) (s s' : State) (r : AbstractReg) (v : StoredValue FS) {w : Word}
          → FlatCorr hv fs s → SetsRoleK true s s' (role-of r) w → w ≡ enc-sv hv v
          → ∀ j → Realised (role-gp j) → reg-ok (writeReg (rkill true (regs (floc fs))) r v) (Gp j) ≡ true
          → rreg s' (reg-of (role-gp j)) ≡ enc-sv hv (readReg (writeReg (rkill true (regs (floc fs))) r v) (Gp j))
  kill-gp fs s s' Input1 v corr st e j re ok = trans (k-off st (role-gp j) {re} (λ ()) tt) (gp-eq corr j re ok)
  kill-gp fs s s' Output v corr st e j re ok = trans (k-off st (role-gp j) {re} (λ ()) tt) (gp-eq corr j re ok)
  kill-gp fs s s' (Gp i) v corr st e j re ok = kill-gp-at fs s s' i v corr st e j re ok (j ≟ i)

sim-set-kill : {hv : HeapView} (fs : FlatState) (s s' : State) (n : ℕ) (r : AbstractReg) (v : StoredValue FS) {w : Word}
  → FlatCorr hv fs s → SetsRoleK true s s' (role-of r) w → w ≡ enc-sv hv v
  → FlatCorr hv (record fs { floc = record (floc fs) { regs = writeReg (rkill true (regs (floc fs))) r v } ; fpc = n }) s'
sim-set-kill {hv} fs s s' n r v corr st e = record
  { in1-eq = kill-in1 {hv} fs s' r v (k-at st) e ; out-eq = kill-out {hv} fs s' r v (k-at st) e ; gp-eq = kill-gp fs s s' r v corr st e
  ; clos-eq = (λ on → trans (k-off st role-clos {on} (no-clos r) tt) (clos-eq corr on)) ; halt-eq = trans (k-halt st) (halt-eq corr)
  ; sp-eq = trans (k-off st role-sp (no-sp r) tt) (sp-eq corr) ; frontier-eq = trans (k-off st role-heap (no-heap r) tt) (frontier-eq corr)
  ; dom-fresh = dom-fresh corr ; dom-written = dom-written corr ; dom-sized = dom-sized corr
  ; heap-eq = λ hl im d → trans (cong (λ m → readMem m (haddr hv hl)) (k-mem st)) (heap-eq corr hl im d)
  ; head-eq = λ on e → trans (k-off st role-hd {on} (hd≢role r) tt) (head-eq corr on e)
  ; lo-le = subst (lo hv ≤_) (sym (k-off st role-sp (no-sp r) tt)) (lo-le corr)
  ; stack-eq = subst (λ m → StackWindows (amap hv) m (stackMem (floc fs)) (lo hv) (frames-of (falloc fs))) (sym (k-mem st)) (stack-eq corr)
  ; lim-eq = λ q → trans (cong (λ m → readMem m heap-base) (k-mem st)) (lim-eq corr q)
  ; rdead-def = λ j im q → subst (λ m → RecDef m j) (sym (k-mem st)) (rdead-def corr j im q) }

-- ★ either way: the role write after the SigOp's kill
sim-set-k : {hv : HeapView} (fs : FlatState) (s s' : State) (n : ℕ) (r : AbstractReg) (v : StoredValue FS) {w : Word} (k : Bool)
  → FlatCorr hv fs s → SetsRoleK k s s' (role-of r) w → w ≡ enc-sv hv v
  → FlatCorr hv (record fs { floc = record (floc fs) { regs = writeReg (rkill k (regs (floc fs))) r v } ; fpc = n }) s'
sim-set-k fs s s' n r v false corr st e = sim-set fs s s' n r v corr (sets-unkilled st) e
sim-set-k fs s s' n r v true  corr st e = sim-set-kill fs s s' n r v corr st e

-- a register's value into another (`mov rax, rdi`, …). D769: between the two
-- role registers the bit moves with the word (`mv-reg`), so the source need
-- not be written: the machine register's word is the value's when it is
private
  sim-mv-plain : {hv : HeapView} (r′ r : AbstractReg) (fs : FlatState) (s s' : State) {w : Word} → FlatCorr hv fs s
    → load-ok? ((s-reg r′)) r (floc fs) ≡ true
    → mv-reg (regs (floc fs)) r′ r ≡ writeReg (regs (floc fs)) r (readReg (regs (floc fs)) r′)
    → reg-ok (regs (floc fs)) r′ ≡ true
    → SetsRole s s' (role-of r) w → (reg-ok (regs (floc fs)) r′ ≡ true → w ≡ enc-sv hv (readReg (regs (floc fs)) r′))
    → FlatCorr hv (flat-exec-instr (instr-load (s-reg r′) r) [] fs) s'
  sim-mv-plain {hv} r′ r fs s s' corr rg me ok st e =
    subst (λ z → FlatCorr hv z s')
          (sym (trans (load-go (s-reg r′) r fs rg) (cong (λ R → record fs { floc = record (floc fs) { regs = R } ; fpc = suc (fpc fs) }) me)))
      (sim-set fs s s' (suc (fpc fs)) r (readReg (regs (floc fs)) r′) corr st (e ok))

  rd-ok : ∀ (loc : LocState FS) r′ r → (reg-rd loc r′ ∧ reg-in r) ≡ true → reg-ok (regs loc) r′ ≡ true
  rd-ok loc r′ r e = ∧-r (reg-in r′) (reg-ok (regs loc) r′) (∧-l (reg-rd loc r′) (reg-in r) e)

sim-load-reg : {hv : HeapView} (r′ r : AbstractReg) (fs : FlatState) (s s' : State) {w : Word} → FlatCorr hv fs s
  → load-ok? ((s-reg r′)) r (floc fs) ≡ true
  → SetsRole s s' (role-of r) w → (reg-ok (regs (floc fs)) r′ ≡ true → w ≡ enc-sv hv (readReg (regs (floc fs)) r′))
  → FlatCorr hv (flat-exec-instr (instr-load (s-reg r′) r) [] fs) s'
sim-load-reg {hv} Input1 Output fs s s' corr rg st e = record
  { in1-eq = keep-in1 corr st (λ ()) ; out-eq = λ ok → trans (at-role st) (e ok) ; gp-eq = keep-gp corr st (λ _ ())
  ; clos-eq = keep-clos corr st (λ ()) ; halt-eq = keep-halt corr st ; sp-eq = keep-sp corr st (λ ()) ; frontier-eq = keep-heap-reg corr st (λ ()) ; dom-fresh = dom-fresh corr ; dom-written = dom-written corr ; dom-sized = dom-sized corr ; heap-eq = keep-heap corr st ; head-eq = keep-head corr st (λ ()) ; lo-le = keep-lo-le corr st (λ ()) ; stack-eq = keep-stack corr st ; lim-eq = keep-lim corr st ; rdead-def = keep-dead corr st }
sim-load-reg {hv} Output Input1 fs s s' corr rg st e = record
  { in1-eq = λ ok → trans (at-role st) (e ok) ; out-eq = keep-out corr st (λ ()) ; gp-eq = keep-gp corr st (λ _ ())
  ; clos-eq = keep-clos corr st (λ ()) ; halt-eq = keep-halt corr st ; sp-eq = keep-sp corr st (λ ()) ; frontier-eq = keep-heap-reg corr st (λ ()) ; dom-fresh = dom-fresh corr ; dom-written = dom-written corr ; dom-sized = dom-sized corr ; heap-eq = keep-heap corr st ; head-eq = keep-head corr st (λ ()) ; lo-le = keep-lo-le corr st (λ ()) ; stack-eq = keep-stack corr st ; lim-eq = keep-lim corr st ; rdead-def = keep-dead corr st }
sim-load-reg Input1 Input1 fs s s' corr rg st e = sim-mv-plain Input1 Input1 fs s s' corr rg refl (rd-ok (floc fs) Input1 Input1 rg) st e
sim-load-reg Input1 (Gp j) fs s s' corr rg st e = sim-mv-plain Input1 (Gp j) fs s s' corr rg refl (rd-ok (floc fs) Input1 (Gp j) rg) st e
sim-load-reg Output Output fs s s' corr rg st e = sim-mv-plain Output Output fs s s' corr rg refl (rd-ok (floc fs) Output Output rg) st e
sim-load-reg Output (Gp j) fs s s' corr rg st e = sim-mv-plain Output (Gp j) fs s s' corr rg refl (rd-ok (floc fs) Output (Gp j) rg) st e
sim-load-reg (Gp i) r fs s s' corr rg st e = sim-mv-plain (Gp i) r fs s s' corr rg refl (rd-ok (floc fs) (Gp i) r rg) st e

-- the source of a move, valid where its bit is set
mv-src-valid : RegsReal → ∀ r′ r (loc : LocState FS) → load-ok? (s-reg r′) r loc ≡ true
             → reg-ok (regs loc) r′ ≡ true → ValidReg (regs loc) r′
mv-src-valid rr Input1 r loc e ok = ok
mv-src-valid rr Output r loc e ok = ok
mv-src-valid rr (Gp i) r loc e ok = load-src-valid rr (s-reg (Gp i)) r loc e (Gp i) refl

-- D769: a register's bit cleared (a record word holding none loaded): the
-- machine register holds some word, which nothing reads
sim-drop : {hv : HeapView} (fs : FlatState) (s s' : State) (n : ℕ) (r : AbstractReg) {w : Word}
  → FlatCorr hv fs s → SetsRole s s' (role-of r) w
  → FlatCorr hv (record fs { floc = record (floc fs) { regs = drop-bit (regs (floc fs)) r } ; fpc = n }) s'
sim-drop {hv} fs s s' n Output corr st = record
  { in1-eq = keep-in1 corr st (λ ()) ; out-eq = λ () ; gp-eq = keep-gp corr st (λ _ ())
  ; clos-eq = keep-clos corr st (λ ()) ; halt-eq = keep-halt corr st ; sp-eq = keep-sp corr st (λ ()) ; frontier-eq = keep-heap-reg corr st (λ ()) ; dom-fresh = dom-fresh corr ; dom-written = dom-written corr ; dom-sized = dom-sized corr ; heap-eq = keep-heap corr st ; head-eq = keep-head corr st (λ ()) ; lo-le = keep-lo-le corr st (λ ()) ; stack-eq = keep-stack corr st ; lim-eq = keep-lim corr st ; rdead-def = keep-dead corr st }
sim-drop {hv} fs s s' n Input1 corr st = record
  { in1-eq = λ () ; out-eq = keep-out corr st (λ ()) ; gp-eq = keep-gp corr st (λ _ ())
  ; clos-eq = keep-clos corr st (λ ()) ; halt-eq = keep-halt corr st ; sp-eq = keep-sp corr st (λ ()) ; frontier-eq = keep-heap-reg corr st (λ ()) ; dom-fresh = dom-fresh corr ; dom-written = dom-written corr ; dom-sized = dom-sized corr ; heap-eq = keep-heap corr st ; head-eq = keep-head corr st (λ ()) ; lo-le = keep-lo-le corr st (λ ()) ; stack-eq = keep-stack corr st ; lim-eq = keep-lim corr st ; rdead-def = keep-dead corr st }
sim-drop {hv} fs s s' n (Gp i) corr st = record
  { in1-eq = keep-in1 corr st (λ ()) ; out-eq = keep-out corr st (λ ()) ; gp-eq = gpe
  ; clos-eq = keep-clos corr st (λ ()) ; halt-eq = keep-halt corr st ; sp-eq = keep-sp corr st (λ ()) ; frontier-eq = keep-heap-reg corr st (λ ()) ; dom-fresh = dom-fresh corr ; dom-written = dom-written corr ; dom-sized = dom-sized corr ; heap-eq = keep-heap corr st ; head-eq = keep-head corr st (λ ()) ; lo-le = keep-lo-le corr st (λ ()) ; stack-eq = keep-stack corr st ; lim-eq = keep-lim corr st ; rdead-def = keep-dead corr st }
  where
    rg = regs (floc fs)
    gpe : ∀ j → Realised (role-gp j) → reg-ok (drop-bit rg (Gp i)) (Gp j) ≡ true
        → rreg s' (reg-of (role-gp j)) ≡ enc-sv hv (readReg (drop-bit rg (Gp i)) (Gp j))
    gpe j re ok = by (j ≟ i)
      where
        f≢t : false ≡ true → ⊥
        f≢t ()
        by : Dec (j ≡ i) → rreg s' (reg-of (role-gp j)) ≡ enc-sv hv (readReg (drop-bit rg (Gp i)) (Gp j))
        by (yes refl) = ⊥-elim (f≢t (trans (sym (gp-upd-same j false (Registers.gp-ok rg))) ok))
        by (no ne) =
          trans (off-role st (role-gp j) {re} (λ { refl → ne refl }))
                (gp-eq corr j re (trans (sym (gp-upd-other i j false (Registers.gp-ok rg) ne)) ok))

-- (a role "written" with the word it holds: no machine step)
same-role : ∀ (s : State) ρ → SetsRole s s ρ (rreg s (reg-of ρ))
same-role s ρ = record { at-role = refl ; off-role = λ _ _ → refl ; keeps-mem = refl ; keeps-halt = refl }

-- (plan 0.159) THE SCRATCH REGISTERS OTHER THAN `d` DROPPED (`dropScratch`, a ghost: no machine code):
-- the correspondence at the same machine state, each dropped bit by `sim-drop`
sim-dead : {hv : HeapView} (fs : FlatState) (s : State) (n : ℕ) (d : AbstractReg) → FlatCorr hv fs s
  → FlatCorr hv (record fs { floc = record (floc fs) { regs = dropScratch d (regs (floc fs)) } ; fpc = n }) s
sim-dead fs s n Input1 corr = sim-drop fs s s n Output corr (same-role s (role-of Output))
sim-dead fs s n Output corr = sim-drop fs s s n Input1 corr (same-role s (role-of Input1))
sim-dead fs s n (Gp i) corr =
  sim-drop (record fs { floc = record (floc fs) { regs = drop-bit (regs (floc fs)) Input1 } ; fpc = n }) s s n Output
    (sim-drop fs s s n Input1 corr (same-role s (role-of Input1))) (same-role s (role-of Output))

-- the constants: a tag, an int and a float literal (their encoding is the word
-- itself, D079/D113), a code address (D096: the resolved body index)
sim-load-tag : {hv : HeapView} (r : AbstractReg) (n : ℕ) (fs : FlatState) (s s' : State) → FlatCorr hv fs s
  → load-ok? ((s-tag n)) r (floc fs) ≡ true
  → SetsRole s s' (role-of r) n
  → FlatCorr hv (flat-exec-instr (instr-load (s-tag n) r) [] fs) s'
sim-load-tag {hv} r n fs s s' corr rg st = subst (λ z → FlatCorr hv z s') (sym (load-go (s-tag n) r fs rg)) (sim-set fs s s' (suc (fpc fs)) r (SV-Tag n) corr st refl)

sim-load-const : {hv : HeapView} (r : AbstractReg) (v : ℤ) (fs : FlatState) (s s' : State) → FlatCorr hv fs s
  → load-ok? ((s-const fits-int v)) r (floc fs) ≡ true
  → SetsRole s s' (role-of r) (lit-word (lit-value fits-int v))
  → FlatCorr hv (flat-exec-instr (instr-load (s-const fits-int v) r) [] fs) s'
sim-load-const {hv} r v fs s s' corr rg st = subst (λ z → FlatCorr hv z s') (sym (load-go (s-const fits-int v) r fs rg)) (sim-set fs s s' (suc (fpc fs)) r (SV-Lit fits-int (lit-value fits-int v)) corr st refl)

sim-load-const-float : {hv : HeapView} (r : AbstractReg) (v : Decimal) (fs : FlatState) (s s' : State) → FlatCorr hv fs s
  → load-ok? ((s-const fits-float v)) r (floc fs) ≡ true
  → SetsRole s s' (role-of r) (lit-word (lit-value fits-float v))
  → FlatCorr hv (flat-exec-instr (instr-load (s-const fits-float v) r) [] fs) s'
sim-load-const-float {hv} r v fs s s' corr rg st = subst (λ z → FlatCorr hv z s') (sym (load-go (s-const fits-float v) r fs rg)) (sim-set fs s s' (suc (fpc fs)) r (SV-Lit fits-float (lit-value fits-float v)) corr st refl)

sim-load-code-addr : {hv : HeapView} (r : AbstractReg) (n : LabelId) (j : ℕ) (fs : FlatState) (s s' : State) → FlatCorr hv fs s
  → load-ok? ((s-code n)) r (floc fs) ≡ true
  → caddr hv n ≡ j
  → SetsRole s s' (role-of r) j
  → FlatCorr hv (flat-exec-instr (instr-load (s-code n) r) [] fs) s'
sim-load-code-addr {hv} r n j fs s s' corr rg ceq st = subst (λ z → FlatCorr hv z s') (sym (load-go (s-code n) r fs rg)) (sim-set fs s s' (suc (fpc fs)) r (SV-Code n) corr st (sym ceq))

-- a slot of the current frame (`mov rax, [rsp + disp]`); the empty slot faults
-- (a residual of the run's soundness)
sim-load-slot : {hv : HeapView} (r : AbstractReg) (slot : Slot) (w : StoredValue FS) (fs : FlatState) (s s' : State) → FlatCorr hv fs s
  → load-ok? ((s-word (p-slot slot))) r (floc fs) ≡ true
  → slot < frame-slots (falloc fs)
  → stackMem (floc fs) (current-frame (falloc fs)) slot ≡ just w
  → SetsRole s s' (role-of r) (enc-sv hv w)
  → FlatCorr hv (flat-exec-instr (instr-load (s-word (p-slot slot)) r) [] fs) s'
sim-load-slot {hv} r slot w fs s s' corr rg lt st-eq st =
  subst (λ z → FlatCorr hv z s') (sym reduces) (sim-set fs s s' (suc (fpc fs)) r w corr st refl)
  where
    i = instr-load (s-word (p-slot slot)) r
    reduces : flat-exec-instr i [] fs ≡ record fs { floc = record (floc fs) { regs = writeReg (regs (floc fs)) r w } ; fpc = suc (fpc fs) }
    reduces = trans (straight-pass i fs (slot-ok-in i (floc fs) (falloc fs) refl lt)) (trans (load-go (s-word (p-slot slot)) r fs rg)
                (cong (λ mv → record fs { floc = exec-load-with-value r mv (floc fs) ; fpc = suc (fpc fs) }) st-eq))

-- a slot's address (plan 0.61: `lea rax, [rsp + disp]`; `sp-eq` anchors it)
sim-lea-slot : {hv : HeapView} (r : AbstractReg) (slot : Slot) (fs : FlatState) (s s' : State) → FlatCorr hv fs s
  → load-ok? ((s-addr-slot slot)) r (floc fs) ≡ true
  → slot < frame-slots (falloc fs)
  → SetsRole s s' (role-of r) (rreg s sp-reg + slot-to-disp slot)
  → FlatCorr hv (flat-exec-instr (instr-load (s-addr-slot slot) r) [] fs) s'
sim-lea-slot {hv} r slot fs s s' corr rg lt st =
  subst (λ z → FlatCorr hv z s') (sym (trans (straight-pass i fs (slot-ok-in i (floc fs) (falloc fs) refl lt)) (load-go (s-addr-slot slot) r fs rg)))
    (sim-set fs s s' (suc (fpc fs)) r (SV-Ptr (AtStack cf slot)) corr st addr-eq)
  where
    i = instr-load (s-addr-slot slot) r
    cf = current-frame (falloc fs)
    addr-eq : rreg s sp-reg + slot-to-disp slot ≡ slot-addr cf slot
    addr-eq = trans (cong (_+ slot-to-disp slot) (sp-eq corr))
                    (trans (cong (λ w → frame-base cf + slot * w) (sym word-eq))
                           (sym (slot-addr-linear cf slot)))

-- word k at a heap pointer in `r′` (`mov rax, [rdi + k·w]`)
sim-load-at : {hv : HeapView} (r′ r : AbstractReg) (k : ℕ) (hl : HeapLocation) (w : StoredValue FS) (fs : FlatState) (s s' : State) → FlatCorr hv fs s
  → load-ok? ((s-word (p-at r′ k))) r (floc fs) ≡ true
  → readReg (regs (floc fs)) r′ ≡ SV-Ptr (AtDynamic hl)
  → heapMem (floc fs) (offsetHL hl k) ≡ just w
  → SetsRole s s' (role-of r) (enc-sv hv w)
  → FlatCorr hv (flat-exec-instr (instr-load (s-word (p-at r′ k)) r) [] fs) s'
sim-load-at {hv} r′ r k hl w fs s s' corr rg i-eq h-eq st =
  subst (λ z → FlatCorr hv z s') (sym reduces) (sim-set fs s s' (suc (fpc fs)) r w corr st refl)
  where
    floc-eq : exec-load-at-resolved k r (frame-gate (falloc fs) k (sv-as-loc (readReg (regs (floc fs)) r′))) (floc fs)
              ≡ record (floc fs) { regs = writeReg (regs (floc fs)) r w }
    floc-eq = trans (cong (λ m → exec-load-at-resolved k r m (floc fs)) (cong (λ x → frame-gate (falloc fs) k (sv-as-loc x)) i-eq))
                    (cong (λ mv → exec-load-with-value r mv (floc fs)) h-eq)
    reduces : flat-exec-instr (instr-load (s-word (p-at r′ k)) r) [] fs ≡ record fs { floc = record (floc fs) { regs = writeReg (regs (floc fs)) r w } ; fpc = suc (fpc fs) }
    reduces = trans (load-go (s-word (p-at r′ k)) r fs rg) (cong (λ fl → record fs { floc = fl ; fpc = suc (fpc fs) }) floc-eq)

-- …through a stack pointer: the slot of its live window
sim-load-at-stack : {hv : HeapView} (r′ r : AbstractReg) (k : ℕ) (f : Frame) (j : Slot) (w : StoredValue FS) (fs : FlatState) (s s' : State) → FlatCorr hv fs s
  → load-ok? ((s-word (p-at r′ k))) r (floc fs) ≡ true
  → readReg (regs (floc fs)) r′ ≡ SV-Ptr (AtStack f j)
  → frame-gate (falloc fs) k (just (AtStack f j)) ≡ just (AtStack f j)
  → stackMem (floc fs) f (k + j) ≡ just w
  → SetsRole s s' (role-of r) (enc-sv hv w)
  → FlatCorr hv (flat-exec-instr (instr-load (s-word (p-at r′ k)) r) [] fs) s'
sim-load-at-stack {hv} r′ r k f j w fs s s' corr rg i-eq g h-eq st =
  subst (λ z → FlatCorr hv z s') (sym reduces) (sim-set fs s s' (suc (fpc fs)) r w corr st refl)
  where
    floc-eq : exec-load-at-resolved k r (frame-gate (falloc fs) k (sv-as-loc (readReg (regs (floc fs)) r′))) (floc fs)
              ≡ record (floc fs) { regs = writeReg (regs (floc fs)) r w }
    floc-eq = trans (cong (λ x → exec-load-at-resolved k r (frame-gate (falloc fs) k (sv-as-loc x)) (floc fs)) i-eq)
                (trans (cong (λ m → exec-load-at-resolved k r m (floc fs)) g)
                       (cong (λ mv → exec-load-with-value r mv (floc fs)) h-eq))
    reduces : flat-exec-instr (instr-load (s-word (p-at r′ k)) r) [] fs ≡ record fs { floc = record (floc fs) { regs = writeReg (regs (floc fs)) r w } ; fpc = suc (fpc fs) }
    reduces = trans (load-go (s-word (p-at r′ k)) r fs rg) (cong (λ fl → record fs { floc = fl ; fpc = suc (fpc fs) }) floc-eq)

-- plan 0.123 B.4 α: the ADDRESS of word k at a heap pointer
sim-addr-at : {hv : HeapView} (r′ r : AbstractReg) (k : ℕ) (hl : HeapLocation) (fs : FlatState) (s s' : State) → FlatCorr hv fs s
  → load-ok? ((s-addr-at r′ k)) r (floc fs) ≡ true
  → readReg (regs (floc fs)) r′ ≡ SV-Ptr (AtDynamic hl)
  → in-block? (block-size (falloc fs)) (AtDynamic (offsetHL hl k)) ≡ true
  → SetsRole s s' (role-of r) (enc-sv hv (SV-Ptr (AtDynamic (offsetHL hl k))))
  → FlatCorr hv (flat-exec-instr (instr-load (s-addr-at r′ k) r) [] fs) s'
sim-addr-at {hv} r′ r k hl fs s s' corr rg i-eq ib st =
  subst (λ z → FlatCorr hv z s') (sym reduces) (sim-set fs s s' (suc (fpc fs)) r p corr st refl)
  where
    p = SV-Ptr (AtDynamic (offsetHL hl k))
    floc-eq : exec-addr-at-resolved r (block-size (falloc fs)) k (heap-gate (sv-as-loc (readReg (regs (floc fs)) r′))) (floc fs)
              ≡ record (floc fs) { regs = writeReg (regs (floc fs)) r p }
    floc-eq = trans (cong (λ m → exec-addr-at-resolved r (block-size (falloc fs)) k m (floc fs)) (cong (λ x → heap-gate (sv-as-loc x)) i-eq))
                    (cong (λ b → exec-addr-in-block r b (AtDynamic (offsetHL hl k)) (floc fs)) ib)
    reduces : flat-exec-instr (instr-load (s-addr-at r′ k) r) [] fs ≡ record fs { floc = record (floc fs) { regs = writeReg (regs (floc fs)) r p } ; fpc = suc (fpc fs) }
    reduces = trans (load-go (s-addr-at r′ k) r fs rg) (cong (λ fl → record fs { floc = fl ; fpc = suc (fpc fs) }) floc-eq)

-- D470/D472: a word of the allocator record
sim-load-rec : {hv : HeapView} (r : AbstractReg) (k : ℕ) (w : StoredValue FS) (fs : FlatState) (s s' : State) → FlatCorr hv fs s
  → load-ok? ((s-word (p-rec k))) r (floc fs) ≡ true
  → heapMem (floc fs) (rec-cell k) ≡ just w
  → SetsRole s s' (role-of r) (enc-sv hv w)
  → FlatCorr hv (flat-exec-instr (instr-load (s-word (p-rec k)) r) [] fs) s'
sim-load-rec {hv} r k w fs s s' corr rg h-eq st =
  subst (λ z → FlatCorr hv z s') (sym reduces) (sim-set fs s s' (suc (fpc fs)) r w corr st refl)
  where
    floc-eq : ExecFinal.rec-load {FS} r k (rec-gate (falloc fs) k) (floc fs)
              ≡ record (floc fs) { regs = writeReg (regs (floc fs)) r w }
    floc-eq = trans (cong (λ m → ExecFinal.rec-load {FS} r k m (floc fs)) (rec-gate-open hv corr k))
                    (cong (λ mv → rec-load-value r mv (rdead (floc fs) k) (floc fs)) h-eq)
    reduces : flat-exec-instr (instr-load (s-word (p-rec k)) r) [] fs ≡ record fs { floc = record (floc fs) { regs = writeReg (regs (floc fs)) r w } ; fpc = suc (fpc fs) }
    reduces = trans (load-go (s-word (p-rec k)) r fs rg) (cong (λ fl → record fs { floc = fl ; fpc = suc (fpc fs) }) floc-eq)

-- D769: …a word stored dead: the machine register takes the word there
-- (`rdead-def`), its bit cleared
sim-load-rec-dead : {hv : HeapView} (r : AbstractReg) (k : ℕ) (fs : FlatState) (s s' : State) {w : Word} → FlatCorr hv fs s
  → load-ok? ((s-word (p-rec k))) r (floc fs) ≡ true
  → heapMem (floc fs) (rec-cell k) ≡ nothing
  → rdead (floc fs) k ≡ true
  → SetsRole s s' (role-of r) w
  → FlatCorr hv (flat-exec-instr (instr-load (s-word (p-rec k)) r) [] fs) s'
sim-load-rec-dead {hv} r k fs s s' corr rg h-eq d st =
  subst (λ z → FlatCorr hv z s') (sym reduces) (sim-drop fs s s' (suc (fpc fs)) r corr st)
  where
    floc-eq : ExecFinal.rec-load {FS} r k (rec-gate (falloc fs) k) (floc fs)
              ≡ record (floc fs) { regs = drop-bit (regs (floc fs)) r }
    floc-eq = trans (cong (λ m → ExecFinal.rec-load {FS} r k m (floc fs)) (rec-gate-open hv corr k))
                    (cong₂ (λ mv b → rec-load-value r mv b (floc fs)) h-eq d)
    reduces : flat-exec-instr (instr-load (s-word (p-rec k)) r) [] fs ≡ record fs { floc = record (floc fs) { regs = drop-bit (regs (floc fs)) r } ; fpc = suc (fpc fs) }
    reduces = trans (load-go (s-word (p-rec k)) r fs rg) (cong (λ fl → record fs { floc = fl ; fpc = suc (fpc fs) }) floc-eq)

-- a store into a slot of the current frame (`mov [rsp + disp], rax`). THE FRAME
-- DISCIPLINE (Plan 0.63, D085): the slot is inside the current frame's own
-- reservation (`windows-slot-store`); it aliases no live heap cell.
sim-store-slot : {hv : HeapView} (r : AbstractReg) (slot : Slot) (fs : FlatState) (s s' : State) → FlatCorr hv fs s
  → store-ok? r (p-slot slot) (floc fs) ≡ true
  → slot < frame-slots (falloc fs)
  → (∀ hl' → HDom hv hl' → (rreg s sp-reg + slot-to-disp slot ≡ haddr hv hl') → ⊥)
  → SetsMem s s' (rreg s sp-reg + slot-to-disp slot) (enc-sv hv (readReg (regs (floc fs)) r))
  → FlatCorr hv (flat-exec-instr (instr-store r (p-slot slot)) [] fs) s'
sim-store-slot {hv} r slot fs s s' corr rg slot<b disj sm =
  subst (λ z → FlatCorr hv z s') (sym (trans (straight-pass i fs (slot-ok-in i (floc fs) (falloc fs) refl slot<b)) (store-go r (p-slot slot) fs rg))) corr-clean
  where
    i = instr-store r (p-slot slot)
    base = rreg s sp-reg
    v  = readReg (regs (floc fs)) r
    cf = current-frame (falloc fs)
    sm-base : SetsMem s s' (frame-base cf + slot-to-disp slot) (enc-sv hv v)
    sm-base = subst (λ a → SetsMem s s' (a + slot-to-disp slot) (enc-sv hv v)) (sp-eq corr) sm
    corr-clean : FlatCorr hv (record fs { floc = store-place r (p-slot slot) (floc fs) (falloc fs) ; fpc = suc (fpc fs) }) s'
    corr-clean = record
      { gp-eq = mkeep-gp corr sm ; in1-eq = mkeep-in1 corr sm ; out-eq = mkeep-out corr sm
      ; clos-eq = mkeep-clos corr sm ; halt-eq = mkeep-halt corr sm ; sp-eq = mkeep-sp corr sm ; frontier-eq = mkeep-heap-reg corr sm ; dom-fresh = dom-fresh corr ; dom-written = dom-written corr ; dom-sized = dom-sized corr
      ; heap-eq = store-slot-heap-eq hv (base + slot-to-disp slot) (enc-sv hv v) s s' (floc fs)
                    sm (dom-written corr) (heap-eq corr) disj
      ; head-eq = mkeep-head corr sm
      ; lo-le = mkeep-lo-le corr sm
      ; stack-eq = windows-slot-store (floc fs) cf (frame-slots (falloc fs))
                     slot v (lo hv) (saved-frames (falloc fs)) sm-base slot<b (stack-eq corr)
      ; lim-eq = mkeep-lim corr sm (sp-above corr (slot-to-disp slot)) ; rdead-def = mkeep-dead corr sm }

-- D818: a heap write or forget at one cell, read at that cell and at another
write-hit-hl : ∀ (m : HeapMem FS) hl v → writeHeapMem m hl v hl ≡ just v
write-hit-hl m hl v = go (hl ≟HL hl)
  where
    go : (d : Dec (hl ≡ hl)) → writeHeapMem-aux d (m hl) v ≡ just v
    go (yes _) = refl
    go (no ne) = ⊥-elim (ne refl)

write-miss-hl : ∀ (m : HeapMem FS) hl v hl′ → ¬ (hl ≡ hl′) → writeHeapMem m hl v hl′ ≡ m hl′
write-miss-hl m hl v hl′ ne = go (hl ≟HL hl′)
  where
    go : (d : Dec (hl ≡ hl′)) → writeHeapMem-aux d (m hl′) v ≡ m hl′
    go (yes e) = ⊥-elim (ne e)
    go (no _)  = refl

forget-hit-hl : ∀ (m : HeapMem FS) hl → forgetHeapMem m hl hl ≡ nothing
forget-hit-hl m hl = go (hl ≟HL hl)
  where
    go : (d : Dec (hl ≡ hl)) → forgetHeapMem-aux d (m hl) ≡ nothing
    go (yes _) = refl
    go (no ne) = ⊥-elim (ne refl)

forget-miss-hl : ∀ (m : HeapMem FS) hl hl′ → ¬ (hl ≡ hl′) → forgetHeapMem m hl hl′ ≡ m hl′
forget-miss-hl m hl hl′ ne = go (hl ≟HL hl′)
  where
    go : (d : Dec (hl ≡ hl′)) → forgetHeapMem-aux d (m hl′) ≡ m hl′
    go (yes e) = ⊥-elim (ne e)
    go (no _)  = refl

private
  nothing≢just : ∀ {A : Set} {a : A} → nothing ≡ just a → ⊥
  nothing≢just ()

  just-inj : ∀ {A : Set} {a b : A} → just a ≡ just b → a ≡ b
  just-inj refl = refl

-- a store at word k of a heap pointer in `r′`
sim-store-at : {hv : HeapView} (r r′ : AbstractReg) (k : ℕ) (hl : HeapLocation) (fs : FlatState) (s s' : State) → FlatCorr hv fs s
  → store-ok? r (p-at r′ k) (floc fs) ≡ true
  → readReg (regs (floc fs)) r′ ≡ SV-Ptr (AtDynamic hl)
  → HDom hv (offsetHL hl k)
  → in-block? (live-size (falloc fs)) (AtDynamic (offsetHL hl k)) ≡ true
  → writeLoc (floc fs) (AtDynamic (offsetHL hl k)) (readReg (regs (floc fs)) r)
    ≡ writeLocToHeap (floc fs) (offsetHL hl k) (readReg (regs (floc fs)) r)
  → InMem (offsetHL hl k)
  → SetsMem s s' (haddr hv (offsetHL hl k)) (enc-sv hv (readReg (regs (floc fs)) r))
  → FlatCorr hv (flat-exec-instr (instr-store r (p-at r′ k)) [] fs) s'
sim-store-at {hv} r r′ k hl fs s s' corr rg i-eq live guard-ib guard imk sm =
  subst (λ z → FlatCorr hv z s') (sym reduces) corr-clean
  where
    v = readReg (regs (floc fs)) r
    bs = live-size (falloc fs)
    cleanFlat : FlatState
    cleanFlat = record fs { floc = writeLocToHeap (floc fs) (offsetHL hl k) v ; fpc = suc (fpc fs) }
    floc-eq : exec-store-at-resolved bs k (frame-gate (falloc fs) k (sv-as-loc (readReg (regs (floc fs)) r′))) v (floc fs)
              ≡ writeLocToHeap (floc fs) (offsetHL hl k) v
    floc-eq = trans (cong (λ m → exec-store-at-resolved bs k m v (floc fs)) (cong (λ x → frame-gate (falloc fs) k (sv-as-loc x)) i-eq))
                    (trans (cong (λ b → exec-store-in-block b (AtDynamic (offsetHL hl k)) v (floc fs)) guard-ib) guard)
    reduces : flat-exec-instr (instr-store r (p-at r′ k)) [] fs ≡ cleanFlat
    reduces = trans (store-go r (p-at r′ k) fs rg) (cong (λ fl → record fs { floc = fl ; fpc = suc (fpc fs) }) floc-eq)
    corr-clean : FlatCorr hv cleanFlat s'
    corr-clean = record
      { gp-eq = mkeep-gp corr sm ; in1-eq = mkeep-in1 corr sm ; out-eq = mkeep-out corr sm
      ; clos-eq = mkeep-clos corr sm ; halt-eq = mkeep-halt corr sm ; sp-eq = mkeep-sp corr sm ; frontier-eq = mkeep-heap-reg corr sm ; dom-fresh = dom-fresh corr
      ; dom-written = store-dom-written hv (offsetHL hl k) v (floc fs) live (dom-written corr)
      ; dom-sized = dom-sized corr
      ; heap-eq = store-heap-eq hv (offsetHL hl k) v s s' (floc fs) sm live (dom-written corr) (heap-eq corr)
      ; head-eq = λ on e → mkeep-head corr sm on (trans (sym (write-miss-hl (heapMem (floc fs)) (offsetHL hl k) v hd-cell (imk on))) e)
      ; lo-le = mkeep-lo-le corr sm
      ; stack-eq = windows-heap-store (offsetHL hl k) (enc-sv hv v) live corr sm
      ; lim-eq = mkeep-lim corr sm (dom-above hv live) ; rdead-def = mkeep-dead corr sm }

-- D813: THE CHAIN'S LINK, `l-link r w` — the record's word `w` (the free list's head) into the link word of the
-- cell `r` points at. A run that does not fault (`LinkOK`, from the step's no-fault) read a written word, through a
-- readable register holding a heap pointer, into a cell of its block.
data LinkOK (fs : FlatState) (r : AbstractReg) (w : ℕ) : Set where
  link-ok : ∀ hl v → heapMem (floc fs) (rec-cell w) ≡ just v → reg-rd (floc fs) r ≡ true
          → readReg (regs (floc fs)) r ≡ SV-Ptr (AtDynamic hl)
          → in-block? (live-size (falloc fs)) (AtDynamic (offsetHL hl 0)) ≡ true → LinkOK fs r w

link-view : ∀ {hv : HeapView} {fs : FlatState} {s : State} → FlatCorr hv fs s → ∀ r w
          → LocState.faulted (floc (straight-go (instr-list (l-link r w)) fs)) ≡ false → LinkOK fs r w
link-view {hv} {fs} corr r w nf =
  g1 (heapMem (floc fs) (rec-cell w)) refl
     (subst (λ m → LocState.faulted (AbstractExec.linkRec {FS} r w m (floc fs) bs) ≡ false) (rec-gate-open hv corr w) nf)
  where
    bs = live-size (falloc fs)
    g4 : ∀ hl v → heapMem (floc fs) (rec-cell w) ≡ just v → reg-rd (floc fs) r ≡ true → readReg (regs (floc fs)) r ≡ SV-Ptr (AtDynamic hl)
       → ∀ b → in-block? bs (AtDynamic (offsetHL hl 0)) ≡ b
       → LocState.faulted (exec-store-in-block b (AtDynamic (offsetHL hl 0)) v (floc fs)) ≡ false → LinkOK fs r w
    g4 hl v e er ex true  eb _  = link-ok hl v e er ex eb
    g4 hl v e er ex false eb ()
    g3 : ∀ v → heapMem (floc fs) (rec-cell w) ≡ just v → reg-rd (floc fs) r ≡ true → ∀ x → readReg (regs (floc fs)) r ≡ x
       → LocState.faulted (exec-store-at-resolved bs 0 (heap-gate (sv-as-loc x)) v (floc fs)) ≡ false → LinkOK fs r w
    g3 v e er (SV-Ptr (AtDynamic hl)) ex nf′ = g4 hl v e er ex (in-block? bs (AtDynamic (offsetHL hl 0))) refl nf′
    g3 v e er (SV-Ptr (AtStack _ _))  ex ()
    g3 v e er (SV-Tag _)              ex ()
    g3 v e er (SV-Lit _ _)            ex ()
    g3 v e er (SV-Code _)             ex ()
    g2 : ∀ v → heapMem (floc fs) (rec-cell w) ≡ just v → ∀ b → reg-rd (floc fs) r ≡ b
       → LocState.faulted (AbstractExec.reg-guard {FS} b (floc fs)
           (exec-store-at-resolved bs 0 (heap-gate (sv-as-loc (readReg (regs (floc fs)) r))) v (floc fs))) ≡ false → LinkOK fs r w
    g2 v e true  er nf′ = g3 v e er (readReg (regs (floc fs)) r) refl nf′
    g2 v e false er ()
    g1 : ∀ mv → heapMem (floc fs) (rec-cell w) ≡ mv → LocState.faulted (AbstractExec.linkVal {FS} r mv (floc fs) bs) ≡ false → LinkOK fs r w
    g1 (just v) e nf′ = g2 v e (reg-rd (floc fs) r) refl nf′
    g1 nothing  e ()

-- a cell its block's live size admits is within the block
live-sized : ∀ (fs : FlatState) hl → in-block? (live-size (falloc fs)) (AtDynamic hl) ≡ true
           → heap-offset hl < block-size (falloc fs) (ref-id (heap-ref hl))
live-sized fs hl ib = go (AllocState.freed (falloc fs) (ref-id (heap-ref hl))) ib
  where
    go : ∀ b → (heap-offset hl <ᵇ (if b then 0 else block-size (falloc fs) (ref-id (heap-ref hl)))) ≡ true
       → heap-offset hl < block-size (falloc fs) (ref-id (heap-ref hl))
    go true  ()
    go false e = <ᵇ⇒< (heap-offset hl) _ (subst T (sym e) tt)

sim-link : {hv : HeapView} (r : AbstractReg) (w : ℕ) (hl : HeapLocation) (v : StoredValue FS) (fs : FlatState) (s s' : State)
  → FlatCorr hv fs s
  → gate-ok (instr-list (l-link r w)) (floc fs) (falloc fs) ≡ true
  → heapMem (floc fs) (rec-cell w) ≡ just v
  → reg-rd (floc fs) r ≡ true
  → readReg (regs (floc fs)) r ≡ SV-Ptr (AtDynamic hl)
  → in-block? (live-size (falloc fs)) (AtDynamic (offsetHL hl 0)) ≡ true
  → SetsMem s s' (haddr hv (offsetHL hl 0)) (enc-sv hv v)
  → FlatCorr hv (flat-exec-instr (instr-list (l-link r w)) [] fs) s'
sim-link {hv} r w hl v fs s s' corr g e er ex ib sm =
  subst (λ z → FlatCorr hv z s') (sym reduces) corr-clean
  where
    c = offsetHL hl 0
    bs = live-size (falloc fs)
    live = dom-sized corr c (live-sized fs c ib)
    imk = live-inmem corr c ib
    cleanFlat : FlatState
    cleanFlat = record fs { floc = writeLocToHeap (floc fs) c v ; fpc = suc (fpc fs) }
    wl : ∀ (x : StoredValue FS) → writeLoc (floc fs) (AtDynamic c) x ≡ writeLocToHeap (floc fs) c x
    wl (SV-Ptr (AtStack _ _))  = refl
    wl (SV-Ptr (AtDynamic _))  = refl
    wl (SV-Tag _)              = refl
    wl (SV-Lit _ _)            = refl
    wl (SV-Code _)             = refl
    floc-eq : AbstractExec.linkRec {FS} r w (rec-gate (falloc fs) w) (floc fs) bs ≡ writeLocToHeap (floc fs) c v
    floc-eq = trans (cong (λ m → AbstractExec.linkRec {FS} r w m (floc fs) bs) (rec-gate-open hv corr w))
             (trans (cong (λ mv → AbstractExec.linkVal {FS} r mv (floc fs) bs) e)
             (trans (cong (λ b → AbstractExec.reg-guard {FS} b (floc fs)
                                   (exec-store-at-resolved bs 0 (heap-gate (sv-as-loc (readReg (regs (floc fs)) r))) v (floc fs))) er)
             (trans (cong (λ x → exec-store-at-resolved bs 0 (heap-gate (sv-as-loc x)) v (floc fs)) ex)
             (trans (cong (λ b → exec-store-in-block b (AtDynamic c) v (floc fs)) ib)
                    (wl v)))))
    reduces : flat-exec-instr (instr-list (l-link r w)) [] fs ≡ cleanFlat
    reduces = trans (straight-pass (instr-list (l-link r w)) fs g) (cong (λ fl → record fs { floc = fl ; fpc = suc (fpc fs) }) floc-eq)
    corr-clean : FlatCorr hv cleanFlat s'
    corr-clean = record
      { gp-eq = mkeep-gp corr sm ; in1-eq = mkeep-in1 corr sm ; out-eq = mkeep-out corr sm
      ; clos-eq = mkeep-clos corr sm ; halt-eq = mkeep-halt corr sm ; sp-eq = mkeep-sp corr sm ; frontier-eq = mkeep-heap-reg corr sm ; dom-fresh = dom-fresh corr
      ; dom-written = store-dom-written hv c v (floc fs) live (dom-written corr)
      ; dom-sized = dom-sized corr
      ; heap-eq = store-heap-eq hv c v s s' (floc fs) sm live (dom-written corr) (heap-eq corr)
      ; head-eq = λ on e′ → mkeep-head corr sm on (trans (sym (write-miss-hl (heapMem (floc fs)) c v hd-cell (imk on))) e′)
      ; lo-le = mkeep-lo-le corr sm
      ; stack-eq = windows-heap-store c (enc-sv hv v) live corr sm
      ; lim-eq = mkeep-lim corr sm (dom-above hv live) ; rdead-def = mkeep-dead corr sm }

-- …through a stack pointer: into the slot of its live window
sim-store-at-stack : {hv : HeapView} (r r′ : AbstractReg) (k : ℕ) (f : Frame) (j : Slot) (fs : FlatState) (s s' : State) → FlatCorr hv fs s
  → store-ok? r (p-at r′ k) (floc fs) ≡ true
  → readReg (regs (floc fs)) r′ ≡ SV-Ptr (AtStack f j)
  → frame-gate (falloc fs) k (just (AtStack f j)) ≡ just (AtStack f j)
  → SetsMem s s' (frame-base f + slot-to-disp (k + j)) (enc-sv hv (readReg (regs (floc fs)) r))
  → FlatCorr hv (flat-exec-instr (instr-store r (p-at r′ k)) [] fs) s'
sim-store-at-stack {hv} r r′ k f j fs s s' corr rg i-eq g sm-base =
  subst (λ z → FlatCorr hv z s') (sym reduces) corr-clean
  where
    v = readReg (regs (floc fs)) r
    bs = live-size (falloc fs)
    win = gate-win (falloc fs) k f j g
    cleanFlat : FlatState
    cleanFlat = record fs { floc = writeLoc (floc fs) (AtStack f (k + j)) v ; fpc = suc (fpc fs) }
    floc-eq : exec-store-at-resolved bs k (frame-gate (falloc fs) k (sv-as-loc (readReg (regs (floc fs)) r′))) v (floc fs)
              ≡ writeLoc (floc fs) (AtStack f (k + j)) v
    floc-eq = trans (cong (λ x → exec-store-at-resolved bs k (frame-gate (falloc fs) k (sv-as-loc x)) v (floc fs)) i-eq)
                    (cong (λ m → exec-store-at-resolved bs k m v (floc fs)) g)
    reduces : flat-exec-instr (instr-store r (p-at r′ k)) [] fs ≡ cleanFlat
    reduces = trans (store-go r (p-at r′ k) fs rg) (cong (λ fl → record fs { floc = fl ; fpc = suc (fpc fs) }) floc-eq)
    corr-clean : FlatCorr hv cleanFlat s'
    corr-clean = record
      { gp-eq = mkeep-gp corr sm-base ; in1-eq = mkeep-in1 corr sm-base ; out-eq = mkeep-out corr sm-base
      ; clos-eq = mkeep-clos corr sm-base ; halt-eq = mkeep-halt corr sm-base ; sp-eq = mkeep-sp corr sm-base ; frontier-eq = mkeep-heap-reg corr sm-base ; dom-fresh = dom-fresh corr ; dom-written = dom-written corr ; dom-sized = dom-sized corr
      ; heap-eq = store-slot-heap-eq hv (frame-base f + slot-to-disp (k + j)) (enc-sv hv v) s s' (floc fs)
                    sm-base (dom-written corr) (heap-eq corr) (λ hl d e → stack-above-heap f (k + j) corr win hl d e)
      ; head-eq = mkeep-head corr sm-base
      ; lo-le = mkeep-lo-le corr sm-base
      ; stack-eq = windows-store-in (floc fs) (lo hv) (frames-of (falloc fs)) f (k + j) v win sm-base (stack-eq corr)
      ; lim-eq = mkeep-lim corr sm-base (window-above-base f (k + j) corr win) ; rdead-def = mkeep-dead corr sm-base }

-- a word `v` in the record's word `k`, the memory written there: the correspondence after (a register's store,
-- `sim-store-rec`; a list's head moved on, `sim-next`)
rec-put-corr : {hv : HeapView} (k : ℕ) (v : StoredValue FS) (fs : FlatState) (s s' : State) → FlatCorr hv fs s
  → RecW k → InMem (rec-cell k) → SetsMem s s' (haddr hv (rec-cell k)) (enc-sv hv v)
  → FlatCorr hv (record fs { floc = writeLocToHeap (floc fs) (rec-cell k) v ; fpc = suc (fpc fs) }) s'
rec-put-corr {hv} k v fs s s' corr lt imk sm = record
  { gp-eq = mkeep-gp corr sm ; in1-eq = mkeep-in1 corr sm ; out-eq = mkeep-out corr sm
  ; clos-eq = mkeep-clos corr sm ; halt-eq = mkeep-halt corr sm ; sp-eq = mkeep-sp corr sm ; frontier-eq = mkeep-heap-reg corr sm ; dom-fresh = dom-fresh corr
  ; dom-written = store-dom-written hv (rec-cell k) v (floc fs) live (dom-written corr)
  ; dom-sized = dom-sized corr
  ; heap-eq = store-heap-eq hv (rec-cell k) v s s' (floc fs) sm live (dom-written corr) (heap-eq corr)
  ; head-eq = λ on e → mkeep-head corr sm on (trans (sym (write-miss-hl (heapMem (floc fs)) (rec-cell k) v hd-cell (imk on))) e)
  ; lo-le = mkeep-lo-le corr sm
  ; stack-eq = windows-heap-store (rec-cell k) (enc-sv hv v) live corr sm
  ; lim-eq = mkeep-lim corr sm (dom-above hv live) ; rdead-def = mkeep-dead corr sm }
  where live = rec-dom hv k lt

-- …the head's, where the arch keeps it in a register: the role's register written (D818)
rec-put-corr-hd : {hv : HeapView} (v : StoredValue FS) (fs : FlatState) (s s' : State) → FlatCorr hv fs s → T hd-on
  → RecW hd-word → SetsRole s s' role-hd (enc-sv hv v)
  → FlatCorr hv (record fs { floc = writeLocToHeap (floc fs) hd-cell v ; fpc = suc (fpc fs) }) s'
rec-put-corr-hd {hv} v fs s s' corr on lt st = record
  { gp-eq = keep-gp corr st (λ i ()) ; in1-eq = keep-in1 corr st (λ ()) ; out-eq = keep-out corr st (λ ())
  ; clos-eq = keep-clos corr st (λ ()) ; halt-eq = keep-halt corr st ; sp-eq = keep-sp corr st (λ ())
  ; frontier-eq = keep-heap-reg corr st (λ ()) ; dom-fresh = dom-fresh corr
  ; dom-written = store-dom-written hv hd-cell v (floc fs) (rec-dom hv hd-word lt) (dom-written corr)
  ; dom-sized = dom-sized corr
  ; heap-eq = λ hl im e → keep-heap corr st hl im (trans (sym (write-miss-hl (heapMem (floc fs)) hd-cell v hl (λ q → im on (sym q)))) e)
  ; head-eq = λ _ e → trans (at-role st) (cong (enc-sv hv) (just-inj (trans (sym (write-hit-hl (heapMem (floc fs)) hd-cell v)) e)))
  ; lo-le = keep-lo-le corr st (λ ()) ; stack-eq = keep-stack corr st ; lim-eq = keep-lim corr st
  ; rdead-def = keep-dead corr st }

-- D470/D472: a store into a word of the allocator record
sim-store-rec : {hv : HeapView} (r : AbstractReg) (k : ℕ) (fs : FlatState) (s s' : State) → FlatCorr hv fs s
  → store-ok? r (p-rec k) (floc fs) ≡ true
  → reg-ok (regs (floc fs)) r ≡ true
  → RecW k
  → InMem (rec-cell k)
  → writeLoc (floc fs) (AtDynamic (rec-cell k)) (readReg (regs (floc fs)) r)
    ≡ writeLocToHeap (floc fs) (rec-cell k) (readReg (regs (floc fs)) r)
  → SetsMem s s' (haddr hv (rec-cell k)) (enc-sv hv (readReg (regs (floc fs)) r))
  → FlatCorr hv (flat-exec-instr (instr-store r (p-rec k)) [] fs) s'
sim-store-rec {hv} r k fs s s' corr rg ok lt imk guard sm =
  subst (λ z → FlatCorr hv z s') (sym reduces) corr-clean
  where
    v = readReg (regs (floc fs)) r
    cleanFlat : FlatState
    cleanFlat = record fs { floc = writeLocToHeap (floc fs) (rec-cell k) v ; fpc = suc (fpc fs) }
    floc-eq : ExecFinal.rec-store {FS} k (rec-gate (falloc fs) k) (reg-ok (regs (floc fs)) r) v (floc fs) ≡ writeLocToHeap (floc fs) (rec-cell k) v
    floc-eq = trans (cong (λ b → ExecFinal.rec-store {FS} k (rec-gate (falloc fs) k) b v (floc fs)) ok)
                (trans (cong (λ m → exec-store-via-resolved m v (floc fs)) (rec-gate-open hv corr k)) guard)
    reduces : flat-exec-instr (instr-store r (p-rec k)) [] fs ≡ cleanFlat
    reduces = trans (store-go r (p-rec k) fs rg) (cong (λ fl → record fs { floc = fl ; fpc = suc (fpc fs) }) floc-eq)
    corr-clean : FlatCorr hv cleanFlat s'
    corr-clean = rec-put-corr k v fs s s' corr lt imk sm

-- D769: …a register not written: the arch stores its word, whatever it is, and
-- the abstract record word holds none, stored dead (`rdead`, `RecDef`)
sim-store-rec-dead : {hv : HeapView} (r : AbstractReg) (k : ℕ) (fs : FlatState) (s s' : State) {w : Word} → FlatCorr hv fs s
  → store-ok? r (p-rec k) (floc fs) ≡ true
  → reg-ok (regs (floc fs)) r ≡ false
  → RecW k
  → InMem (rec-cell k)
  → SetsMem s s' (haddr hv (rec-cell k)) w
  → FlatCorr hv (flat-exec-instr (instr-store r (p-rec k)) [] fs) s'
sim-store-rec-dead {hv} r k fs s s' {w} corr rg nok lt imk sm =
  subst (λ z → FlatCorr hv z s') (sym reduces) corr-clean
  where
    live = rec-dom hv k lt
    v = readReg (regs (floc fs)) r
    deadFlat : FlatState
    deadFlat = record fs { floc = record (floc fs) { heapMem = forgetHeapMem (heapMem (floc fs)) (rec-cell k) ; rdead = gp-upd k true (rdead (floc fs)) } ; fpc = suc (fpc fs) }
    floc-eq : ExecFinal.rec-store {FS} k (rec-gate (falloc fs) k) (reg-ok (regs (floc fs)) r) v (floc fs) ≡ floc deadFlat
    floc-eq = trans (cong (λ b → ExecFinal.rec-store {FS} k (rec-gate (falloc fs) k) b v (floc fs)) nok)
                    (cong (λ m → rec-forget k m (floc fs)) (rec-gate-open hv corr k))
    reduces : flat-exec-instr (instr-store r (p-rec k)) [] fs ≡ deadFlat
    reduces = trans (store-go r (p-rec k) fs rg) (cong (λ fl → record fs { floc = fl ; fpc = suc (fpc fs) }) floc-eq)
    at-rec : readMem (memory s') (heap-base + k * slot-size) ≡ just w
    at-rec = subst (λ a → readMem (memory s') a ≡ just w) (rec-cell-addr hv k live) (at-addr sm)
    dd : ∀ k′ → InMem (rec-cell k′) → gp-upd k true (rdead (floc fs)) k′ ≡ true → RecDef (memory s') k′
    dd k′ im e = by (k′ ≟ k)
      where
        by : Dec (k′ ≡ k) → RecDef (memory s') k′
        by (yes refl) = lt , w , at-rec
        by (no ne)    = mkeep-dead corr sm k′ im (trans (sym (gp-upd-other k k′ true (rdead (floc fs)) ne)) e)
    corr-clean : FlatCorr hv deadFlat s'
    corr-clean = record
      { gp-eq = mkeep-gp corr sm ; in1-eq = mkeep-in1 corr sm ; out-eq = mkeep-out corr sm
      ; clos-eq = mkeep-clos corr sm ; halt-eq = mkeep-halt corr sm ; sp-eq = mkeep-sp corr sm ; frontier-eq = mkeep-heap-reg corr sm ; dom-fresh = dom-fresh corr
      ; dom-written = forget-dom-written hv (rec-cell k) (floc fs) (dom-written corr)
      ; dom-sized = dom-sized corr
      ; heap-eq = forget-heap-eq hv (rec-cell k) s s' (floc fs) sm live (dom-written corr) (heap-eq corr)
      ; head-eq = λ on e → mkeep-head corr sm on (trans (sym (forget-miss-hl (heapMem (floc fs)) (rec-cell k) hd-cell (imk on))) e)
      ; lo-le = mkeep-lo-le corr sm
      ; stack-eq = windows-heap-store (rec-cell k) w live corr sm
      ; lim-eq = mkeep-lim corr sm (dom-above hv live) ; rdead-def = dd }

------------------------------------------------------------------------
-- D818: THE HEAD WORD WHERE THE ARCH KEEPS IT IN A REGISTER (`hd-on`): its store is a write of the role's register
-- (`SetsRole … role-hd`), memory untouched; written, the register holds the word's encoding; unwritten (D769),
-- some word, the abstract word forgotten and marked dead
------------------------------------------------------------------------
sim-store-rec-hd : {hv : HeapView} (r : AbstractReg) (fs : FlatState) (s s' : State) → FlatCorr hv fs s → T hd-on
  → store-ok? r (p-rec hd-word) (floc fs) ≡ true
  → reg-ok (regs (floc fs)) r ≡ true
  → RecW hd-word
  → writeLoc (floc fs) (AtDynamic hd-cell) (readReg (regs (floc fs)) r) ≡ writeLocToHeap (floc fs) hd-cell (readReg (regs (floc fs)) r)
  → SetsRole s s' role-hd (enc-sv hv (readReg (regs (floc fs)) r))
  → FlatCorr hv (flat-exec-instr (instr-store r (p-rec hd-word)) [] fs) s'
sim-store-rec-hd {hv} r fs s s' corr on rg ok lt guard st =
  subst (λ z → FlatCorr hv z s') (sym reduces) corr-clean
  where
    v = readReg (regs (floc fs)) r
    cleanFlat : FlatState
    cleanFlat = record fs { floc = writeLocToHeap (floc fs) hd-cell v ; fpc = suc (fpc fs) }
    floc-eq : ExecFinal.rec-store {FS} hd-word (rec-gate (falloc fs) hd-word) (reg-ok (regs (floc fs)) r) v (floc fs) ≡ writeLocToHeap (floc fs) hd-cell v
    floc-eq = trans (cong (λ b → ExecFinal.rec-store {FS} hd-word (rec-gate (falloc fs) hd-word) b v (floc fs)) ok)
                (trans (cong (λ m → exec-store-via-resolved m v (floc fs)) (rec-gate-open hv corr hd-word)) guard)
    reduces : flat-exec-instr (instr-store r (p-rec hd-word)) [] fs ≡ cleanFlat
    reduces = trans (store-go r (p-rec hd-word) fs rg) (cong (λ fl → record fs { floc = fl ; fpc = suc (fpc fs) }) floc-eq)
    corr-clean : FlatCorr hv cleanFlat s'
    corr-clean = rec-put-corr-hd v fs s s' corr on lt st

sim-store-rec-hd-dead : {hv : HeapView} (r : AbstractReg) (fs : FlatState) (s s' : State) {w : Word} → FlatCorr hv fs s → T hd-on
  → store-ok? r (p-rec hd-word) (floc fs) ≡ true
  → reg-ok (regs (floc fs)) r ≡ false
  → SetsRole s s' role-hd w
  → FlatCorr hv (flat-exec-instr (instr-store r (p-rec hd-word)) [] fs) s'
sim-store-rec-hd-dead {hv} r fs s s' {w} corr on rg nok st =
  subst (λ z → FlatCorr hv z s') (sym reduces) corr-clean
  where
    k = hd-word
    v = readReg (regs (floc fs)) r
    deadFlat : FlatState
    deadFlat = record fs { floc = record (floc fs) { heapMem = forgetHeapMem (heapMem (floc fs)) hd-cell ; rdead = gp-upd k true (rdead (floc fs)) } ; fpc = suc (fpc fs) }
    floc-eq : ExecFinal.rec-store {FS} k (rec-gate (falloc fs) k) (reg-ok (regs (floc fs)) r) v (floc fs) ≡ floc deadFlat
    floc-eq = trans (cong (λ b → ExecFinal.rec-store {FS} k (rec-gate (falloc fs) k) b v (floc fs)) nok)
                    (cong (λ m → rec-forget k m (floc fs)) (rec-gate-open hv corr k))
    reduces : flat-exec-instr (instr-store r (p-rec k)) [] fs ≡ deadFlat
    reduces = trans (store-go r (p-rec k) fs rg) (cong (λ fl → record fs { floc = fl ; fpc = suc (fpc fs) }) floc-eq)
    corr-clean : FlatCorr hv deadFlat s'
    corr-clean = record
      { gp-eq = keep-gp corr st (λ i ()) ; in1-eq = keep-in1 corr st (λ ()) ; out-eq = keep-out corr st (λ ())
      ; clos-eq = keep-clos corr st (λ ()) ; halt-eq = keep-halt corr st ; sp-eq = keep-sp corr st (λ ())
      ; frontier-eq = keep-heap-reg corr st (λ ()) ; dom-fresh = dom-fresh corr
      ; dom-written = forget-dom-written hv hd-cell (floc fs) (dom-written corr)
      ; dom-sized = dom-sized corr
      ; heap-eq = λ hl im e → keep-heap corr st hl im (trans (sym (forget-miss-hl (heapMem (floc fs)) hd-cell hl (λ q → im on (sym q)))) e)
      ; head-eq = λ _ e → ⊥-elim (nothing≢just (trans (sym (forget-hit-hl (heapMem (floc fs)) hd-cell)) e))
      ; lo-le = keep-lo-le corr st (λ ()) ; stack-eq = keep-stack corr st ; lim-eq = keep-lim corr st
      ; rdead-def = λ k′ im e → keep-dead corr st k′ im
                      (trans (sym (gp-upd-other k k′ true (rdead (floc fs)) (λ q → im on (cong (heap-loc (mkHeapRef 0)) q)))) e) }

------------------------------------------------------------------------
-- ★ (plan 0.159, the hand-gap sweep S3) A LIST'S HEAD MOVED ON, `l-next r w`: the link word of the block `r` points at
-- into the record's word `w`. A step that does not fault (`NextOK`) read a written link through a readable register
-- holding a heap pointer.
------------------------------------------------------------------------
data NextOK (fs : FlatState) (r : AbstractReg) : Set where
  next-ok : ∀ hl v → reg-rd (floc fs) r ≡ true → readReg (regs (floc fs)) r ≡ SV-Ptr (AtDynamic hl)
          → heapMem (floc fs) (offsetHL hl 0) ≡ just v → NextOK fs r

next-view : ∀ {hv : HeapView} {fs : FlatState} {s : State} → FlatCorr hv fs s → ∀ r w
          → LocState.faulted (floc (straight-go (instr-list (l-next r w)) fs)) ≡ false → NextOK fs r
next-view {hv} {fs} corr r w nf =
  g1 (reg-rd (floc fs) r) refl (subst (λ m → LocState.faulted (AbstractExec.nextRec {FS} r m (floc fs)) ≡ false) (rec-gate-open hv corr w) nf)
  where
    G = just (AtDynamic (rec-cell w))
    g3 : ∀ hl → reg-rd (floc fs) r ≡ true → readReg (regs (floc fs)) r ≡ SV-Ptr (AtDynamic hl) → ∀ mv → heapMem (floc fs) (offsetHL hl 0) ≡ mv
       → LocState.faulted (AbstractExec.nextVal {FS} G mv (floc fs)) ≡ false → NextOK fs r
    g3 hl er ex (just v) e _  = next-ok hl v er ex e
    g3 hl er ex nothing  e ()
    g2 : reg-rd (floc fs) r ≡ true → ∀ x → readReg (regs (floc fs)) r ≡ x
       → LocState.faulted (AbstractExec.nextAt {FS} G (heap-gate (sv-as-loc x)) (floc fs)) ≡ false → NextOK fs r
    g2 er (SV-Ptr (AtDynamic hl)) ex nf′ = g3 hl er ex (heapMem (floc fs) (offsetHL hl 0)) refl nf′
    g2 er (SV-Ptr (AtStack _ _))  ex ()
    g2 er (SV-Tag _)              ex ()
    g2 er (SV-Lit _ _)            ex ()
    g2 er (SV-Code _)             ex ()
    g1 : ∀ b → reg-rd (floc fs) r ≡ b
       → LocState.faulted (AbstractExec.reg-guard {FS} b (floc fs) (AbstractExec.nextAt {FS} G (heap-gate (sv-as-loc (readReg (regs (floc fs)) r))) (floc fs))) ≡ false
       → NextOK fs r
    g1 true  er nf′ = g2 er (readReg (regs (floc fs)) r) refl nf′
    g1 false er ()

-- the step: the link's word in the record's word
next-is : ∀ {hv : HeapView} {fs : FlatState} {s : State} → FlatCorr hv fs s → ∀ r w hl v
  → gate-ok (instr-list (l-next r w)) (floc fs) (falloc fs) ≡ true
  → reg-rd (floc fs) r ≡ true → readReg (regs (floc fs)) r ≡ SV-Ptr (AtDynamic hl) → heapMem (floc fs) (offsetHL hl 0) ≡ just v
  → flat-exec-instr (instr-list (l-next r w)) [] fs ≡ record fs { floc = writeLocToHeap (floc fs) (rec-cell w) v ; fpc = suc (fpc fs) }
next-is {hv} {fs} corr r w hl v g er ex e =
  trans (straight-pass (instr-list (l-next r w)) fs g) (cong (λ fl → record fs { floc = fl ; fpc = suc (fpc fs) }) floc-eq)
  where
    G = just (AtDynamic (rec-cell w))
    wl : ∀ (x : StoredValue FS) → writeLoc (floc fs) (AtDynamic (rec-cell w)) x ≡ writeLocToHeap (floc fs) (rec-cell w) x
    wl (SV-Ptr (AtStack _ _))  = refl
    wl (SV-Ptr (AtDynamic _))  = refl
    wl (SV-Tag _)              = refl
    wl (SV-Lit _ _)            = refl
    wl (SV-Code _)             = refl
    floc-eq : AbstractExec.nextRec {FS} r (rec-gate (falloc fs) w) (floc fs) ≡ writeLocToHeap (floc fs) (rec-cell w) v
    floc-eq = trans (cong (λ m → AbstractExec.nextRec {FS} r m (floc fs)) (rec-gate-open hv corr w))
             (trans (cong (λ b → AbstractExec.reg-guard {FS} b (floc fs) (AbstractExec.nextAt {FS} G (heap-gate (sv-as-loc (readReg (regs (floc fs)) r))) (floc fs))) er)
             (trans (cong (λ x → AbstractExec.nextAt {FS} G (heap-gate (sv-as-loc x)) (floc fs)) ex)
             (trans (cong (λ mv → AbstractExec.nextVal {FS} G mv (floc fs)) e) (wl v))))

sim-next : {hv : HeapView} (r : AbstractReg) (w : ℕ) (hl : HeapLocation) (v : StoredValue FS) (fs : FlatState) (s s' : State)
  → FlatCorr hv fs s → gate-ok (instr-list (l-next r w)) (floc fs) (falloc fs) ≡ true
  → reg-rd (floc fs) r ≡ true → readReg (regs (floc fs)) r ≡ SV-Ptr (AtDynamic hl) → heapMem (floc fs) (offsetHL hl 0) ≡ just v
  → RecW w → InMem (rec-cell w) → SetsMem s s' (haddr hv (rec-cell w)) (enc-sv hv v)
  → FlatCorr hv (flat-exec-instr (instr-list (l-next r w)) [] fs) s'
sim-next {hv} r w hl v fs s s' corr g er ex e lt imk sm =
  subst (λ z → FlatCorr hv z s') (sym (next-is corr r w hl v g er ex e)) (rec-put-corr w v fs s s' corr lt imk sm)

sim-next-hd : {hv : HeapView} (r : AbstractReg) (hl : HeapLocation) (v : StoredValue FS) (fs : FlatState) (s s' : State)
  → FlatCorr hv fs s → T hd-on → gate-ok (instr-list (l-next r hd-word)) (floc fs) (falloc fs) ≡ true
  → reg-rd (floc fs) r ≡ true → readReg (regs (floc fs)) r ≡ SV-Ptr (AtDynamic hl) → heapMem (floc fs) (offsetHL hl 0) ≡ just v
  → RecW hd-word → SetsRole s s' role-hd (enc-sv hv v)
  → FlatCorr hv (flat-exec-instr (instr-list (l-next r hd-word)) [] fs) s'
sim-next-hd {hv} r hl v fs s s' corr on g er ex e lt st =
  subst (λ z → FlatCorr hv z s') (sym (next-is corr r hd-word hl v g er ex e)) (rec-put-corr-hd v fs s s' corr on lt st)

------------------------------------------------------------------------
-- ★ D642: THE CHAIN FREE KEEPS THE CORRESPONDENCE. A chain free that did not
-- fault changes the allocator's marks alone (`chain-alloc`, which the
-- correspondence never reads), keeps the registers and the stack
-- (`chain-keeps`) and the halt flag (`chain-halt`), and only clears heap cells
-- (`chain-heap`): a cell it leaves is one it was given. Its code is none, so the
-- machine state is the one before.
------------------------------------------------------------------------
chain-corr : ∀ {hv : HeapView} {fs : FlatState} {s : State} n {cf cl} → FlatCorr hv fs s
           → LocState.faulted (floc (straight-go (instr-free-chain n cf cl) fs)) ≡ false
           → FlatCorr hv (straight-go (instr-free-chain n cf cl) fs) s
chain-corr {hv} {fs} {s} n {cf} {cl} corr nf = record
  { in1-eq = λ ok → trans (in1-eq corr (subst (λ R → reg-ok R Input1 ≡ true) r-eq ok)) (cong (λ R → enc-sv hv (readReg R Input1)) (sym r-eq))
  ; out-eq = λ ok → trans (out-eq corr (subst (λ R → reg-ok R Output ≡ true) r-eq ok)) (cong (λ R → enc-sv hv (readReg R Output)) (sym r-eq))
  ; gp-eq = λ i re ok → trans (gp-eq corr i re (subst (λ R → reg-ok R (Gp i) ≡ true) r-eq ok))
                              (cong (λ R → enc-sv hv (readReg R (Gp i))) (sym r-eq))
  ; clos-eq = clos-eq corr
  ; halt-eq = trans (halt-eq corr) (sym (AbstractExec.chain-halt {FS} n N O I (floc fs) al nf))
  ; sp-eq = trans (sp-eq corr) (cong (λ a → frame-base (current-frame a)) (sym a-eq))
  ; frontier-eq = frontier-eq corr
  ; dom-fresh = λ {hl} d → subst (λ a → ref-id (heap-ref hl) < next-heap-ref a) (sym a-eq) (dom-fresh corr d)
  ; dom-written = λ hl e → dom-written corr hl (AbstractExec.chain-heap {FS} n N O I (floc fs) al hl e)
  ; dom-sized = λ hl b → dom-sized corr hl (subst (λ a → heap-offset hl < block-size a (ref-id (heap-ref hl))) a-eq b)
  ; heap-eq = λ hl im e → heap-eq corr hl im (AbstractExec.chain-heap {FS} n N O I (floc fs) al hl e)
  ; head-eq = λ on e → head-eq corr on (AbstractExec.chain-heap {FS} n N O I (floc fs) al hd-cell e)
  ; lo-le = lo-le corr
  ; lim-eq = lim-eq corr
  ; rdead-def = λ k im e → rdead-def corr k im (trans (sym (cong (λ f → f k) rd-eq)) e)
  ; stack-eq = subst₂ (λ m fr → StackWindows (amap hv) (memory s) m (lo hv) fr) (sym st-eq) (cong frames-of (sym a-eq)) (stack-eq corr)
  }
  where
    al = falloc fs
    N = suc (next-heap-ref al)
    O = readReg (regs (floc fs)) cf
    I = readReg (regs (floc fs)) cl
    r-eq : regs (proj₁ (AbstractExec.chainFree {FS} n N O I (floc fs) al)) ≡ regs (floc fs)
    r-eq = AbstractExec.chain-keeps {FS} regs (λ _ _ → refl) (λ _ → refl) n N O I (floc fs) al
    st-eq : stackMem (proj₁ (AbstractExec.chainFree {FS} n N O I (floc fs) al)) ≡ stackMem (floc fs)
    st-eq = AbstractExec.chain-keeps {FS} stackMem (λ _ _ → refl) (λ _ → refl) n N O I (floc fs) al
    rd-eq : rdead (proj₁ (AbstractExec.chainFree {FS} n N O I (floc fs) al)) ≡ rdead (floc fs)
    rd-eq = AbstractExec.chain-keeps {FS} rdead (λ _ _ → refl) (λ _ → refl) n N O I (floc fs) al
    a-eq : proj₂ (AbstractExec.chainFree {FS} n N O I (floc fs) al) ≡ record al { freed = proj₁ (AbstractExec.chain-alloc {FS} n N O I (floc fs) al) }
    a-eq = proj₂ (AbstractExec.chain-alloc {FS} n N O I (floc fs) al)

------------------------------------------------------------------------
-- (plan 0.159 C3) A WORD POPPED: its register written (`sim-set`), then the pushed frame left — the stack pointer
-- one slot up, which is the frame under it (the arch's premise `restores`, the push region's chain supplies it).
------------------------------------------------------------------------
sim-pop-word : {hv : HeapView} (r : AbstractReg) (v : StoredValue FS) (fs : FlatState) (s mid s' : State) → FlatCorr hv fs s
  → pop-ok r (falloc fs) ≡ true
  → stackMem (floc fs) (current-frame (falloc fs)) 0 ≡ just v
  → SetsRole s mid (role-of r) (enc-sv hv v)
  → rreg s sp-reg + slot-size ≡ frame-base (current-frame (leave-frame (falloc fs)))
  → SetsRole mid s' role-sp (rreg s sp-reg + slot-size)
  → FlatCorr hv (do-pop r fs) s'
sim-pop-word {hv} r v fs s mid s' corr ok st-eq st restores st2 =
  subst (λ z → FlatCorr hv z s') (sym (cong (λ b → pop-at b r fs) ok ■ cong (λ mv → record fs { floc = pop-mem r mv (floc fs) ; falloc = leave-frame (falloc fs) ; fpc = suc (fpc fs) }) st-eq))
    (record
      { gp-eq = keep-gp c1 st2 (λ _ ()) ; in1-eq = keep-in1 c1 st2 (λ ()) ; out-eq = keep-out c1 st2 (λ ())
      ; clos-eq = keep-clos c1 st2 (λ ()) ; halt-eq = keep-halt c1 st2
      ; sp-eq = trans (at-role st2) restores
      ; frontier-eq = keep-heap-reg c1 st2 (λ ())
      ; lo-le = subst (lo hv ≤_) (sym (at-role st2))
                  (≤-trans (lo-le corr) (m≤m+n (rreg s sp-reg) slot-size))
      ; dom-fresh = λ {hl} d → subst (λ m → ref-id (heap-ref hl) < m)
                                     (sym (leave-frame-heap-ref (falloc fs))) (dom-fresh corr d)
      ; dom-written = dom-written corr
      ; dom-sized = λ hl lt → dom-sized corr hl
                      (subst (λ szs → heap-offset hl < szs (ref-id (heap-ref hl)))
                             (leave-frame-block-size (falloc fs)) lt)
      ; heap-eq = keep-heap c1 st2 ; head-eq = keep-head c1 st2 (λ ())
      ; stack-eq = subst (λ m → StackWindows (amap hv) m (stackMem (floc fs)) (lo hv)
                                              (frames-of (leave-frame (falloc fs))))
                         (sym (trans (keeps-mem st2) (keeps-mem st))) (windows-leave (falloc fs) (lo hv) (stack-eq corr))
      ; lim-eq = keep-lim c1 st2 ; rdead-def = keep-dead c1 st2 })
  where
    _■_ = trans
    c1 = sim-set fs s mid (suc (fpc fs)) r v corr st refl

-- THE RETURN ROWS across a push and a pop: a pushed frame carries no return (its mark `false`), so its row is the
-- rows under it; with a pending unspilled return (`just`) there is no such frame
ret-push : ∀ (xoff : ℕ → ℕ) (mem : Memory) (LK : ℕ → ℕ → Set) (f : Frame) (b : ℕ) (fr : List (Frame × ℕ))
             (ms : List Bool) (rs : List ℕ)
         → RetAddrs xoff mem LK nothing fr ms rs → RetAddrs xoff mem LK nothing ((f , b) ∷ fr) (false ∷ ms) rs
ret-push xoff mem LK f b fr ms []       p = tt
ret-push xoff mem LK f b fr ms (r ∷ rs) p = p

ret-pop : ∀ (xoff : ℕ → ℕ) (mem : Memory) (LK : ℕ → ℕ → Set) (lk : Maybe ℕ) (f : Frame) (b : ℕ) (fr : List (Frame × ℕ))
            (ms : List Bool) (rs : List ℕ)
        → RetAddrs xoff mem LK lk ((f , b) ∷ fr) (false ∷ ms) rs → RetAddrs xoff mem LK lk fr ms rs
ret-pop xoff mem LK lk       f b fr ms []       p  = tt
ret-pop xoff mem LK (just _) f b fr ms (r ∷ rs) ()
ret-pop xoff mem LK nothing  f b fr ms (r ∷ rs) p  = p

-- the pop's gate, its three facts: the register the arch's, the frame in force one word, and a push's
pop-reg : ∀ r al → pop-ok r al ≡ true → reg-in r ≡ true
pop-reg r al e = ∧-l (reg-in r) ((frame-slots al ≡ᵇ 1) ∧ by-push (saved-frames al) (AllocState.marks al)) e

pop-one : ∀ r al → pop-ok r al ≡ true → frame-slots al ≡ 1
pop-one r al e = ≡ᵇ⇒≡ (frame-slots al) 1 (T-of
                   (∧-l (frame-slots al ≡ᵇ 1) (by-push (saved-frames al) (AllocState.marks al))
                      (∧-r (reg-in r) ((frame-slots al ≡ᵇ 1) ∧ by-push (saved-frames al) (AllocState.marks al)) e)))

  where T-of : ∀ {b} → b ≡ true → T b
        T-of refl = tt

pop-push : ∀ r al → pop-ok r al ≡ true → by-push (saved-frames al) (AllocState.marks al) ≡ true
pop-push r al e = ∧-r (frame-slots al ≡ᵇ 1) (by-push (saved-frames al) (AllocState.marks al))
                    (∧-r (reg-in r) ((frame-slots al ≡ᵇ 1) ∧ by-push (saved-frames al) (AllocState.marks al)) e)

-- …and the rows across the pop, at the frame stack's own shape
ret-pop-at : ∀ (xoff : ℕ → ℕ) (mem : Memory) (LK : ℕ → ℕ → Set) (lk : Maybe ℕ) (al : AllocState {FS}) (rs : List ℕ)
           → by-push (saved-frames al) (AllocState.marks al) ≡ true
           → RetAddrs xoff mem LK lk (frames-of al) (AllocState.marks al) rs
           → RetAddrs xoff mem LK lk (frames-of (leave-frame al)) (AllocState.marks (leave-frame al)) rs
ret-pop-at xoff mem LK lk al rs bp p = go (saved-frames al) (AllocState.marks al) refl refl bp
  where
    cf = current-frame al
    b  = frame-slots al
    go : ∀ sv ms → saved-frames al ≡ sv → AllocState.marks al ≡ ms → by-push sv ms ≡ true
       → RetAddrs xoff mem LK lk (frames-of (leave-frame al)) (AllocState.marks (leave-frame al)) rs
    go []                 ms           e1 e2 ()
    go (_ ∷ _)            []           e1 e2 ()
    go (_ ∷ _)            (true ∷ _)   e1 e2 ()
    go ((f₁ , x) ∷ fr)    (false ∷ ms) e1 e2 _ =
      subst (λ sv → RetAddrs xoff mem LK lk (frames-of (leave-frame-aux sv al)) (AllocState.marks (leave-frame-aux sv al)) rs) (sym e1)
        (subst (λ ms′ → RetAddrs xoff mem LK lk ((f₁ , x) ∷ fr) (under ms′) rs) (sym e2)
          (ret-pop xoff mem LK lk cf b ((f₁ , x) ∷ fr) ms rs
             (subst₂ (λ sv ms′ → RetAddrs xoff mem LK lk ((cf , b) ∷ sv) ms′ rs) e1 e2 p)))
