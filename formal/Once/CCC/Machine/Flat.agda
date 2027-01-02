-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Machine.Flat
--
-- Plan 0.32 M3 Phase B: the FLAT abstract machine — a pc/fuel executor
-- over the UNIFIED `AbstractInstr` (Phase A added `instr-ctrl`), mirroring
-- the target `Semantics.exec`. Straight-line instructions reuse the
-- existing `exec-abstract` effect (no duplication); `instr-ctrl` is the
-- flat control (label/jump/test on a pc + zero-flag).
--
-- This is the machine the real correctness chain runs over: abstract↔
-- target becomes a 1-to-1 instruction relabel (Phase A's
-- `compile-abstract (instr-ctrl c)`) + the value encoding.
--
-- DESIGN RULE (Plan 0.32): `exec` is `with`-FREE — every decision (halted,
-- fetch, find-label, zf, indirect read) routes through a top-level helper
-- taking the decision value explicitly, so correspondence proofs reduce
-- under hypotheses.
------------------------------------------------------------------------

module Once.CCC.Machine.Flat where

open import Data.Nat using (ℕ; zero; suc; _≡ᵇ_; _<ᵇ_; _+_; _<_)
open import Data.Nat.Properties using (+-identityʳ; +-suc; ≡ᵇ⇒≡; <ᵇ⇒<; <⇒<ᵇ)
-- Plan 0.63 (D089): the scans key on the STRUCTURED identity.
open import Once.CCC.Label using (LabelId; _≡ᵇᴵ_; ≡ᵇᴵ-true; EntryId; e-thunk; e-fn; _≡ᵇᴱ_; ≡ᵇᴱ-true)
open import Once.Spec.Name using (CanonicalName)
open import Data.Bool using (Bool; true; false; T; _∧_; not)
open import Data.Maybe using (Maybe; just; nothing) renaming (map to mmap)
open import Data.List using (List; []; _∷_; length; _++_; map)
open import Data.Unit using (⊤; tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Once.Type using (fits-int; fits-float)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
-- for `flink-pres`'s two excluded writers (plan 0.65 G2)

open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.Memory.HeapAddress using (sucHL; HeapLocation; HeapRef; module HeapRef; module HeapLocation)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.InstrSlot using (slot-of)
import Once.SigOp.Info
open AllocState using (current-frame; frame-slots; saved-frames; next-slot; next-heap-ref; block-size; freed; marks)
open LocState using (regs; stackMem; heapMem; halted)
open import Once.CCC.Machine.Locations using (ValueLocation; AtDynamic; AtStack)

-- (0.159 build-proto, task 2b) a register SigOp's operands' literals (`SMCore.ropndLit`/`ropndLits`, which the
-- step's kill reads as well)
litOf : ROpnd → Maybe ℕ
litOf = ropndLit

litsOf : List ROpnd → ℕ → Maybe ℕ
litsOf = ropndLits

-- (decision b) where the target's code writes `Output`/`Input1` (`fs-rkill`), no operand is one of them (the code
-- reads its operands after its divide) and the answer is no `Input1` (x86-64's divide saves `rdx` in it)
ioReg : AbstractReg → Bool
ioReg Input1 = true
ioReg Output = true
ioReg (Gp _) = false

ioOpnd : ROpnd → Bool
ioOpnd (ro-reg r)  = ioReg r
ioOpnd (ro-at r k) = ioReg r
ioOpnd (ro-lit n)  = false

isIn1 : AbstractReg → Bool
isIn1 Input1 = true
isIn1 Output = false
isIn1 (Gp _) = false

offIO : List ROpnd → Bool
offIO []       = true
offIO (o ∷ os) = not (ioOpnd o) ∧ offIO os

rk-ok : Bool → List ROpnd → AbstractReg → Bool
rk-ok false as d = true
rk-ok true  as d = offIO as ∧ not (isIn1 d)

module FlatMachine {FS : FrameSemantics} where
  open MemOps {FS}
  open FrameSemantics FS using (Frame; shift-frame)
  open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst; cong₂)
  open AbstractExec {FS} using (exec-abstract; exec-trace; exec-trace-cons; load-src; store-place; load-ok?; store-ok?; reg-guard)

  -- Flat machine state: the typed LocState + allocator + pc.
  -- Plan 0.34: no zero-flag — a conditional branch is one unit that
  -- computes its condition inline, so there is no persisting flag.
  record FlatState : Set where
    constructor mkFlatFull
    field
      floc   : LocState FS
      falloc : AllocState {FS}
      fpc    : ℕ
      -- Plan 0.63: the call/return state.
      -- `fret` is the return-pc stack — a GHOST list, because the abstract
      -- memory is frame/slot-keyed and has no byte-addressed pushdown; the
      -- addresses the concrete machine pushes below %rsp are modelled here
      -- and related by the correspondence.
      -- `fclosure` mirrors the per-arch closure register (%r12), which the
      -- concrete call dereferences (`call *0x8(%r12)`); `exec-abstract`
      -- treats `instr-save-closure-reg` as the identity precisely because
      -- that register lives at the FLAT level.
      fret     : List ℕ
      fclosure : StoredValue FS
      -- THE LINK REGISTER (plan 0.65 G2). The return address as the CALL
      -- leaves it, before any spill to the frame cell.
      --
      -- WHY THE ABSTRACT MACHINE NEEDS ONE. x86-64's `call` writes the return
      -- address to memory and RISC-V's `jalr` writes it to a register, and the
      -- flat machine modelled only the first — so between a `jalr` and the
      -- callee's `sd ra`, riscv64's pending return lives somewhere the abstract
      -- machine could not name, and `RetAddrs` was false at that boundary.
      -- x86-64 hides this because its `call` writes the link AND spills it in
      -- one instruction; it is the degenerate case, not the general one.
      --
      -- A `Maybe`, and the `nothing` is load-bearing (2026-08-16): it is the
      -- MARKER for the call window. `just r` means "a pending return the
      -- callee has not spilled to its cell yet", which is exactly the state in
      -- which `RetAddrs`' head claim is false on riscv64. `do-call-at` sets
      -- it; `do-thunk` — the spill — clears it; nothing else writes it, so a
      -- state has `just` iff the previous step was a call.
      --
      -- It was a plain `ℕ` with a filler value when the field was introduced,
      -- because nothing READ it. The reader is the window.
      flink    : Maybe ℕ
  open FlatState

  -- The 3-field constructor every existing site uses: no pending returns,
  -- filler closure register (D074's tag filler). Keeping it means the two
  -- new fields cost no edit at the ~37 construction sites, all of which
  -- build exactly such a state.
  mkFlat : LocState FS → AllocState {FS} → ℕ → FlatState
  mkFlat loc alloc pc = mkFlatFull loc alloc pc [] (SV-Tag 0) nothing

  ----------------------------------------------------------------------
  -- `with`-free decision helpers
  ----------------------------------------------------------------------
  sv-is-zero : StoredValue FS → Bool
  sv-is-zero (SV-Tag 0)       = true
  sv-is-zero (SV-Tag (suc _)) = false
  sv-is-zero (SV-Ptr _)       = false
  sv-is-zero (SV-Lit _ _)     = false
  sv-is-zero (SV-Code _)      = false

  tag-zf : Maybe (StoredValue FS) → Bool
  tag-zf (just v) = sv-is-zero v
  tag-zf nothing  = false

  -- D367: WHAT THE TAG BRANCH TESTS, AND WHERE THE MACHINE STOPS. A tag is
  -- tested; a heap word that is a POINTER is never the sentinel's tag 0 (the
  -- cata walk's stacks test the top element's word, a μ node's address, and a
  -- mapped address is never 0 — `HeapView.dom-pos`). Anything else — no cell,
  -- a literal, a code address, an `Input1` that is no pointer — is a shape no
  -- target can mirror (the compiled `cmp [Input1], 0` reads a word whose truth
  -- the abstract value does not determine), so the machine HALTS there, as a
  -- load through a non-pointer does. A run that does not halt has therefore
  -- met the shape at every branch it passed — which is how the correspondence
  -- learns the shape from `ir-obs-correct` rather than from a checker.
  -- D367: a FAULT — the machine stops at a shape no target can follow
  -- (`LocState.faulted`).
  flat-fault : FlatState → FlatState
  flat-fault fs = record fs { floc = record (floc fs) { halted = true ; faulted = true } }

  tag-test : Maybe (StoredValue FS) → Maybe Bool
  tag-test (just (SV-Tag zero))    = just true
  tag-test (just (SV-Tag (suc _))) = just false
  tag-test (just (SV-Ptr (AtDynamic _))) = just false
  -- D454: a stack pointer has no tag
  tag-test (just (SV-Ptr (AtStack _ _)))  = nothing
  tag-test (just (SV-Lit _ _))     = nothing
  tag-test (just (SV-Code _))      = nothing
  tag-test nothing                 = nothing

  -- read the tag at *Input1, with-free (route the sv-as-loc result).
  flat-read-at : LocState FS → Maybe (ValueLocation FS) → Maybe (StoredValue FS)
  flat-read-at s (just loc) = readLoc s loc
  flat-read-at s nothing    = nothing

  -- D454: through the frame gate, as every access through a pointer register
  -- (D770, plan 0.111 S3a: and through D642's register check of `Input1`)
  flat-read-tag : AllocState {FS} → LocState FS → Maybe (StoredValue FS)
  flat-read-tag al s = ifRd (regRd s Input1) (flat-read-at s (ExecFinal.frame-gate {FS} al 0 (sv-as-loc (readReg (regs s) Input1))))

  -- find-label: scan the trace for `instr-ctrl (c-label target)`.
  -- Uses the library `_≡ᵇ_` (= the target `Semantics.find-label`'s
  -- comparison) so label resolution is 1-to-1 with x86-64.
  -- Plan 0.36: dispatch label detection through `label-of?` (a `Maybe`,
  -- not a `c-label` pattern in `fl-go`) so proofs that scan PAST an
  -- abstract trace segment (e.g. the cata algebra's trace `at` in the
  -- ascend phase) case on `label-of? x`'s 2-valued result, not
  -- `AbstractInstr`'s ~30 constructors. Behavior-preserving: `label-of?`
  -- is `just m` exactly on `instr-ctrl (c-label m)`, `nothing` elsewhere.
  label-of? : AbstractInstr → Maybe LabelId
  label-of? (instr-ctrl (c-label m)) = just m
  {-# CATCHALL #-}
  label-of? _                        = nothing

  -- WITH-FREE since D094, for the same reason `ft-go` was (D092): the
  -- soundness proof below has to reduce under a hypothesis about the head.
  fl-go          : AbstractTrace → LabelId → ℕ → Maybe ℕ
  fl-at          : Maybe LabelId → AbstractTrace → LabelId → ℕ → Maybe ℕ
  fl-label-match : Bool → AbstractTrace → LabelId → ℕ → Maybe ℕ
  fl-go []       _      _ = nothing
  fl-go (x ∷ is) target i = fl-at (label-of? x) is target i
  fl-at (just m) is target i = fl-label-match (m ≡ᵇᴵ target) is target i
  fl-at nothing  is target i = fl-go is target (suc i)
  fl-label-match true  _  _      i = just i
  fl-label-match false is target i = fl-go is target (suc i)

  find-label : AbstractTrace → LabelId → Maybe ℕ
  find-label prog target = fl-go prog target 0

  -- D082: the CALL's scan. Separate from `find-label` because a body entry
  -- (`c-thunk`) and a jump target (`c-label`) are different provenances —
  -- a call can never land on a jump label, definitionally.
  -- D245: the scan every call uses finds a CALLABLE ENTRY (`EntryId`), a
  -- closure body or a program function.
  entry-of? : AbstractInstr → Maybe EntryId
  entry-of? (instr-ctrl (c-entry e _)) = just e
  {-# CATCHALL #-}
  entry-of? _                          = nothing

  -- …and `thunk-of?` is its restriction to closure bodies, for the consumers
  -- that reason about thunk labels. DEFINED through `entry-of?`, so the two
  -- scans agree by `cong` (`entry→thunk`) while `thunk-of?` still computes on
  -- every concrete instruction.
  thunk-part : Maybe EntryId → Maybe LabelId
  thunk-part (just (e-thunk m)) = just m
  thunk-part (just (e-fn _))    = nothing
  thunk-part nothing            = nothing

  thunk-of? : AbstractInstr → Maybe LabelId
  thunk-of? i = thunk-part (entry-of? i)

  entry→thunk : ∀ (i : AbstractInstr) (m : LabelId)
              → entry-of? i ≡ just (e-thunk m) → thunk-of? i ≡ just m
  entry→thunk i m e = cong thunk-part e

  -- WITH-FREE since D092 (the module's own design rule, and now load-bearing:
  -- `ft-go-sound` below has to reduce under a hypothesis about the head).
  -- Behaviour is unchanged — `ft-at` is the old `with` branch, named.
  ft-go    : AbstractTrace → EntryId → ℕ → Maybe ℕ
  ft-at    : Maybe EntryId → AbstractTrace → EntryId → ℕ → Maybe ℕ
  ft-match : Bool → AbstractTrace → EntryId → ℕ → Maybe ℕ
  ft-go []       _      _ = nothing
  ft-go (x ∷ is) target i = ft-at (entry-of? x) is target i
  ft-at (just m) is target i = ft-match (m ≡ᵇᴱ target) is target i
  ft-at nothing  is target i = ft-go is target (suc i)
  ft-match true  _  _      i = just i
  ft-match false is target i = ft-go is target (suc i)

  find-entry : AbstractTrace → EntryId → Maybe ℕ
  find-entry prog target = ft-go prog target 0

  -- A closure call's scan (D082) and a direct call's (D245).
  find-thunk : AbstractTrace → LabelId → Maybe ℕ
  find-thunk prog target = find-entry prog (e-thunk target)

  find-fn : AbstractTrace → CanonicalName → Maybe ℕ
  find-fn prog f = find-entry prog (e-fn f)

  fetch : AbstractTrace → ℕ → Maybe AbstractInstr
  fetch []       _       = nothing
  fetch (i ∷ _)  zero    = just i
  fetch (_ ∷ is) (suc n) = fetch is n

  ------------------------------------------------------------------------
  -- D152 / plan 0.88 A1: RELOCATION, the fetch half.
  --
  -- `emitted n l (g ∘ f) = ft ++ mov-to-input ∷ gt`, so a composition proof
  -- has to say that running the composite's PREFIX behaves like running `ft`
  -- alone, and that running past the `mov` behaves like running `gt` alone
  -- from its own pc 0. Both reduce to these two statements about `fetch`,
  -- which is plain list indexing.
  --
  -- These are the foundation of piece (1) of `comp-step`; the other half is
  -- label resolution, which needs the label ranges to be disjoint (what
  -- threading the label base `l` is for).
  ------------------------------------------------------------------------
  fetch-++-left : ∀ (t₁ t₂ : AbstractTrace) (pc : ℕ) (i : AbstractInstr)
                → fetch t₁ pc ≡ just i → fetch (t₁ ++ t₂) pc ≡ just i
  fetch-++-left []        t₂ pc      i ()
  fetch-++-left (j ∷ t₁)  t₂ zero    i eq = eq
  fetch-++-left (j ∷ t₁)  t₂ (suc p) i eq = fetch-++-left t₁ t₂ p i eq

  fetch-++-right : ∀ (t₁ t₂ : AbstractTrace) (j : ℕ)
                 → fetch (t₁ ++ t₂) (length t₁ + j) ≡ fetch t₂ j
  fetch-++-right []       t₂ j = refl
  fetch-++-right (i ∷ t₁) t₂ j = fetch-++-right t₁ t₂ j

  ------------------------------------------------------------------------
  -- ...and RELOCATION, the label half. A jump inside `gt` must land in the
  -- same place whether `gt` runs alone or spliced into `ft ++ mov : gt`.
  -- That holds exactly when the target does NOT occur in the prefix -- which
  -- is what threading the label base `l` through `ir-to-trace'` guarantees
  -- (`LabelScope`'s `label-mono` / `labels-in` / `seg-agree`).
  --
  -- "Not in the prefix" is spelled as the scan FAILING on it: the weakest
  -- useful hypothesis, and the one a caller can actually produce. With-free,
  -- in this module's own style (D092): the `ft-at` / `ft-match` dispatch is
  -- mirrored by an auxiliary per layer.
  ------------------------------------------------------------------------
  -- The JUMP scan's twin of `ft-go-++-miss` below. `find-label` uses `fl-go`
  -- (jump labels), `find-thunk` uses `ft-go` (body entries) — different
  -- provenances, per D082 — so relocation needs the fact for both.
  fl-go-++-miss    : ∀ (t₁ t₂ : AbstractTrace) (target : LabelId) (i : ℕ)
                   → fl-go t₁ target i ≡ nothing
                   → fl-go (t₁ ++ t₂) target i ≡ fl-go t₂ target (length t₁ + i)
  fl-at-++-miss    : ∀ (mo : Maybe LabelId) (t₁ t₂ : AbstractTrace)
                       (target : LabelId) (i : ℕ)
                   → fl-at mo t₁ target i ≡ nothing
                   → fl-at mo (t₁ ++ t₂) target i ≡ fl-go t₂ target (suc (length t₁ + i))
  fl-match-++-miss : ∀ (b : Bool) (t₁ t₂ : AbstractTrace)
                       (target : LabelId) (i : ℕ)
                   → fl-label-match b t₁ target i ≡ nothing
                   → fl-label-match b (t₁ ++ t₂) target i
                     ≡ fl-go t₂ target (suc (length t₁ + i))

  fl-go-++-miss []       t₂ target i _    = refl
  fl-go-++-miss (x ∷ t₁) t₂ target i miss =
    fl-at-++-miss (label-of? x) t₁ t₂ target i miss

  fl-at-++-miss (just m) t₁ t₂ target i miss =
    fl-match-++-miss (m ≡ᵇᴵ target) t₁ t₂ target i miss
  fl-at-++-miss nothing  t₁ t₂ target i miss =
    trans (fl-go-++-miss t₁ t₂ target (suc i) miss)
          (cong (fl-go t₂ target) (+-suc (length t₁) i))

  fl-match-++-miss true  t₁ t₂ target i ()
  fl-match-++-miss false t₁ t₂ target i miss =
    trans (fl-go-++-miss t₁ t₂ target (suc i) miss)
          (cong (fl-go t₂ target) (+-suc (length t₁) i))

  ft-go-++-miss    : ∀ (t₁ t₂ : AbstractTrace) (target : EntryId) (i : ℕ)
                   → ft-go t₁ target i ≡ nothing
                   → ft-go (t₁ ++ t₂) target i ≡ ft-go t₂ target (length t₁ + i)
  ft-at-++-miss    : ∀ (mo : Maybe EntryId) (t₁ t₂ : AbstractTrace)
                       (target : EntryId) (i : ℕ)
                   → ft-at mo t₁ target i ≡ nothing
                   → ft-at mo (t₁ ++ t₂) target i ≡ ft-go t₂ target (suc (length t₁ + i))
  ft-match-++-miss : ∀ (b : Bool) (t₁ t₂ : AbstractTrace)
                       (target : EntryId) (i : ℕ)
                   → ft-match b t₁ target i ≡ nothing
                   → ft-match b (t₁ ++ t₂) target i ≡ ft-go t₂ target (suc (length t₁ + i))

  ft-go-++-miss []       t₂ target i _    = refl
  ft-go-++-miss (x ∷ t₁) t₂ target i miss =
    ft-at-++-miss (entry-of? x) t₁ t₂ target i miss

  ft-at-++-miss (just m) t₁ t₂ target i miss =
    ft-match-++-miss (m ≡ᵇᴱ target) t₁ t₂ target i miss
  ft-at-++-miss nothing  t₁ t₂ target i miss =
    trans (ft-go-++-miss t₁ t₂ target (suc i) miss)
          (cong (ft-go t₂ target) (+-suc (length t₁) i))

  -- `true` is impossible: the scan would have RETURNED `just i`, not missed.
  ft-match-++-miss true  t₁ t₂ target i ()
  ft-match-++-miss false t₁ t₂ target i miss =
    trans (ft-go-++-miss t₁ t₂ target (suc i) miss)
          (cong (ft-go t₂ target) (+-suc (length t₁) i))

  -- …and the HIT half (D245): an entry the scan finds in a prefix is found at
  -- the same index in any extension. What a program image built by appending
  -- (`ProgramImage`) needs for the part it was built from.
  ft-go-prefix    : ∀ (t₁ t₂ : AbstractTrace) (target : EntryId) (i j : ℕ)
                  → ft-go t₁ target i ≡ just j → ft-go (t₁ ++ t₂) target i ≡ just j
  ft-at-prefix    : ∀ (mo : Maybe EntryId) (t₁ t₂ : AbstractTrace) (target : EntryId) (i j : ℕ)
                  → ft-at mo t₁ target i ≡ just j → ft-at mo (t₁ ++ t₂) target i ≡ just j
  ft-match-prefix : ∀ (b : Bool) (t₁ t₂ : AbstractTrace) (target : EntryId) (i j : ℕ)
                  → ft-match b t₁ target i ≡ just j → ft-match b (t₁ ++ t₂) target i ≡ just j
  ft-go-prefix []       t₂ target i j ()
  ft-go-prefix (x ∷ t₁) t₂ target i j eq = ft-at-prefix (entry-of? x) t₁ t₂ target i j eq
  ft-at-prefix (just m) t₁ t₂ target i j eq = ft-match-prefix (m ≡ᵇᴱ target) t₁ t₂ target i j eq
  ft-at-prefix nothing  t₁ t₂ target i j eq = ft-go-prefix t₁ t₂ target (suc i) j eq
  ft-match-prefix true  t₁ t₂ target i j eq = eq
  ft-match-prefix false t₁ t₂ target i j eq = ft-go-prefix t₁ t₂ target (suc i) j eq

  ------------------------------------------------------------------------
  -- THE CALL SCAN IS SOUND: what it finds IS a body entry for that label.
  --
  -- D092 needs this to say what a call LANDS ON. `find-thunk` returns an index
  -- and nothing else, so without this lemma the post-call pc is an opaque
  -- number — and the segmented-budget invariant (`ConcFlatSim.SegWF`) has to
  -- name that position exactly, because it is the ONE position where the
  -- reservation in force is not yet the static segment.
  ------------------------------------------------------------------------
  just-injℕ : ∀ {a b : ℕ} → (just a) ≡ (just b) → a ≡ b
  just-injℕ refl = refl

  thunk-of?-sound : ∀ (x : AbstractInstr) (m : LabelId) → thunk-of? x ≡ just m
                  → Σ ℕ (λ b → x ≡ instr-ctrl (c-thunk m b))
  thunk-of?-sound (instr-load _ _) _ ()
  thunk-of?-sound (instr-store _ _) _ ()
  thunk-of?-sound (instr-ctrl (c-thunk m' b)) m refl = b , refl
  thunk-of?-sound (instr-ctrl (c-label _))               _ ()
  thunk-of?-sound (instr-ctrl (c-jmp _))                 _ ()
  thunk-of?-sound (instr-ctrl (c-branch-tag-zero _))     _ ()
  thunk-of?-sound (instr-ctrl (c-ret _))                 _ ()
  thunk-of?-sound instr-call-closure                     _ ()
  thunk-of?-sound (instr-sigop _)                        _ ()
  thunk-of?-sound instr-save-closure-reg                 _ ()
  thunk-of?-sound (instr-alloc-heap _ _)                   _ ()
  thunk-of?-sound (instr-reg-op _)                       _ ()
  thunk-of?-sound (instr-free-heap _)                    _ ()
  thunk-of?-sound (instr-free-chain _ _ _)                   _ ()
  thunk-of?-sound (instr-list _)                   _ ()
  thunk-of?-sound (instr-room _)                    _ ()
  thunk-of?-sound (instr-ctrl (c-call-fn _))            _ ()

  entry-of?-sound : ∀ (x : AbstractInstr) (m : EntryId) → entry-of? x ≡ just m
                  → Σ ℕ (λ b → x ≡ instr-ctrl (c-entry m b))
  entry-of?-sound (instr-load _ _) _ ()
  entry-of?-sound (instr-store _ _) _ ()
  entry-of?-sound (instr-ctrl (c-entry m' b)) m refl = b , refl
  entry-of?-sound (instr-ctrl (c-label _))               _ ()
  entry-of?-sound (instr-ctrl (c-jmp _))                 _ ()
  entry-of?-sound (instr-ctrl (c-branch-tag-zero _))     _ ()
  entry-of?-sound (instr-ctrl (c-ret _))                 _ ()
  entry-of?-sound instr-call-closure                     _ ()
  entry-of?-sound (instr-sigop _)                        _ ()
  entry-of?-sound instr-save-closure-reg                 _ ()
  entry-of?-sound (instr-alloc-heap _ _)                   _ ()
  entry-of?-sound (instr-reg-op _)                       _ ()
  entry-of?-sound (instr-free-heap _)                    _ ()
  entry-of?-sound (instr-free-chain _ _ _)                   _ ()
  entry-of?-sound (instr-list _)                   _ ()
  entry-of?-sound (instr-room _)                    _ ()
  entry-of?-sound (instr-ctrl (c-call-fn _))            _ ()

  ft-go-sound : ∀ (prog : AbstractTrace) (target : EntryId) (acc j : ℕ)
              → ft-go prog target acc ≡ just j
              → Σ ℕ (λ d → (j ≡ acc + d)
                    × Σ ℕ (λ b → fetch prog d ≡ just (instr-ctrl (c-entry target b))))
  ft-go-sound []       target acc j ()
  ft-go-sound (x ∷ is) target acc j eq = go (entry-of? x) refl
    where
      go : ∀ (mt : Maybe EntryId) → entry-of? x ≡ mt
         → Σ ℕ (λ d → (j ≡ acc + d)
               × Σ ℕ (λ b → fetch (x ∷ is) d ≡ just (instr-ctrl (c-entry target b))))
      go-m : ∀ (m : EntryId) (bb : Bool) → entry-of? x ≡ just m → (m ≡ᵇᴱ target) ≡ bb
           → Σ ℕ (λ d → (j ≡ acc + d)
                 × Σ ℕ (λ b → fetch (x ∷ is) d ≡ just (instr-ctrl (c-entry target b))))
      -- MATCHED: the head IS the body entry, at offset 0.
      go-m m true teq beq = 0 , j≡ , proj₁ ts , fe
        where
          ts = entry-of?-sound x m teq
          acc≡j : acc ≡ j
          acc≡j = just-injℕ
                    (trans (sym (trans (cong (λ z → ft-at z is target acc) teq)
                                       (cong (λ z → ft-match z is target acc) beq)))
                           eq)
          j≡ : j ≡ acc + 0
          j≡ = trans (sym acc≡j) (sym (+-identityʳ acc))
          fe : fetch (x ∷ is) 0 ≡ just (instr-ctrl (c-entry target (proj₁ ts)))
          fe = cong just (trans (proj₂ ts)
                                (cong (λ z → instr-ctrl (c-entry z (proj₁ ts)))
                                      (≡ᵇᴱ-true m target beq)))
      -- a DIFFERENT body entry: step past it, one position along.
      go-m m false teq beq =
        let ih = ft-go-sound is target (suc acc) j
                   (trans (sym (trans (cong (λ z → ft-at z is target acc) teq)
                                      (cong (λ z → ft-match z is target acc) beq))) eq)
        in suc (proj₁ ih)
         , trans (proj₁ (proj₂ ih)) (sym (+-suc acc (proj₁ ih)))
         , proj₂ (proj₂ ih)
      go (just m) teq = go-m m (m ≡ᵇᴱ target) teq refl
      -- not a body entry at all: step past.
      go nothing  teq =
        let ih = ft-go-sound is target (suc acc) j
                   (trans (sym (cong (λ z → ft-at z is target acc) teq)) eq)
        in suc (proj₁ ih)
         , trans (proj₁ (proj₂ ih)) (sym (+-suc acc (proj₁ ih)))
         , proj₂ (proj₂ ih)

  ------------------------------------------------------------------------
  -- …AND THE JUMP SCAN IS SOUND TOO (D094): what `find-label` finds is a
  -- `c-label` for that label. The mirror of `find-thunk-sound`, and the reason
  -- it is needed is the same — a run invariant has to say what the machine
  -- LANDS ON, and a jump target is an opaque index without this. It is also
  -- what makes "a jump never enters a closure body" a theorem rather than an
  -- assumption: the two scans have disjoint provenances (D082), so a `c-thunk`
  -- is simply not what this one returns.
  ------------------------------------------------------------------------
  label-of?-sound : ∀ (x : AbstractInstr) (m : LabelId) → label-of? x ≡ just m
                  → x ≡ instr-ctrl (c-label m)
  label-of?-sound (instr-load _ _) _ ()
  label-of?-sound (instr-store _ _) _ ()
  label-of?-sound (instr-ctrl (c-label m')) m refl = refl
  label-of?-sound (instr-ctrl (c-thunk _ _))             _ ()
  label-of?-sound (instr-ctrl (c-jmp _))                 _ ()
  label-of?-sound (instr-ctrl (c-branch-tag-zero _))     _ ()
  label-of?-sound (instr-ctrl (c-ret _))                 _ ()
  label-of?-sound instr-call-closure                     _ ()
  label-of?-sound (instr-sigop _)                        _ ()
  label-of?-sound instr-save-closure-reg                 _ ()
  label-of?-sound (instr-alloc-heap _ _)                   _ ()
  label-of?-sound (instr-reg-op _)                       _ ()
  label-of?-sound (instr-free-heap _)                    _ ()
  label-of?-sound (instr-free-chain _ _ _)                   _ ()
  label-of?-sound (instr-list _)                   _ ()
  label-of?-sound (instr-room _)                    _ ()

  fl-go-sound : ∀ (prog : AbstractTrace) (target : LabelId) (acc j : ℕ)
              → fl-go prog target acc ≡ just j
              → Σ ℕ (λ d → (j ≡ acc + d)
                    × (fetch prog d ≡ just (instr-ctrl (c-label target))))
  fl-go-sound []       target acc j ()
  fl-go-sound (x ∷ is) target acc j eq = go (label-of? x) refl
    where
      go : ∀ (mt : Maybe LabelId) → label-of? x ≡ mt
         → Σ ℕ (λ d → (j ≡ acc + d)
               × (fetch (x ∷ is) d ≡ just (instr-ctrl (c-label target))))
      go-m : ∀ (m : LabelId) (bb : Bool) → label-of? x ≡ just m → (m ≡ᵇᴵ target) ≡ bb
           → Σ ℕ (λ d → (j ≡ acc + d)
                 × (fetch (x ∷ is) d ≡ just (instr-ctrl (c-label target))))
      go-m m true teq beq = 0 , j≡ , fe
        where
          acc≡j : acc ≡ j
          acc≡j = just-injℕ
                    (trans (sym (trans (cong (λ z → fl-at z is target acc) teq)
                                       (cong (λ z → fl-label-match z is target acc) beq)))
                           eq)
          j≡ : j ≡ acc + 0
          j≡ = trans (sym acc≡j) (sym (+-identityʳ acc))
          fe : fetch (x ∷ is) 0 ≡ just (instr-ctrl (c-label target))
          fe = cong just (trans (label-of?-sound x m teq)
                                (cong (λ z → instr-ctrl (c-label z)) (≡ᵇᴵ-true m target beq)))
      go-m m false teq beq =
        let ih = fl-go-sound is target (suc acc) j
                   (trans (sym (trans (cong (λ z → fl-at z is target acc) teq)
                                      (cong (λ z → fl-label-match z is target acc) beq))) eq)
        in suc (proj₁ ih)
         , trans (proj₁ (proj₂ ih)) (sym (+-suc acc (proj₁ ih)))
         , proj₂ (proj₂ ih)
      go (just m) teq = go-m m (m ≡ᵇᴵ target) teq refl
      go nothing  teq =
        let ih = fl-go-sound is target (suc acc) j
                   (trans (sym (cong (λ z → fl-at z is target acc) teq)) eq)
        in suc (proj₁ ih)
         , trans (proj₁ (proj₂ ih)) (sym (+-suc acc (proj₁ ih)))
         , proj₂ (proj₂ ih)

  find-label-sound : ∀ (prog : AbstractTrace) (target : LabelId) (j : ℕ)
                   → find-label prog target ≡ just j
                   → fetch prog j ≡ just (instr-ctrl (c-label target))
  find-label-sound prog target j eq =
    subst (λ z → fetch prog z ≡ just (instr-ctrl (c-label target))) (sym j≡d) fe
    where
      r    = fl-go-sound prog target 0 j eq
      d    = proj₁ r
      j≡d  : j ≡ d
      j≡d  = proj₁ (proj₂ r)
      fe   : fetch prog d ≡ just (instr-ctrl (c-label target))
      fe   = proj₂ (proj₂ r)

  find-entry-sound : ∀ (prog : AbstractTrace) (target : EntryId) (j : ℕ)
                   → find-entry prog target ≡ just j
                   → Σ ℕ (λ b → fetch prog j ≡ just (instr-ctrl (c-entry target b)))
  find-entry-sound prog target j eq =
    b , subst (λ z → fetch prog z ≡ just (instr-ctrl (c-entry target b))) (sym j≡d) fe
    where
      r    = ft-go-sound prog target 0 j eq
      d    = proj₁ r
      j≡d  : j ≡ d
      j≡d  = proj₁ (proj₂ r)
      b    = proj₁ (proj₂ (proj₂ r))
      fe   : fetch prog d ≡ just (instr-ctrl (c-entry target b))
      fe   = proj₂ (proj₂ (proj₂ r))

  find-thunk-sound : ∀ (prog : AbstractTrace) (target : LabelId) (j : ℕ)
                   → find-thunk prog target ≡ just j
                   → Σ ℕ (λ b → fetch prog j ≡ just (instr-ctrl (c-thunk target b)))
  find-thunk-sound prog target = find-entry-sound prog (e-thunk target)

  ----------------------------------------------------------------------
  -- Per-instruction effect. `with`-free; control routes through the
  -- explicit find-label / zf decision; straight-line REUSES exec-abstract.
  ----------------------------------------------------------------------
  do-jump : Maybe ℕ → FlatState → FlatState
  do-jump (just pc') fs = record fs { fpc = pc' }
  do-jump nothing    fs = record fs { floc = record (floc fs) { halted = true } }

  -- Conditional branch (Plan 0.34): if the (inline-computed) condition
  -- holds, jump to the target label; else fall through. No flag state.
  -- Split so relocation can speak about the RESOLVED target: `do-branch` picks
  -- the label out of the program, `do-branch-at` acts on what it found. Same
  -- with-free discipline the module already uses for `ft-at`/`ft-match`.
  do-branch-at : Bool → Maybe ℕ → FlatState → FlatState
  do-branch-at true  mj fs = do-jump mj fs
  do-branch-at false _  fs = record fs { fpc = suc (fpc fs) }

  do-branch : Bool → LabelId → AbstractTrace → FlatState → FlatState
  do-branch b target prog fs = do-branch-at b (find-label prog target) fs

  -- D630: a test's answer at a polarity (`true`: the jump when the word is the tag 0)
  polar : Bool → Maybe Bool → Maybe Bool
  polar true  m           = m
  polar false (just b)    = just (not b)
  polar false nothing     = nothing

  -- D367: the tag branch, halting where `tag-test` has no answer.
  do-branch-test : Maybe Bool → LabelId → AbstractTrace → FlatState → FlatState
  do-branch-test (just b) target prog fs = do-branch b target prog fs
  do-branch-test nothing  target prog fs = flat-fault fs

  -- straight-line: thread the LocState/AllocState through exec-abstract,
  -- advance pc. (Lambda-free read positions: applied to floc fs directly.)
  --
  -- B1.7b (D458) THE SLOT GATE: an instruction that addresses a slot
  -- (`InstrSlot.slot-of`) faults unless the slot is inside the current frame
  -- (`slot < frame-slots`). An instruction that addresses none is not gated:
  -- `slot-ok` reduces to `true` on it, so its step is the plain one by `refl`.
  in-frame : Maybe ℕ → AllocState {FS} → Bool
  in-frame nothing  al = true
  in-frame (just k) al = k <ᵇ frame-slots al

  slot-ok : AbstractInstr → AllocState {FS} → Bool
  slot-ok i al = in-frame (slot-of i) al

  -- D470 THE FREE GATE: a free faults unless `Input1` points at the base of a live
  -- block of exactly its size (a block the allocator handed out, not freed since). Every other instruction passes: `free-ok`
  -- reduces to `true` on it, so the gate is the slot gate by `refl`.
  -- (D641: SMCore's `baseOk`, the check the chain free's walk makes of each block)
  block-base? : ℕ → StoredValue FS → AllocState {FS} → Bool
  block-base? n v al = AbstractExec.baseOk {FS} n v al

  present : ∀ {X : Set} → Maybe X → Bool
  present (just _) = true
  present nothing  = false

  -- D646: each word in memory a register SigOp reads is one the load it fuses reaches: its location
  -- passes the frame gate
  opnds-gated : AllocState {FS} → LocState FS → List ROpnd → Bool
  opnds-gated al loc []                = true
  opnds-gated al loc (ro-reg r ∷ os)   = opnds-gated al loc os
  opnds-gated al loc (ro-at r k ∷ os)  =
    present (ExecFinal.frame-gate {FS} al k (sv-as-loc (readReg (regs loc) r))) ∧ opnds-gated al loc os
  opnds-gated al loc (ro-lit n ∷ os)   = opnds-gated al loc os

  -- D647: a register SigOp's operands are ones the target reads (`SMCore.ropnds-fit`)
  opnds-fit : Bool → Bool → List ROpnd → Bool
  opnds-fit = ropnds-fit

  -- D642: the register branch's test: a register that passes the check, its word as a tag
  -- (plan 0.165 C1: or a comparison of a register's word and an operand's, `cmpTest`; the operand
  -- checked as a register sigop's are, D636/D647: a word in memory past the frame gate, one the target reads)
  reg-test : AllocState {FS} → LocState FS → Cond → Maybe Bool
  reg-test al s (cd-tag r)     = ifRd (regRd s r) (tag-test (just (readReg (regs s) r)))
  reg-test al s (cd-cmp o r x) =
    ifRd (opnds-gated al s (x ∷ []) ∧ opnds-fit (FrameSemantics.fs-memop FS) (FrameSemantics.fs-immop FS) (x ∷ []))
         (cmpTest o (ifRd (regRd s r) (just (readReg (regs s) r))) (opndWord s x))
  reg-test al s (cd-zf r)      = zfTest s r
  reg-test al s (cd-mem r k)   = ifRd (opnds-gated al s (ro-at r k ∷ [])) (tag-test (opndWord s (ro-at r k)))

  -- (`out-z`'s domain: a tag, or an `Int` word of the target)
  z-dom : StoredValue FS → Bool
  z-dom (SV-Tag _)            = true
  z-dom (SV-Lit fits-int w)   = sv-word (SV-Lit {FS} fits-int w)
  z-dom (SV-Lit fits-float _) = false
  z-dom (SV-Ptr _)            = false
  z-dom (SV-Code _)           = false

  -- (`r-bit`'s: an `Int` word that is 0 or 1)
  bit-dom : StoredValue FS → Bool
  bit-dom (SV-Lit fits-int w)   = w Data.Nat.≤ᵇ 1
  bit-dom (SV-Lit fits-float _) = false
  bit-dom (SV-Tag _)            = false
  bit-dom (SV-Ptr _)            = false
  bit-dom (SV-Code _)           = false

  free-ok : AbstractInstr → LocState FS → AllocState {FS} → Bool
  -- (D770, plan 0.111 S3a: and the registers a free reads written, D642: the expansion
  -- reads them as an address, `AllocExpand`)
  free-ok (instr-free-heap n) loc al = block-base? n (readReg (regs loc) Input1) al ∧ reg-ok (regs loc) Input1
  -- (D634: a chain's ends; its walk faults off a pointer. D814: its ends any registers, read under D642's check)
  free-ok (instr-free-chain n f l) loc al =
    block-base? n (readReg (regs loc) f) al ∧ block-base? n (readReg (regs loc) l) al
    ∧ (regRd loc f ∧ regRd loc l)
  -- (D640: a register SigOp's operand words are there: a word in memory it reads as the load it fuses
  -- would, which faults on an absent word. D646: through the load's frame gate, so a slot past the live
  -- frames' windows faults. D645: and they decode as its argument, which faults an argument of another
  -- type. D644: and the target computes its body inline; any other body faults, where the arch would
  -- emit its trap; D647: and it reads the operands where they are)
  free-ok (instr-reg-op (r-sigop si as d)) loc al =
    opnds-gated al loc as ∧ present (decodeM (Once.SigOp.Info.SigOpInfo.baseA si) (opndWords loc as)) ∧ regIn FS d
    ∧ (FrameSemantics.fs-rsig FS si (litsOf as) ∧ (opnds-fit (FrameSemantics.fs-memop FS) (FrameSemantics.fs-immop FS) as ∧ rk-ok (FrameSemantics.fs-rkill FS si (litsOf as)) as d))
  -- D770 (plan 0.111 S3a): `out-nz` reads `Output`, which must be written (D642), and a word (D774)
  free-ok (instr-reg-op out-nz) loc al = nz-gate (regs loc)
  -- (decided 2026-12-15) `out-z` flips a TAG: it steps on a tag or an `Int` word (whose machine word is the
  -- value itself, so the machine's zero test is `sv-z`'s) and faults on anything else, as `out-nz` steps on
  -- an `Int` alone (D367). The encoding forces it: a float's +0.0 and a code address 0 encode as 0, where
  -- `sv-z` says 0 and any machine zero test 1
  free-ok (instr-reg-op out-z) loc al = Registers.out-ok (regs loc) ∧ z-dom (Registers.output (regs loc))
  -- (plan 0.159 C11) a comparison's answer read as a tag: 0 or 1, in a register the run has written
  free-ok (instr-reg-op (r-bit d)) loc al = regRd loc d ∧ bit-dom (readReg (regs loc) d)
  -- (plan 0.159) an allocation writes a register of the arch (D642's write check; its inline code moves
  -- the block into it)
  free-ok (instr-alloc-heap d n) loc al = regIn FS d
  -- (plan 0.159 C3)
  free-ok (instr-list (l-take d n)) loc al = regIn FS d
  free-ok (instr-list (l-bump d n)) loc al = regIn FS d
  free-ok (instr-list (l-bumpt d n)) loc al = regIn FS d
  free-ok (instr-list l-fits) loc al = true
  free-ok (instr-list (l-room n)) loc al = true
  free-ok (instr-list (l-link r h)) loc al = reg-ok (regs loc) r
  free-ok (instr-list (l-next r h)) loc al = reg-ok (regs loc) r
  free-ok (instr-list (l-give r n)) loc al = reg-ok (regs loc) r
  {-# CATCHALL #-}
  free-ok _ _ _ = true

  -- the gates, by what the instruction addresses: a slot (the slot gate; such an
  -- instruction is never a free), or none (the free gate, `true` on all but a free)
  gate-at : Maybe ℕ → AbstractInstr → LocState FS → AllocState {FS} → Bool
  gate-at (just k) i loc al = k <ᵇ frame-slots al
  gate-at nothing  i loc al = free-ok i loc al

  gate-ok : AbstractInstr → LocState FS → AllocState {FS} → Bool
  gate-ok i loc al = gate-at (slot-of i) i loc al

  straight-go : AbstractInstr → FlatState → FlatState
  straight-go i fs =
    record fs { floc   = proj₁ (exec-abstract i (floc fs) (falloc fs))
              ; falloc = proj₂ (exec-abstract i (floc fs) (falloc fs))
              ; fpc    = suc (fpc fs) }

  straight-at : Bool → AbstractInstr → FlatState → FlatState
  straight-at true  i fs = straight-go i fs
  straight-at false i fs = flat-fault fs

  flat-step-straight : AbstractInstr → FlatState → FlatState
  flat-step-straight i fs = straight-at (gate-ok i (floc fs) (falloc fs)) i fs

  -- what holds after both the plain step and the fault holds after a straight step
  straight-keeps : ∀ (P : FlatState → Set) i fs → P (straight-go i fs) → P (flat-fault fs) → P (flat-step-straight i fs)
  straight-keeps P i fs pg pf = go (gate-ok i (floc fs) (falloc fs))
    where
      go : ∀ b → P (straight-at b i fs)
      go true  = pg
      go false = pf

  -- …so a straight step leaves the control registers alone
  flink-straight : ∀ i fs → flink (flat-step-straight i fs) ≡ flink fs
  flink-straight i fs = straight-keeps (λ t → flink t ≡ flink fs) i fs refl refl

  fret-straight : ∀ i fs → fret (flat-step-straight i fs) ≡ fret fs
  fret-straight i fs = straight-keeps (λ t → fret t ≡ fret fs) i fs refl refl

  fclosure-straight : ∀ i fs → fclosure (flat-step-straight i fs) ≡ fclosure fs
  fclosure-straight i fs = straight-keeps (λ t → fclosure t ≡ fclosure fs) i fs refl refl

  -- D367: `out-nz` TURNS AN `Int` WORD INTO A TAG, and only that: the
  -- compiled `cmp; sbb; add` (riscv `sltu`) reads the register's WORD, whose
  -- truth a Float, a pointer or a code address does not determine (0.0 is the
  -- word 0). So on any other shape the machine faults (past the instruction,
  -- as a faulting load does) — and a run that does not fault has an `Int` in
  -- `Output` at every `out-nz` it passed.
  do-nz : StoredValue FS → FlatState → FlatState
  do-nz (SV-Lit fits-int _)   fs = flat-step-straight (instr-reg-op out-nz) fs
  do-nz (SV-Lit fits-float _) fs = flat-fault (record fs { fpc = suc (fpc fs) })
  do-nz (SV-Tag _)            fs = flat-fault (record fs { fpc = suc (fpc fs) })
  do-nz (SV-Ptr _)            fs = flat-fault (record fs { fpc = suc (fpc fs) })
  do-nz (SV-Code _)           fs = flat-fault (record fs { fpc = suc (fpc fs) })

  ----------------------------------------------------------------------
  -- Plan 0.61: FRAMES MOVE WITH THE STACK POINTER.
  --
  -- The flat machine is the semantics of record, so — exactly like control
  -- flow — the frame discipline lives HERE rather than in the structured
  -- `exec-abstract` (which the legacy IR-WF layer still reads with the old,
  -- degenerate "frame never moves" model). Every %rsp-moving instruction
  -- shifts `current-frame` in the growth direction and remembers the caller's
  -- frame; the matching epilogue restores it. This is what makes a callee's
  -- slot `k` a DIFFERENT cell from its caller's slot `k` — without it no stack
  -- address has a meaning, because the abstract state would identify two cells
  -- the hardware keeps apart.
  ----------------------------------------------------------------------
  enter-frame : ℕ → AllocState {FS} → AllocState {FS}
  enter-frame n alloc =
    record alloc { current-frame = shift-frame (current-frame alloc) n
                 -- Plan 0.63: the callee's reserved slot count travels WITH the
                 -- frame, and the caller's is remembered beside its frame. This
                 -- is the whole of the old `Registers.frame-slots` mirror: one
                 -- mechanism, so a call updates the coverage bound and the
                 -- frame in a single step.
                 ; frame-slots   = n
                 ; marks         = false ∷ marks alloc
                 ; saved-frames  = (current-frame alloc , frame-slots alloc)
                                     ∷ saved-frames alloc }

  -- THE FRAME A CALL ENTERS (Plan 0.54 rung D / D092, the call model).
  --
  -- The concrete `call` decrements `%rsp` by ONE slot and stores the return
  -- address there. So it enters a frame shifted by one slot that RESERVES
  -- NOTHING: the cell it consumed holds a code address, which is not a slot the
  -- abstract machine can address at all (it lives in the ghost `fret`), and the
  -- body's own `c-thunk` marker deepens this frame afterwards. That is D086
  -- exactly, and it is why this is not `enter-frame 1` — that would claim the
  -- return-address cell as slot 0 of the callee, putting a code address inside
  -- the callee's window and breaking the floor thread the moment the caller
  -- reserved two slots or more.
  enter-call : AllocState {FS} → AllocState {FS}
  enter-call alloc =
    record alloc { current-frame = shift-frame (current-frame alloc) 1
                 ; frame-slots   = 0
                 ; marks         = true ∷ marks alloc
                 ; saved-frames  = (current-frame alloc , frame-slots alloc)
                                     ∷ saved-frames alloc }

  -- Pop the frame stack (identity when empty — a malformed epilogue; the
  -- well-formedness premises pair every prologue with its epilogue).
  -- Aux-style on the frame stack so downstream proofs can reduce it.
  -- (plan 0.159) the mark of the frame in force: entered by a call, or by a push above a saved frame
  under : List Bool → List Bool
  under []       = []
  under (_ ∷ ms) = ms

  by-call : List Bool → Bool
  by-call []       = false
  by-call (c ∷ _) = c

  by-push : List (Frame × ℕ) → List Bool → Bool
  by-push (_ ∷ _) (false ∷ _) = true
  by-push (_ ∷ _) (true ∷ _)  = false
  by-push (_ ∷ _) []          = false
  by-push []      _           = false

  leave-frame-aux : List (Frame × ℕ) → AllocState {FS} → AllocState {FS}
  leave-frame-aux []             alloc = alloc
  leave-frame-aux ((f , b) ∷ fs) alloc =
    record alloc { current-frame = f ; frame-slots = b ; saved-frames = fs ; marks = under (marks alloc) }

  leave-frame : AllocState {FS} → AllocState {FS}
  leave-frame alloc = leave-frame-aux (saved-frames alloc) alloc

  -- Plan 0.63: READ-BACK for the epilogue, per shape of the frame stack. These
  -- exist because `rewrite` on `saved-frames alloc ≡ …` does not reach the
  -- occurrence buried in `leave-frame`'s unfolding at a use site — the
  -- equation has to be consumed where `leave-frame-aux` is still exposed.
  leave-frame-slots-[] : ∀ (alloc : AllocState {FS}) → saved-frames alloc ≡ []
                       → frame-slots (leave-frame alloc) ≡ frame-slots alloc
  leave-frame-slots-[] alloc e rewrite e = refl

  leave-frame-slots-∷ : ∀ (alloc : AllocState {FS}) (f : Frame) (b : ℕ) (frs : List (Frame × ℕ))
                      → saved-frames alloc ≡ (f , b) ∷ frs
                      → frame-slots (leave-frame alloc) ≡ b
  leave-frame-slots-∷ alloc f b frs e rewrite e = refl

  leave-frame-saved-[] : ∀ (alloc : AllocState {FS}) → saved-frames alloc ≡ []
                       → saved-frames (leave-frame alloc) ≡ []
  leave-frame-saved-[] alloc e = go (saved-frames alloc) refl
    where go : ∀ (fl : List (Frame × ℕ)) → saved-frames alloc ≡ fl
             → saved-frames (leave-frame-aux fl alloc) ≡ []
          go []             _  = e
          go ((f , b) ∷ fs) eq = absurd (trans (sym e) eq)
            where absurd : ∀ {A : Set} → [] ≡ (f , b) ∷ fs → A
                  absurd ()

  leave-frame-saved-∷ : ∀ (alloc : AllocState {FS}) (f : Frame) (b : ℕ) (frs : List (Frame × ℕ))
                      → saved-frames alloc ≡ (f , b) ∷ frs
                      → saved-frames (leave-frame alloc) ≡ frs
  leave-frame-saved-∷ alloc f b frs e rewrite e = refl

  -- The frame move touches ONLY the frame fields.
  leave-frame-next-slot : ∀ (alloc : AllocState {FS})
                        → next-slot (leave-frame alloc) ≡ next-slot alloc
  leave-frame-next-slot alloc = go (saved-frames alloc)
    where go : ∀ (fl : List (Frame × ℕ)) → next-slot (leave-frame-aux fl alloc) ≡ next-slot alloc
          go []             = refl
          go ((f , b) ∷ fs) = refl

  leave-frame-heap-ref : ∀ (alloc : AllocState {FS})
                       → next-heap-ref (leave-frame alloc) ≡ next-heap-ref alloc
  leave-frame-heap-ref alloc = go (saved-frames alloc)
    where go : ∀ (fl : List (Frame × ℕ)) → next-heap-ref (leave-frame-aux fl alloc) ≡ next-heap-ref alloc
          go []             = refl
          go ((f , b) ∷ fs) = refl

  -- …and the BLOCK SIZES survive a frame move too (the heap is shared across
  -- frames): the sibling of `leave-frame-heap-ref`, needed by the correspondence's
  -- in-bounds coverage field (`dom-sized`).
  leave-frame-block-size : ∀ (alloc : AllocState {FS})
                         → block-size (leave-frame alloc) ≡ block-size alloc
  leave-frame-block-size alloc = go (saved-frames alloc)
    where go : ∀ (fl : List (Frame × ℕ)) → block-size (leave-frame-aux fl alloc) ≡ block-size alloc
          go []             = refl
          go ((f , b) ∷ fs) = refl

  -- straight-line step whose AllocState is post-processed by the frame move.
  flat-step-frame : AbstractInstr → (AllocState {FS} → AllocState {FS})
                  → FlatState → FlatState
  flat-step-frame i g fs =
    record fs { floc   = proj₁ (exec-abstract i (floc fs) (falloc fs))
              ; falloc = g (proj₂ (exec-abstract i (floc fs) (falloc fs)))
              ; fpc    = suc (fpc fs) }

  -- Plan 0.63: RETURN. Release the body's frame, then pop the return-pc
  -- stack and continue there; an empty stack halts (returning from the
  -- outermost frame). Aux-style on the list so downstream proofs rewrite
  -- with the pop equation. `leave-frame` is applied FIRST and
  -- unconditionally, mirroring the concrete `addq $b*8,%rsp ; ret`: the
  -- reservation is released whether or not there is a caller to return to.
  --
  -- B1.7b (D458): THE RETURN IS GATED. It faults unless a return is owed and
  -- its budget is the reservation in force: what the arch layer's `addq $b*8,%rsp
  -- ; ret` needs of it, read off a run that does not fault (`Sound`) rather than
  -- assumed of the image.
  ret-land : Bool → ℕ → List ℕ → FlatState → FlatState
  ret-land true  pc' rest fs = record fs { falloc = leave-frame (falloc fs) ; fpc = pc' ; fret = rest }
  ret-land false pc' rest fs = flat-fault fs

  do-ret : ℕ → List ℕ → FlatState → FlatState
  do-ret b []           fs = flat-fault fs
  do-ret b (pc' ∷ rest) fs = ret-land (by-call (marks (falloc fs)) ∧ (b ≡ᵇ frame-slots (falloc fs))) pc' rest fs

  -- THE BODY'S RESERVATION GROWS THE FRAME THE CALL ALREADY ENTERED
  -- (Plan 0.63, D086) — it does NOT push one.
  --
  -- The concrete `call` decrements %rsp by one slot and stores the return
  -- address there (`execInstr … (call …)`: `newSp = sp ∸ slot-size`); only
  -- THEN does the body's `sub rsp, 8b` run. So a body's frame sits `b + 1`
  -- slots below its caller's, not `b`, and step 2a's `enter-frame b` was off
  -- by exactly the return-address slot — which is not a slot the abstract
  -- machine can address at all: it holds a code address, and those live in
  -- the ghost `fret`.
  --
  -- Hence the split. The CALL enters the frame (shifting by the one slot its
  -- own %rsp arithmetic consumes, reserving nothing) and pushes the return pc;
  -- this marker only DEEPENS that frame. One push per call is also what keeps
  -- `saved-frames` and `fret` the same length, which is the invariant a return
  -- needs (`ConcFlatSim.RetMatch`) — the alternative, pushing the frame here,
  -- makes the two stacks differ in length between a call and its body.
  --
  -- The return-address cell then lies in the gap between the callee's window
  -- END and the caller's BASE, inside no window at all. That gap is exactly
  -- the slack D085's floor leaves (it is a `≤`, not an equality).
  -- …and the same read-backs for the RETURN itself. `do-ret` matches on the
  -- return stack and decides the budget, so a use site consumes the shape and
  -- budget equations here rather than rewrite through them.
  ≡ᵇ-self : ∀ (n : ℕ) → (n ≡ᵇ n) ≡ true
  ≡ᵇ-self zero    = refl
  ≡ᵇ-self (suc n) = ≡ᵇ-self n

  -- ★ a return that is owed, at the reservation in force, returns
  ret-pass : ∀ (b : ℕ) (fs : FlatState) (rpc : ℕ) (rs : List ℕ) → fret fs ≡ rpc ∷ rs → by-call (marks (falloc fs)) ≡ true → b ≡ frame-slots (falloc fs)
           → do-ret b (fret fs) fs ≡ record fs { falloc = leave-frame (falloc fs) ; fpc = rpc ; fret = rs }
  ret-pass b fs rpc rs e ce be rewrite e | ce | be = cong (λ t → ret-land t rpc rs fs) (≡ᵇ-self (frame-slots (falloc fs)))

  -- …and any other faults
  ret-fault-[] : ∀ (b : ℕ) (fs : FlatState) → fret fs ≡ [] → do-ret b (fret fs) fs ≡ flat-fault fs
  ret-fault-[] b fs e rewrite e = refl

  -- …a property both outcomes keep, the return's and the fault's (B1.7b); the return's
  -- branch is given what made it one: the owed return and the budget in force
  do-ret-keeps : ∀ (P : FlatState → Set) (b : ℕ) (rl : List ℕ) (fs : FlatState)
               → P (flat-fault fs)
               → (∀ p ps → rl ≡ p ∷ ps → b ≡ frame-slots (falloc fs)
                  → P (record fs { falloc = leave-frame (falloc fs) ; fpc = p ; fret = ps }))
               → P (do-ret b rl fs)
  do-ret-keeps P b []       fs pf ps′ = pf
  do-ret-keeps P b (p ∷ ps) fs pf ps′ = to (by-call (marks (falloc fs))) (b ≡ᵇ frame-slots (falloc fs)) refl
    where to : ∀ c t → (b ≡ᵇ frame-slots (falloc fs)) ≡ t → P (ret-land (c ∧ t) p ps fs)
          to true  true  e = ps′ p ps refl (≡ᵇ⇒≡ b (frame-slots (falloc fs)) (subst T (sym e) tt))
          to true  false _ = pf
          to false _     _ = pf

  -- THE RETURN'S READ-BACK, as the call's (`CallPost`): it faults, or it returns, with what
  -- made it one (the owed return, the budget in force) and where it lands
  data RetPost (b : ℕ) (fs : FlatState) : Set where
    rp-fault : do-ret b (fret fs) fs ≡ flat-fault fs → RetPost b fs
    rp-ret   : ∀ (p : ℕ) (ps : List ℕ) → fret fs ≡ p ∷ ps → by-call (marks (falloc fs)) ≡ true → b ≡ frame-slots (falloc fs)
             → do-ret b (fret fs) fs ≡ record fs { falloc = leave-frame (falloc fs) ; fpc = p ; fret = ps }
             → RetPost b fs

  retView : ∀ (b : ℕ) (fs : FlatState) → RetPost b fs
  retView b fs = go (fret fs) refl
    where
      go : ∀ rl → fret fs ≡ rl → RetPost b fs
      go []       e = rp-fault (ret-fault-[] b fs e)
      go (p ∷ ps) e = gate (by-call (marks (falloc fs))) (b ≡ᵇ frame-slots (falloc fs)) refl refl
        where
          no : by-call (marks (falloc fs)) ∧ (b ≡ᵇ frame-slots (falloc fs)) ≡ false → RetPost b fs
          no en = rp-fault (trans (cong (λ r → do-ret b r fs) e) (cong (λ t → ret-land t p ps fs) en))
          gate : ∀ c t → by-call (marks (falloc fs)) ≡ c → (b ≡ᵇ frame-slots (falloc fs)) ≡ t → RetPost b fs
          gate true  true  ec eb = let be = ≡ᵇ⇒≡ b (frame-slots (falloc fs)) (subst T (sym eb) tt)
                                   in rp-ret p ps e ec be (ret-pass b fs p ps e ec be)
          gate true  false ec eb = no (cong₂ _∧_ ec eb)
          gate false t     ec eb = no (cong₂ _∧_ ec eb)

  do-ret-pc-[] : ∀ (b : ℕ) (fs : FlatState) → fret fs ≡ []
               → fpc (do-ret b (fret fs) fs) ≡ fpc fs
  do-ret-pc-[] b fs e = cong fpc (ret-fault-[] b fs e)

  do-ret-pc-∷ : ∀ (b : ℕ) (fs : FlatState) (rpc : ℕ) (rs : List ℕ) → fret fs ≡ rpc ∷ rs → by-call (marks (falloc fs)) ≡ true → b ≡ frame-slots (falloc fs)
              → fpc (do-ret b (fret fs) fs) ≡ rpc
  do-ret-pc-∷ b fs rpc rs e ce be = cong fpc (ret-pass b fs rpc rs e ce be)

  do-ret-fret-[] : ∀ (b : ℕ) (fs : FlatState) → fret fs ≡ []
                 → fret (do-ret b (fret fs) fs) ≡ []
  do-ret-fret-[] b fs e = trans (cong fret (ret-fault-[] b fs e)) e

  do-ret-fret-∷ : ∀ (b : ℕ) (fs : FlatState) (rpc : ℕ) (rs : List ℕ) → fret fs ≡ rpc ∷ rs → by-call (marks (falloc fs)) ≡ true → b ≡ frame-slots (falloc fs)
                → fret (do-ret b (fret fs) fs) ≡ rs
  do-ret-fret-∷ b fs rpc rs e ce be = cong fret (ret-pass b fs rpc rs e ce be)

  do-ret-alloc : ∀ (b : ℕ) (fs : FlatState) (rpc : ℕ) (rs : List ℕ) → fret fs ≡ rpc ∷ rs → by-call (marks (falloc fs)) ≡ true → b ≡ frame-slots (falloc fs)
               → falloc (do-ret b (fret fs) fs) ≡ leave-frame (falloc fs)
  do-ret-alloc b fs rpc rs e ce be = cong falloc (ret-pass b fs rpc rs e ce be)

  grow-frame : ℕ → AllocState {FS} → AllocState {FS}
  grow-frame n alloc =
    record alloc { current-frame = shift-frame (current-frame alloc) n
                 ; frame-slots   = n }

  -- ENTERING THE BODY CLEARS ITS FRAME (Plan 0.54 rung D).
  --
  -- Without the clear, "the callee frame is unwritten" is FALSE abstractly: a
  -- closure applied twice at one depth grows into the SAME `shift-frame cf b`,
  -- which still holds the previous incarnation's writes. That is the exact
  -- mirror of the concrete `fresh-x86` problem, and postulating it would have
  -- been assuming something untrue. Clearing makes it hold BY COMPUTATION.
  --
  -- The hardware clears nothing; soundness comes from `Window` being
  -- one-directional (`FlatCorrespondence`), which claims a match only where the
  -- ABSTRACT cell is written — so a cleared cell asserts nothing about the
  -- stale concrete one. The weakening and the clear are a matched pair.
  -- …AND IT IS THE SPILL (plan 0.65 G2, 2026-08-16). The body's marker is
  -- where every arch's prologue moves the pending return from wherever its
  -- call left it into the cell `RetAddrs` names — x86-64's `call` had already
  -- done it, riscv64's `sd ra, 8b(sp)` does it here. Clearing `flink` is what
  -- says so, and it is what closes the window: from this state on, the head
  -- claim is about memory again.
  do-thunk : ℕ → FlatState → FlatState
  do-thunk b fs = record fs
    { floc   = record (floc fs)
                 { stackMem = clear-frame (stackMem (floc fs))
                                (shift-frame (current-frame (falloc fs)) b) b }
    ; falloc = grow-frame b (falloc fs)
    ; flink  = nothing
    ; fpc    = suc (fpc fs) }

  ----------------------------------------------------------------------
  -- THE CALL (Plan 0.54 rung D, D092) — modelled at last.
  --
  -- `exec-abstract instr-call-closure` is the IDENTITY, and it stays that way:
  -- the structured layer has no pc to transfer. Control transfer is the FLAT
  -- machine's business, exactly as jumps and returns are, so the call is
  -- modelled HERE — which is also where `fclosure` (the abstract mirror of the
  -- per-arch closure register `%r12`) lives.
  --
  -- Concretely `call *0x8(%r12)`: the closure record's SECOND cell holds the
  -- body's code address, and the call pushes the return address and jumps
  -- there. So, abstractly:
  --
  --   * the code address is `heapMem (sucHL hl)` for the closure pointer `hl`
  --     — a `SV-Code ℓ`, the label `instr-load-code-addr` wrote when the
  --     closure was built;
  --   * the body's entry is `find-thunk prog ℓ` — the CALL's scan (D082), not
  --     `find-label`: a body entry and a jump target are different provenances;
  --   * the return pc `suc (fpc fs)` is pushed on the ghost `fret`, and the
  --     caller's frame on `saved-frames` — ONE push each, which is the
  --     invariant a return needs (`ConcFlatSim.RetMatch`);
  --   * the frame entered is `enter-call`'s: one slot down, reserving nothing
  --     (D086).
  --
  -- Anything malformed — a closure register that is not a heap pointer, a
  -- second cell that is not a code address, a label with no body — HALTS,
  -- exactly as `do-jump nothing` does for an unresolvable jump. `with`-free and
  -- ENUMERATED (no catch-all) so a proof that has pinned the register's shape
  -- reduces here instead of getting stuck on the dispatch.
  ----------------------------------------------------------------------
  flat-halt : FlatState → FlatState
  flat-halt fs = record fs { floc = record (floc fs) { halted = true } }

  do-call-at : Maybe ℕ → FlatState → FlatState
  -- …and the call WRITES THE LINK as well as pushing the ghost return stack.
  -- The two are the same number; they are separate because the concrete
  -- machines write them at different moments (x86-64 both at once, riscv64 the
  -- link at `jalr` and the spill at the callee's prologue).
  do-call-at (just j) fs = record fs { falloc = enter-call (falloc fs)
                                     ; fret   = suc (fpc fs) ∷ fret fs
                                     ; flink  = just (suc (fpc fs))
                                     ; fpc    = j }
  -- B1.7b (D458): a call that names no body FAULTS (a run that does not fault
  -- calls bodies only)
  do-call-at nothing  fs = flat-fault fs

  do-call-code : AbstractTrace → Maybe (StoredValue FS) → FlatState → FlatState
  do-call-code prog (just (SV-Code ℓ))  fs = do-call-at (find-thunk prog ℓ) fs
  do-call-code prog (just (SV-Tag _))   fs = flat-fault fs
  do-call-code prog (just (SV-Lit _ _)) fs = flat-fault fs
  do-call-code prog (just (SV-Ptr _))   fs = flat-fault fs
  do-call-code prog nothing             fs = flat-fault fs

  do-call-sv : AbstractTrace → StoredValue FS → FlatState → FlatState
  do-call-sv prog (SV-Ptr (AtDynamic hl)) fs =
    do-call-code prog (heapMem (floc fs) (sucHL hl)) fs
  do-call-sv prog (SV-Ptr (AtStack _ _))  fs = flat-fault fs
  do-call-sv prog (SV-Tag _)              fs = flat-fault fs
  do-call-sv prog (SV-Lit _ _)            fs = flat-fault fs
  do-call-sv prog (SV-Code _)             fs = flat-fault fs

  do-call : AbstractTrace → FlatState → FlatState
  do-call prog fs = do-call-sv prog (fclosure fs) fs

  -- THE CALL'S READ-BACK — two outcomes, and every consumer wants only these.
  --
  -- `do-call` dispatches through three levels (the closure register's shape,
  -- the cell it points at, the label scan), which is twelve rows. Every
  -- invariant downstream would otherwise repeat that enumeration to learn the
  -- one thing it needs: a call either HALTS or ENTERS. So the enumeration is
  -- done ONCE, here, and handed back as an equation the consumer rewrites with
  -- — the same shape as the `do-ret-*` read-backs above.
  data CallPost (prog : AbstractTrace) (fs : FlatState) : Set where
    cp-fault : do-call prog fs ≡ flat-fault fs → CallPost prog fs
    -- …carrying WHICH body it entered: the label it resolved and the scan
    -- equation. Without those the post-call pc is an opaque number, and the
    -- consumer cannot say what instruction the callee is about to run
    -- (`find-thunk-sound` turns them into exactly that).
    -- (B1.7b: …and the closure's cell and its code word, what `Emitted.em-call-site` was)
    cp-enter : ∀ (ℓ : LabelId) (j : ℕ) (hl : HeapLocation)
             → fclosure fs ≡ SV-Ptr (AtDynamic hl)
             → heapMem (floc fs) (sucHL hl) ≡ just (SV-Code ℓ)
             → find-thunk prog ℓ ≡ just j
             → do-call prog fs ≡ record fs { falloc = enter-call (falloc fs)
                                           ; fret   = suc (fpc fs) ∷ fret fs
                                           ; flink  = just (suc (fpc fs))
                                           ; fpc    = j }
             → CallPost prog fs

  callView : ∀ (prog : AbstractTrace) (fs : FlatState) → CallPost prog fs
  callView prog fs = go-sv (fclosure fs) refl
    where
      go-at : ∀ (mj : Maybe ℕ) (hl : HeapLocation) (ℓ : LabelId)
            → fclosure fs ≡ SV-Ptr (AtDynamic hl)
            → heapMem (floc fs) (sucHL hl) ≡ just (SV-Code ℓ)
            → find-thunk prog ℓ ≡ mj → CallPost prog fs
      go-at (just j) hl ℓ ceq heq feq =
        cp-enter ℓ j hl ceq heq feq (trans (cong (λ z → do-call-sv prog z fs) ceq)
                   (trans (cong (λ z → do-call-code prog z fs) heq)
                          (cong (λ z → do-call-at z fs) feq)))
      go-at nothing hl ℓ ceq heq feq =
        cp-fault (trans (cong (λ z → do-call-sv prog z fs) ceq)
                (trans (cong (λ z → do-call-code prog z fs) heq)
                       (cong (λ z → do-call-at z fs) feq)))
      go-code : ∀ (mv : Maybe (StoredValue FS)) (hl : HeapLocation)
              → fclosure fs ≡ SV-Ptr (AtDynamic hl)
              → heapMem (floc fs) (sucHL hl) ≡ mv → CallPost prog fs
      go-code (just (SV-Code ℓ))  hl ceq heq = go-at (find-thunk prog ℓ) hl ℓ ceq heq refl
      go-code (just (SV-Tag _))   hl ceq heq =
        cp-fault (trans (cong (λ z → do-call-sv prog z fs) ceq)
                       (cong (λ z → do-call-code prog z fs) heq))
      go-code (just (SV-Lit _ _)) hl ceq heq =
        cp-fault (trans (cong (λ z → do-call-sv prog z fs) ceq)
                       (cong (λ z → do-call-code prog z fs) heq))
      go-code (just (SV-Ptr _))   hl ceq heq =
        cp-fault (trans (cong (λ z → do-call-sv prog z fs) ceq)
                       (cong (λ z → do-call-code prog z fs) heq))
      go-code nothing             hl ceq heq =
        cp-fault (trans (cong (λ z → do-call-sv prog z fs) ceq)
                       (cong (λ z → do-call-code prog z fs) heq))
      go-sv : ∀ (v : StoredValue FS) → fclosure fs ≡ v → CallPost prog fs
      go-sv (SV-Ptr (AtDynamic hl)) ceq =
        go-code (heapMem (floc fs) (sucHL hl)) hl ceq refl
      go-sv (SV-Ptr (AtStack _ _))  ceq = cp-fault (cong (λ z → do-call-sv prog z fs) ceq)
      go-sv (SV-Tag _)              ceq = cp-fault (cong (λ z → do-call-sv prog z fs) ceq)
      go-sv (SV-Lit _ _)            ceq = cp-fault (cong (λ z → do-call-sv prog z fs) ceq)
      go-sv (SV-Code _)             ceq = cp-fault (cong (λ z → do-call-sv prog z fs) ceq)

  -- B1.7b (D458): A STEP THAT DOES NOT FAULT PASSED ITS GATE. A call that does
  -- not fault names a body through its closure's cell; a return that does not
  -- fault was owed, at the reservation in force. (`RunWF`/`RunLow` read these
  -- off a sound run: the facts the arch layer's call and return steps need.)
  private
    fault≢ : ∀ {fs : FlatState} → LocState.faulted (floc (flat-fault fs)) ≡ false → ⊥
    fault≢ ()

  call-ok : ∀ (prog : AbstractTrace) (fs : FlatState) → LocState.faulted (floc (do-call prog fs)) ≡ false
          → Σ HeapLocation (λ hl → Σ LabelId (λ ℓ → Σ ℕ (λ j →
              (fclosure fs ≡ SV-Ptr (AtDynamic hl)) × (heapMem (floc fs) (sucHL hl) ≡ just (SV-Code ℓ)) × (find-thunk prog ℓ ≡ just j))))
  call-ok prog fs nf = go (callView prog fs)
    where
      go : CallPost prog fs → Σ HeapLocation (λ hl → Σ LabelId (λ ℓ → Σ ℕ (λ j →
             (fclosure fs ≡ SV-Ptr (AtDynamic hl)) × (heapMem (floc fs) (sucHL hl) ≡ just (SV-Code ℓ)) × (find-thunk prog ℓ ≡ just j))))
      go (cp-fault e) = ⊥-elim (fault≢ {fs} (subst (λ t → LocState.faulted (floc t) ≡ false) e nf))
      go (cp-enter ℓ j hl ce he fq e) = hl , ℓ , j , ce , he , fq

  ret-ok : ∀ (b : ℕ) (fs : FlatState) → LocState.faulted (floc (do-ret b (fret fs) fs)) ≡ false
         → Σ ℕ (λ rpc → Σ (List ℕ) (λ rest → fret fs ≡ rpc ∷ rest)) × (b ≡ frame-slots (falloc fs))
  ret-ok b fs nf = go (retView b fs)
    where
      go : RetPost b fs → Σ ℕ (λ rpc → Σ (List ℕ) (λ rest → fret fs ≡ rpc ∷ rest)) × (b ≡ frame-slots (falloc fs))
      go (rp-fault e) = ⊥-elim (fault≢ {fs} (subst (λ t → LocState.faulted (floc t) ≡ false) e nf))
      go (rp-ret p ps e _ be _) = (p , ps , e) , be

  -- B1.7b (D458): THE SLOT GATE, read back. Passed, the straight step is the
  -- plain one; a straight step that did not fault passed it; passed at an
  -- instruction addressing `k`, `k` is inside the frame.
  straight-pass : ∀ i fs → gate-ok i (floc fs) (falloc fs) ≡ true → flat-step-straight i fs ≡ straight-go i fs
  straight-pass i fs e = cong (λ b → straight-at b i fs) e

  -- plan 0.159 R4 (D531): a move whose register check passed is the plain move
  load-go : ∀ src r fs → load-ok? src r (floc fs) ≡ true
          → straight-go (instr-load src r) fs ≡ record fs { floc = load-src src r (floc fs) (falloc fs) ; fpc = suc (fpc fs) }
  load-go src r fs e = cong (λ b → record fs { floc = reg-guard b (floc fs) (load-src src r (floc fs) (falloc fs)) ; fpc = suc (fpc fs) }) e

  store-go : ∀ r p fs → store-ok? r p (floc fs) ≡ true
           → straight-go (instr-store r p) fs ≡ record fs { floc = store-place r p (floc fs) (falloc fs) ; fpc = suc (fpc fs) }
  store-go r p fs e = cong (λ b → record fs { floc = reg-guard b (floc fs) (store-place r p (floc fs) (falloc fs)) ; fpc = suc (fpc fs) }) e

  straight-ok : ∀ i fs → LocState.faulted (floc (flat-step-straight i fs)) ≡ false → gate-ok i (floc fs) (falloc fs) ≡ true
  straight-ok i fs nf = go (gate-ok i (floc fs) (falloc fs)) refl
    where
      go : ∀ b → gate-ok i (floc fs) (falloc fs) ≡ b → gate-ok i (floc fs) (falloc fs) ≡ true
      go true  e = e
      go false e = ⊥-elim (fault≢ {fs} (subst (λ b → LocState.faulted (floc (straight-at b i fs)) ≡ false) e nf))

  slot-in : ∀ i loc (al : AllocState {FS}) {k} → slot-of i ≡ just k → gate-ok i loc al ≡ true → k < frame-slots al
  slot-in i loc al {k} sk ok = <ᵇ⇒< k (frame-slots al) (subst T (sym (trans (sym (cong (λ m → gate-at m i loc al) sk)) ok)) tt)

  slot-ok-in : ∀ i loc (al : AllocState {FS}) {k} → slot-of i ≡ just k → k < frame-slots al → gate-ok i loc al ≡ true
  slot-ok-in i loc al {k} sk lt = trans (cong (λ m → gate-at m i loc al) sk) (T-true (<⇒<ᵇ lt))
    where
      T-true : ∀ {b} → T b → b ≡ true
      T-true {true} _ = refl

  -- a straight step either faulted at the gate or is the plain step
  data StraightPost (i : AbstractInstr) (fs : FlatState) : Set where
    sp-fault : flat-step-straight i fs ≡ flat-fault fs → StraightPost i fs
    sp-go    : gate-ok i (floc fs) (falloc fs) ≡ true → flat-step-straight i fs ≡ straight-go i fs → StraightPost i fs

  straightView : ∀ i fs → StraightPost i fs
  straightView i fs = go (gate-ok i (floc fs) (falloc fs)) refl
    where
      go : ∀ b → gate-ok i (floc fs) (falloc fs) ≡ b → StraightPost i fs
      go true  e = sp-go e (straight-pass i fs e)
      go false e = sp-fault (cong (λ b → straight-at b i fs) e)

  -- …and the register it reads. `mov %r12, %rdi` at the flat level: the
  -- closure register is a FlatState field (`exec-abstract` treats the
  -- instruction as the identity precisely because of that), so until now
  -- NOTHING ever wrote it and every call would have found the entry filler.
  do-save-closure : FlatState → FlatState
  do-save-closure fs = record fs { fclosure = readReg (regs (floc fs)) Input1
                                 ; fpc      = suc (fpc fs) }

  -- D770 (plan 0.111 S3a): through D642's register check of `Input1`
  save-closure-at : Bool → FlatState → FlatState
  save-closure-at true  fs = do-save-closure fs
  save-closure-at false fs = flat-fault (record fs { fpc = suc (fpc fs) })

  -- what holds after the save and after its fault holds after the checked save
  save-keeps : ∀ (P : FlatState → Set) b fs → P (do-save-closure fs) → P (flat-fault (record fs { fpc = suc (fpc fs) }))
             → P (save-closure-at b fs)
  save-keeps P true  fs pg pf = pg
  save-keeps P false fs pg pf = pf

  -- ★ plan 0.159 shape 1: a word pushed (a frame of one word entered, the word its slot 0) and popped (the slot
  -- read, the frame left; a fault where the frame in force is not a push's)
  push-mem : StoredValue FS → AllocState {FS} → LocState FS → LocState FS
  push-mem v al s = writeLocToStack s (current-frame al) 0 v

  push-word : StoredValue FS → FlatState → FlatState
  push-word v fs = record fs { floc = push-mem v (enter-frame 1 (falloc fs)) (floc fs)
                             ; falloc = enter-frame 1 (falloc fs) ; fpc = suc (fpc fs) }

  -- (a word in memory, tested as a branch tests a tag: null, only on; a word that is neither a tag nor a pointer, or
  -- none, a fault)
  push-if : Maybe Bool → Maybe (StoredValue FS) → FlatState → FlatState
  push-if (just true)  w        fs = record fs { fpc = suc (fpc fs) }
  push-if (just false) (just v) fs = push-word v fs
  push-if (just false) nothing  fs = flat-fault fs
  push-if nothing      w        fs = flat-fault fs

  -- (a register's word, through D642's check, as a store's)
  do-push : AbstractReg → FlatState → FlatState
  do-push r fs = push-if (just false) (opndWord (floc fs) (ro-reg r)) fs

  -- (the other tree walks W4) its word read as a memory branch's (`reg-test`'s `cd-mem`): through a stack pointer
  -- only inside the live frames (the frame gate), as every operand in memory is
  do-push-at : AbstractReg → ℕ → FlatState → FlatState
  do-push-at r k fs = push-if (reg-test (falloc fs) (floc fs) (cd-mem r k)) (opndWord (floc fs) (ro-at r k)) fs

  pop-mem : AbstractReg → Maybe (StoredValue FS) → LocState FS → LocState FS
  pop-mem r (just v) s = record s { regs = writeReg (regs s) r v }
  pop-mem r nothing  s = record s { halted = true ; faulted = true }

  pop-at : Bool → AbstractReg → FlatState → FlatState
  pop-at true  r fs = record fs { floc = pop-mem r (stackMem (floc fs) (current-frame (falloc fs)) 0) (floc fs)
                                ; falloc = leave-frame (falloc fs) ; fpc = suc (fpc fs) }
  pop-at false r fs = flat-fault fs

  -- the pop's gate: a register of the arch's, and the frame in force a pushed word's
  pop-ok : AbstractReg → AllocState {FS} → Bool
  pop-ok r al = regIn FS r ∧ (frame-slots al ≡ᵇ 1) ∧ by-push (saved-frames al) (marks al)

  do-pop : AbstractReg → FlatState → FlatState
  do-pop r fs = pop-at (pop-ok r (falloc fs)) r fs

  flink-push-if : ∀ t w fs → flink (push-if t w fs) ≡ flink fs
  flink-push-if (just true)  w        fs = refl
  flink-push-if (just false) (just v) fs = refl
  flink-push-if (just false) nothing  fs = refl
  flink-push-if nothing      w        fs = refl

  flink-pop : ∀ b r fs → flink (pop-at b r fs) ≡ flink fs
  flink-pop true  r fs = refl
  flink-pop false r fs = refl

  flat-exec-instr : AbstractInstr → AbstractTrace → FlatState → FlatState
  flat-exec-instr (instr-ctrl (c-label _))               _    fs = record fs { fpc = suc (fpc fs) }
  flat-exec-instr (instr-ctrl (c-entry _ b))             _    fs = do-thunk b fs
  -- plan 0.107: the program's start reserves the outermost frame as an entry
  -- does (the heap register is a target's concern; the abstract heap starts at
  -- its base by construction).
  flat-exec-instr (instr-ctrl (c-start b rsv))               _    fs = do-thunk b fs
  -- D320: the program leaves — the run is over, and over by the Host's `leave`.
  flat-exec-instr (instr-ctrl c-leave)                   _    fs =
    record fs { floc = record (floc fs) { halted = true ; left = true } }
  -- D245: a direct call enters the named function, as a closure call enters
  -- the body its closure names.
  flat-exec-instr (instr-ctrl (c-call-fn f))             prog fs = do-call-at (find-fn prog f) fs
  flat-exec-instr (instr-ctrl (c-ret b))                 _    fs = do-ret b (fret fs) fs
  flat-exec-instr (instr-ctrl (c-push r))                _    fs = do-push r fs
  flat-exec-instr (instr-ctrl (c-pop r))                 _    fs = do-pop r fs
  flat-exec-instr (instr-ctrl (c-push-at r k))           _    fs = do-push-at r k fs
  flat-exec-instr (instr-ctrl (c-keep r))                _    fs = do-push r fs
  flat-exec-instr (instr-ctrl (c-call-top f))            prog fs = do-call-at (find-fn prog f) fs
  flat-exec-instr (instr-ctrl (c-jmp n))                 prog fs = do-jump (find-label prog n) fs
  flat-exec-instr (instr-ctrl (c-branch-tag-zero n))     prog fs =
    do-branch-test (tag-test (flat-read-tag (falloc fs) (floc fs))) n prog fs
  -- D630: a register's word tested, the jump when the test is `z`
  flat-exec-instr (instr-ctrl (c-branch-reg r z n))      prog fs =
    do-branch-test (polar z (reg-test (falloc fs) (floc fs) r)) n prog fs
  flat-exec-instr (instr-reg-op out-nz)                  _    fs =
    do-nz (readReg (regs (floc fs)) Output) fs
  flat-exec-instr (instr-reg-op out-z)                   _    fs = flat-step-straight (instr-reg-op out-z) fs
  flat-exec-instr (instr-reg-op (r-dead d₀))                   _    fs = flat-step-straight (instr-reg-op (r-dead d₀)) fs
  flat-exec-instr (instr-reg-op (r-bit d₀))                   _    fs = flat-step-straight (instr-reg-op (r-bit d₀)) fs
  -- the CALL transfers control (D092) and the closure register is flat state
  flat-exec-instr instr-call-closure                     prog fs = do-call prog fs
  flat-exec-instr instr-save-closure-reg                 _    fs = save-closure-at (regRd (floc fs) Input1) fs
  -- the four %rsp-moving instructions also MOVE THE FRAME
  {-# CATCHALL #-}
  flat-exec-instr i                                      _    fs = flat-step-straight i fs

  ------------------------------------------------------------------------
  -- D153 / plan 0.88 A: RELOCATION, the state half — first component.
  --
  -- `comp-value-realized` must relate the composite's run to `g`'s own run,
  -- and `flat-exec-instr` takes the WHOLE program. But it only ever LOOKS at
  -- it for label resolution (`c-jmp`, the two branches) and `do-call`.
  -- Everything else ignores the program entirely, so for those instructions
  -- relocation is free — the step does not know which trace it is embedded in.
  --
  -- `ProgFree` names exactly that. The control instructions that DO consult
  -- the program are `⊥` here; they need the label-agreement side condition
  -- (`ft-go-++-miss`) instead, which is the other component.
  --
  -- Enumerated because `flat-exec-instr`'s catch-all does not reduce on a
  -- variable instruction — the recurring cost this module already documents.
  ------------------------------------------------------------------------
  ------------------------------------------------------------------------
  -- RELOCATION IS A SIMULATION, not an equation (plan 0.88 A).
  --
  -- Running `t₂` inside `t₁ ++ t₂` is NOT `shift (running t₂ alone)` as a
  -- plain equality, because `do-ret (pc' ∷ rest) fs` sets `fpc := pc'` from
  -- the RETURN-PC STACK. Those saved pcs are in the surrounding trace's
  -- coordinates, so the shift has to be carried by `fret` as well as by
  -- `fpc` — i.e. the induction preserves a RELATION, and the relation is the
  -- artifact, not the equation. (This is almost certainly why the deleted
  -- `CataAtRelocate` was a module rather than a lemma.)
  --
  -- `floc`/`falloc` are shared outright: no instruction's effect on memory,
  -- registers or the allocator depends on where in a trace it sits.
  ------------------------------------------------------------------------
  Shifted : ℕ → FlatState → FlatState → Set
  Shifted d fs fs' =
      (floc fs ≡ floc fs')
    × (falloc fs ≡ falloc fs')
    × (fpc fs ≡ d + fpc fs')
    × (fret fs ≡ map (d +_) (fret fs'))
    -- `flink` is a RETURN PC too (`do-call-at` sets it to `suc (fpc fs)`
    -- alongside pushing the same number on `fret`), so it shifts exactly as
    -- `fret` does. Stating it as plain equality made the call case false.
    × (flink fs ≡ mmap (d +_) (flink fs'))
    -- `fclosure` is a closure POINTER, not a pc, so it is equated outright.
    -- It needs to be in the relation because `do-call` dispatches on it.
    × (fclosure fs ≡ fclosure fs')

  ProgFree : AbstractInstr → Set
  ProgFree (instr-ctrl (c-jmp _))                 = ⊥
  ProgFree (instr-ctrl (c-branch-tag-zero _))     = ⊥
  ProgFree (instr-ctrl (c-branch-reg _ _ _))      = ⊥
  ProgFree instr-call-closure                     = ⊥
  ProgFree (instr-ctrl (c-call-fn _))             = ⊥
  ProgFree (instr-ctrl (c-call-top _))            = ⊥
  {-# CATCHALL #-}
  ProgFree _                                      = ⊤

  -- A STRAIGHT step preserves the relation, unconditionally. `flat-step-
  -- straight` reads only `floc`/`falloc` (which the relation equates), bumps
  -- `fpc` by one on both sides, and leaves `fret`/`flink` alone — so the shift
  -- `d` is untouched. This is the bulk of the induction; what remains is the
  -- control instructions, and they are exactly the ones with a side condition:
  -- `c-jmp`/branches need label agreement (`ft-go-++-miss`), `c-ret` needs the
  -- `fret` component of the relation that motivated it.
  shifted-straight : ∀ (d : ℕ) (i : AbstractInstr) (fs fs' : FlatState)
                   → Shifted d fs fs'
                   → Shifted d (flat-step-straight i fs) (flat-step-straight i fs')
  -- (B1.7b, D470: the gates read only `floc`/`falloc`, which the relation equates, so
  -- both sides pass them or both fault)
  shifted-straight d i fs fs' sh =
    subst (λ b → Shifted d (straight-at b i fs) (flat-step-straight i fs'))
          (sym (cong₂ (gate-ok i) (proj₁ sh) (proj₁ (proj₂ sh)))) (at (gate-ok i (floc fs') (falloc fs')) sh)
    where
      at : ∀ b → Shifted d fs fs' → Shifted d (straight-at b i fs) (straight-at b i fs')
      at true (lo , al , pc , rt , lk , cl) rewrite lo | al =
        refl , refl , trans (cong suc pc) (sym (+-suc d (fpc fs'))) , rt , lk , cl
      at false (lo , al , pc , rt , lk , cl) =
        cong (λ L → record L { halted = true ; faulted = true }) lo , al , pc , rt , lk , cl

  -- `c-label` and `c-thunk`: both bump the pc by one and touch neither `fret`
  -- nor the program, so they preserve the relation for the same reason a
  -- straight step does. `c-thunk` additionally rewrites `floc`/`falloc`, but
  -- only from `floc`/`falloc`, which the relation equates.
  shifted-label : ∀ (d : ℕ) (fs fs' : FlatState) → Shifted d fs fs'
                → Shifted d (record fs { fpc = suc (fpc fs) })
                            (record fs' { fpc = suc (fpc fs') })
  shifted-label d fs fs' (lo , al , pc , rt , lk , cl) =
    lo , al , trans (cong suc pc) (sym (+-suc d (fpc fs'))) , rt , lk , cl

  -- D320: leaving changes only the location's two flags, alike on both sides.
  shifted-leave : ∀ (d : ℕ) (fs fs' : FlatState) → Shifted d fs fs'
                → Shifted d (record fs { floc = record (floc fs) { halted = true ; left = true } })
                            (record fs' { floc = record (floc fs') { halted = true ; left = true } })
  shifted-leave d fs fs' (lo , al , pc , rt , lk , cl) =
    cong (λ L → record L { halted = true ; left = true }) lo , al , pc , rt , lk , cl

  shifted-thunk : ∀ (d b : ℕ) (fs fs' : FlatState) → Shifted d fs fs'
                → Shifted d (do-thunk b fs) (do-thunk b fs')
  shifted-thunk d b fs fs' (lo , al , pc , rt , lk , cl) =
      cong₂ (λ L A → record L { stackMem = clear-frame (stackMem L)
                                  (shift-frame (current-frame A) b) b }) lo al
    , cong (grow-frame b) al
    , trans (cong suc pc) (sym (+-suc d (fpc fs')))
    , rt , refl , cl

  -- `c-ret` is the case that MOTIVATED the relation: it restores a pc from
  -- `fret`, so the shift survives only because `fret` carries it. With the
  -- return stacks related, both sides take the same branch and the restored
  -- pc is shifted by construction.
  shifted-ret-aux : ∀ (d b : ℕ) (rl rl' : List ℕ) (fs fs' : FlatState)
                  → Shifted d fs fs' → rl ≡ map (d +_) rl'
                  → Shifted d (do-ret b rl fs) (do-ret b rl' fs')
  shifted-ret-aux d b .[] [] fs fs' (lo , al , pc , rt , lk , cl) refl =
      cong (λ L → record L { halted = true ; faulted = true }) lo , al , pc , rt , lk , cl
  shifted-ret-aux d b .((d + p) ∷ map (d +_) rest) (p ∷ rest) fs fs'
                  (lo , al , pc , rt , lk , cl) refl =
    to (by-call (marks (falloc fs)) ∧ (b ≡ᵇ frame-slots (falloc fs))) (by-call (marks (falloc fs')) ∧ (b ≡ᵇ frame-slots (falloc fs')))
       (cong (λ A → by-call (marks A) ∧ (b ≡ᵇ frame-slots A)) al)
    where
      -- both sides decide the same budget: the relation equates the allocators
      to : ∀ t t′ → t ≡ t′ → Shifted d (ret-land t (d + p) (map (d +_) rest) fs) (ret-land t′ p rest fs')
      to true  .true  refl = lo , cong leave-frame al , refl , refl , lk , cl
      to false .false refl = cong (λ L → record L { halted = true ; faulted = true }) lo , al , pc , rt , lk , cl

  shifted-ret : ∀ (d b : ℕ) (fs fs' : FlatState) → Shifted d fs fs'
              → Shifted d (do-ret b (fret fs) fs) (do-ret b (fret fs') fs')
  shifted-ret d b fs fs' sh@(_ , _ , _ , rt , _ , _) =
    shifted-ret-aux d b (fret fs) (fret fs') fs fs' sh rt

  -- `c-jmp` / the branches: the ONLY cases with a side condition, and it is
  -- exactly label agreement. Given the resolved target is shifted by `d`, both
  -- sides jump to corresponding pcs; if it resolves to nothing, both halt.
  shifted-jump : ∀ (d : ℕ) (mj mj' : Maybe ℕ) (fs fs' : FlatState)
               → Shifted d fs fs' → mj ≡ mmap (d +_) mj'
               → Shifted d (do-jump mj fs) (do-jump mj' fs')
  shifted-jump d .(just (d + p)) (just p) fs fs' (lo , al , pc , rt , lk , cl) refl =
    lo , al , refl , rt , lk , cl
  shifted-jump d .nothing nothing fs fs' (lo , al , pc , rt , lk , cl) refl =
    cong (λ L → record L { halted = true }) lo , al , pc , rt , lk , cl

  -- The condition is computed from each side's own `floc`; the relation
  -- equates those, so the caller supplies the resulting equation rather than
  -- this lemma re-deriving it.
  shifted-branch : ∀ (d : ℕ) (b b' : Bool) (mj mj' : Maybe ℕ) (fs fs' : FlatState)
                 → Shifted d fs fs' → b ≡ b' → mj ≡ mmap (d +_) mj'
                 → Shifted d (do-branch-at b mj fs) (do-branch-at b' mj' fs')
  shifted-branch d true  .true  mj mj' fs fs' sh refl eq = shifted-jump d mj mj' fs fs' sh eq
  shifted-branch d false .false mj mj' fs fs' sh refl _  = shifted-label d fs fs' sh

  -- The four frame instructions. Same shape as a straight step — everything
  -- read comes from `floc`/`falloc`, pc bumps by one — with an extra allocator
  -- transform applied on top.
  shifted-frame : ∀ (d : ℕ) (i : AbstractInstr)
                    (gA : AllocState {FS} → AllocState {FS}) (fs fs' : FlatState)
                → Shifted d fs fs'
                → Shifted d (flat-step-frame i gA fs) (flat-step-frame i gA fs')
  shifted-frame d i gA fs fs' (lo , al , pc , rt , lk , cl) =
      cong₂ (λ L A → proj₁ (exec-abstract i L A)) lo al
    , cong₂ (λ L A → gA (proj₂ (exec-abstract i L A))) lo al
    , trans (cong suc pc) (sym (+-suc d (fpc fs')))
    , rt , lk , cl

  shifted-save-closure : ∀ (d : ℕ) (fs fs' : FlatState) → Shifted d fs fs'
                       → Shifted d (do-save-closure fs) (do-save-closure fs')
  shifted-save-closure d fs fs' (lo , al , pc , rt , lk , cl) =
      lo , al , trans (cong suc pc) (sym (+-suc d (fpc fs'))) , rt , lk
    , cong (λ L → readReg (regs L) Input1) lo

  -- `flat-halt` is relation-preserving: it touches only `halted`, which lives
  -- in `floc`, and the relation equates `floc` outright.
  shifted-halt : ∀ (d : ℕ) (fs fs' : FlatState) → Shifted d fs fs'
               → Shifted d (flat-halt fs) (flat-halt fs')
  shifted-halt d fs fs' (lo , al , pc , rt , lk , cl) =
    cong (λ L → record L { halted = true }) lo , al , pc , rt , lk , cl

  -- …and so is `flat-fault` (B1.7b: a call or a return that fails faults)
  shifted-fault : ∀ (d : ℕ) (fs fs' : FlatState) → Shifted d fs fs'
                → Shifted d (flat-fault fs) (flat-fault fs')
  shifted-fault d fs fs' (lo , al , pc , rt , lk , cl) =
    cong (λ L → record L { halted = true ; faulted = true }) lo , al , pc , rt , lk , cl

  shifted-push-word : ∀ (d : ℕ) v v' (fs fs' : FlatState) → Shifted d fs fs' → v ≡ v'
                    → Shifted d (push-word v fs) (push-word v' fs')
  shifted-push-word d v .v fs fs' (lo , al , pc , rt , lk , cl) refl =
      cong₂ (λ L A → push-mem v (enter-frame 1 A) L) lo al
    , cong (enter-frame 1) al , trans (cong suc pc) (sym (+-suc d (fpc fs'))) , rt , lk , cl

  shifted-push-if : ∀ (d : ℕ) t w w' (fs fs' : FlatState) → Shifted d fs fs' → w ≡ w'
                  → Shifted d (push-if t w fs) (push-if t w' fs')
  shifted-push-if d (just true)  w        .w        fs fs' sh refl = shifted-label d fs fs' sh
  shifted-push-if d (just false) (just v) .(just v) fs fs' sh refl = shifted-push-word d v v fs fs' sh refl
  shifted-push-if d (just false) nothing  .nothing  fs fs' sh refl = shifted-fault d fs fs' sh
  shifted-push-if d nothing      w        .w        fs fs' sh refl = shifted-fault d fs fs' sh

  shifted-push : ∀ (d : ℕ) (r : AbstractReg) (fs fs' : FlatState) → Shifted d fs fs'
               → Shifted d (do-push r fs) (do-push r fs')
  shifted-push d r fs fs' sh@(lo , _) = shifted-push-if d (just false) _ _ fs fs' sh (cong (λ L → opndWord L (ro-reg r)) lo)

  shifted-push-at : ∀ (d : ℕ) (r : AbstractReg) (k : ℕ) (fs fs' : FlatState) → Shifted d fs fs'
                  → Shifted d (do-push-at r k fs) (do-push-at r k fs')
  shifted-push-at d r k fs fs' sh@(lo , al , _) =
    subst (λ t → Shifted d (push-if t (opndWord (floc fs) (ro-at r k)) fs) (do-push-at r k fs'))
          (cong₂ (λ A L → reg-test A L (cd-mem r k)) (sym al) (sym lo))
          (shifted-push-if d (reg-test (falloc fs') (floc fs') (cd-mem r k)) _ _ fs fs' sh (cong (λ L → opndWord L (ro-at r k)) lo))

  -- (both sides in one kind of frame: the relation equates the allocators)
  shifted-pop-at : ∀ (d : ℕ) b b' (r : AbstractReg) (fs fs' : FlatState) → Shifted d fs fs' → b ≡ b'
                 → Shifted d (pop-at b r fs) (pop-at b' r fs')
  shifted-pop-at d true  .true  r fs fs' (lo , al , pc , rt , lk , cl) refl =
      cong₂ (λ L A → pop-mem r (stackMem L (current-frame A) 0) L) lo al
    , cong leave-frame al , trans (cong suc pc) (sym (+-suc d (fpc fs'))) , rt , lk , cl
  shifted-pop-at d false .false r fs fs' sh refl = shifted-fault d fs fs' sh

  shifted-pop : ∀ (d : ℕ) (r : AbstractReg) (fs fs' : FlatState) → Shifted d fs fs'
              → Shifted d (do-pop r fs) (do-pop r fs')
  shifted-pop d r fs fs' sh@(_ , al , _) = shifted-pop-at d _ _ r fs fs' sh (cong (pop-ok r) al)

  -- `instr-call-closure`. It reads the program (the thunk scan) AND pushes a
  -- return pc onto both `fret` and `flink` — which is what forced `flink` to
  -- be shifted rather than equal. Given the scan agrees up to the shift, both
  -- sides push corresponding return pcs and land at corresponding entries.
  shifted-call-at : ∀ (d : ℕ) (mj mj' : Maybe ℕ) (fs fs' : FlatState)
                  → Shifted d fs fs' → mj ≡ mmap (d +_) mj'
                  → Shifted d (do-call-at mj fs) (do-call-at mj' fs')
  shifted-call-at d .(just (d + j)) (just j) fs fs' (lo , al , pc , rt , lk , cl) refl =
      lo , cong enter-call al , refl
    , cong₂ _∷_ (trans (cong suc pc) (sym (+-suc d (fpc fs')))) rt
    , cong (λ z → just z) (trans (cong suc pc) (sym (+-suc d (fpc fs'))))
    , cl
  shifted-call-at d .nothing nothing fs fs' sh refl = shifted-fault d fs fs' sh

  -- `do-call` dispatches through three levels — the closure register's shape,
  -- the cell it points at, the label scan — so relocation follows it down.
  -- `fclosure` and `floc` are equated by the relation, so both sides take the
  -- same branch at every level; only the scan differs, and that is the
  -- hypothesis.
  shifted-call-code : ∀ (d : ℕ) (mv : Maybe (StoredValue FS))
                        (t₁ t₂ : AbstractTrace) (fs fs' : FlatState)
                    → (∀ tg → find-thunk (t₁ ++ t₂) tg ≡ mmap (d +_) (find-thunk t₂ tg))
                    → Shifted d fs fs'
                    → Shifted d (do-call-code (t₁ ++ t₂) mv fs) (do-call-code t₂ mv fs')
  shifted-call-code d (just (SV-Code ℓ))  t₁ t₂ fs fs' ft sh =
    shifted-call-at d (find-thunk (t₁ ++ t₂) ℓ) (find-thunk t₂ ℓ) fs fs' sh (ft ℓ)
  shifted-call-code d (just (SV-Tag _))   t₁ t₂ fs fs' _ sh = shifted-fault d fs fs' sh
  shifted-call-code d (just (SV-Lit _ _)) t₁ t₂ fs fs' _ sh = shifted-fault d fs fs' sh
  shifted-call-code d (just (SV-Ptr _))   t₁ t₂ fs fs' _ sh = shifted-fault d fs fs' sh
  shifted-call-code d nothing             t₁ t₂ fs fs' _ sh = shifted-fault d fs fs' sh

  shifted-call-sv : ∀ (d : ℕ) (sv : StoredValue FS)
                      (t₁ t₂ : AbstractTrace) (fs fs' : FlatState)
                  → (∀ tg → find-thunk (t₁ ++ t₂) tg ≡ mmap (d +_) (find-thunk t₂ tg))
                  → Shifted d fs fs'
                  → Shifted d (do-call-sv (t₁ ++ t₂) sv fs) (do-call-sv t₂ sv fs')
  shifted-call-sv d (SV-Ptr (AtDynamic hl)) t₁ t₂ fs fs' ft sh@(lo , _) =
    subst (λ mv → Shifted d (do-call-code (t₁ ++ t₂) (heapMem (floc fs) (sucHL hl)) fs)
                            (do-call-code t₂ mv fs'))
          (cong (λ L → heapMem L (sucHL hl)) lo)
          (shifted-call-code d (heapMem (floc fs) (sucHL hl)) t₁ t₂ fs fs' ft sh)
  shifted-call-sv d (SV-Ptr (AtStack _ _)) t₁ t₂ fs fs' _ sh = shifted-fault d fs fs' sh
  shifted-call-sv d (SV-Tag _)             t₁ t₂ fs fs' _ sh = shifted-fault d fs fs' sh
  shifted-call-sv d (SV-Lit _ _)           t₁ t₂ fs fs' _ sh = shifted-fault d fs fs' sh
  shifted-call-sv d (SV-Code _)            t₁ t₂ fs fs' _ sh = shifted-fault d fs fs' sh

  shifted-call-closure : ∀ (d : ℕ) (t₁ t₂ : AbstractTrace) (fs fs' : FlatState)
                       → (∀ tg → find-thunk (t₁ ++ t₂) tg ≡ mmap (d +_) (find-thunk t₂ tg))
                       → Shifted d fs fs'
                       → Shifted d (do-call (t₁ ++ t₂) fs) (do-call t₂ fs')
  shifted-call-closure d t₁ t₂ fs fs' ft sh@(_ , _ , _ , _ , _ , cl) =
    subst (λ sv → Shifted d (do-call-sv (t₁ ++ t₂) (fclosure fs) fs)
                            (do-call-sv t₂ sv fs'))
          cl (shifted-call-sv d (fclosure fs) t₁ t₂ fs fs' ft sh)

  -- ONE STEP of the machine preserves the relation, for EVERY instruction.
  -- The two hypotheses are the scan agreements — the only way an instruction
  -- can observe which trace surrounds it.

  -- D367: the two guarded steps. The guard reads `floc`, which the relation
  -- equates, so both sides take the same arm.
  shifted-test : ∀ (d : ℕ) (t : LabelId) (p p' : AbstractTrace) (mb mb' : Maybe Bool) (fs fs' : FlatState)
               → Shifted d fs fs' → mb ≡ mb' → find-label p t ≡ mmap (d +_) (find-label p' t)
               → Shifted d (do-branch-test mb t p fs) (do-branch-test mb' t p' fs')
  shifted-test d t p p' (just b) .(just b) fs fs' sh refl fl = shifted-branch d b b _ _ fs fs' sh refl fl
  shifted-test d t p p' nothing  .nothing  fs fs' sh refl fl = shifted-fault d fs fs' sh

  shifted-nz : ∀ (d : ℕ) (v : StoredValue FS) (fs fs' : FlatState)
             → Shifted d fs fs' → Shifted d (do-nz v fs) (do-nz v fs')
  shifted-nz d (SV-Lit fits-int _)   fs fs' sh = shifted-straight d (instr-reg-op out-nz) fs fs' sh
  shifted-nz d (SV-Lit fits-float _) fs fs' sh = shifted-fault d (record fs { fpc = suc (fpc fs) }) (record fs' { fpc = suc (fpc fs') }) (shifted-label d fs fs' sh)
  shifted-nz d (SV-Tag _)            fs fs' sh = shifted-fault d (record fs { fpc = suc (fpc fs) }) (record fs' { fpc = suc (fpc fs') }) (shifted-label d fs fs' sh)
  shifted-nz d (SV-Ptr _)            fs fs' sh = shifted-fault d (record fs { fpc = suc (fpc fs) }) (record fs' { fpc = suc (fpc fs') }) (shifted-label d fs fs' sh)
  shifted-nz d (SV-Code _)           fs fs' sh = shifted-fault d (record fs { fpc = suc (fpc fs) }) (record fs' { fpc = suc (fpc fs') }) (shifted-label d fs fs' sh)

  shifted-save-at : ∀ (d : ℕ) (b : Bool) (fs fs' : FlatState)
                  → Shifted d fs fs' → Shifted d (save-closure-at b fs) (save-closure-at b fs')
  shifted-save-at d true  fs fs' sh = shifted-save-closure d fs fs' sh
  shifted-save-at d false fs fs' sh = shifted-fault d (record fs { fpc = suc (fpc fs) }) (record fs' { fpc = suc (fpc fs') }) (shifted-label d fs fs' sh)

  shifted-instr :
    ∀ (d : ℕ) (i : AbstractInstr) (t₁ t₂ : AbstractTrace) (fs fs' : FlatState)
    → (∀ tg → find-label (t₁ ++ t₂) tg ≡ mmap (d +_) (find-label t₂ tg))
    → (∀ tg → find-entry (t₁ ++ t₂) tg ≡ mmap (d +_) (find-entry t₂ tg))
    → Shifted d fs fs'
    → Shifted d (flat-exec-instr i (t₁ ++ t₂) fs) (flat-exec-instr i t₂ fs')
  shifted-instr d (instr-load s r) t₁ t₂ fs fs' _ _ sh = shifted-straight d (instr-load s r) fs fs' sh
  shifted-instr d (instr-store r p) t₁ t₂ fs fs' _ _ sh = shifted-straight d (instr-store r p) fs fs' sh
  shifted-instr d (instr-sigop k)                        t₁ t₂ fs fs' _  _  sh = shifted-straight d (instr-sigop k) fs fs' sh
  shifted-instr d instr-save-closure-reg                 t₁ t₂ fs fs' _  _  sh@(lo , _) =
    subst (λ b → Shifted d (save-closure-at b fs) (save-closure-at (regRd (floc fs') Input1) fs'))
          (sym (cong (λ L → regRd L Input1) lo))
          (shifted-save-at d (regRd (floc fs') Input1) fs fs' sh)
  shifted-instr d (instr-alloc-heap r k)                   t₁ t₂ fs fs' _  _  sh = shifted-straight d (instr-alloc-heap r k) fs fs' sh
  shifted-instr d (instr-reg-op out-nz)                  t₁ t₂ fs fs' _  _  sh@(lo , _) =
    subst (λ v → Shifted d (do-nz v fs) (do-nz (readReg (regs (floc fs')) Output) fs'))
          (sym (cong (λ L → readReg (regs L) Output) lo))
          (shifted-nz d (readReg (regs (floc fs')) Output) fs fs' sh)
  shifted-instr d (instr-reg-op (r-sigop si as r))       t₁ t₂ fs fs' _  _  sh = shifted-straight d (instr-reg-op (r-sigop si as r)) fs fs' sh
  shifted-instr d (instr-reg-op out-z)                   t₁ t₂ fs fs' _  _  sh = shifted-straight d (instr-reg-op out-z) fs fs' sh
  shifted-instr d (instr-reg-op (r-dead d₀))                   t₁ t₂ fs fs' _  _  sh = shifted-straight d (instr-reg-op (r-dead d₀)) fs fs' sh
  shifted-instr d (instr-reg-op (r-bit d₀))                   t₁ t₂ fs fs' _  _  sh = shifted-straight d (instr-reg-op (r-bit d₀)) fs fs' sh
  shifted-instr d (instr-free-heap k)                   t₁ t₂ fs fs' _  _  sh = shifted-straight d (instr-free-heap k) fs fs' sh
  shifted-instr d (instr-free-chain k f l)                  t₁ t₂ fs fs' _  _  sh = shifted-straight d (instr-free-chain k f l) fs fs' sh
  shifted-instr d (instr-list k)                  t₁ t₂ fs fs' _  _  sh = shifted-straight d (instr-list k) fs fs' sh
  shifted-instr d (instr-room k)                         t₁ t₂ fs fs' _  _  sh = shifted-straight d (instr-room k) fs fs' sh
  shifted-instr d (instr-ctrl (c-label _))               t₁ t₂ fs fs' _  _  sh = shifted-label d fs fs' sh
  shifted-instr d (instr-ctrl (c-entry _ b))             t₁ t₂ fs fs' _  _  sh = shifted-thunk d b fs fs' sh
  shifted-instr d (instr-ctrl (c-start b rsv))               t₁ t₂ fs fs' _  _  sh = shifted-thunk d b fs fs' sh
  shifted-instr d (instr-ctrl c-leave)                   t₁ t₂ fs fs' _  _  sh = shifted-leave d fs fs' sh
  shifted-instr d (instr-ctrl (c-call-fn f))             t₁ t₂ fs fs' _  fe sh =
    shifted-call-at d (find-fn (t₁ ++ t₂) f) (find-fn t₂ f) fs fs' sh (fe (e-fn f))
  shifted-instr d (instr-ctrl (c-ret b))                 t₁ t₂ fs fs' _  _  sh = shifted-ret d b fs fs' sh
  shifted-instr d (instr-ctrl (c-push r))                t₁ t₂ fs fs' _  _  sh = shifted-push d r fs fs' sh
  shifted-instr d (instr-ctrl (c-pop r))                 t₁ t₂ fs fs' _  _  sh = shifted-pop d r fs fs' sh
  shifted-instr d (instr-ctrl (c-push-at r k))           t₁ t₂ fs fs' _  _  sh = shifted-push-at d r k fs fs' sh
  shifted-instr d (instr-ctrl (c-keep r))                t₁ t₂ fs fs' _  _  sh = shifted-push d r fs fs' sh
  shifted-instr d (instr-ctrl (c-call-top f))            t₁ t₂ fs fs' _  fe sh =
    shifted-call-at d (find-fn (t₁ ++ t₂) f) (find-fn t₂ f) fs fs' sh (fe (e-fn f))
  shifted-instr d (instr-ctrl (c-jmp t))                 t₁ t₂ fs fs' fl _  sh =
    shifted-jump d (find-label (t₁ ++ t₂) t) (find-label t₂ t) fs fs' sh (fl t)
  shifted-instr d (instr-ctrl (c-branch-tag-zero t))     t₁ t₂ fs fs' fl _ sh@(lo , la , _) =
    shifted-test d t (t₁ ++ t₂) t₂ _ _ fs fs' sh
      (cong₂ (λ A L → tag-test (flat-read-tag A L)) la lo) (fl t)
  shifted-instr d (instr-ctrl (c-branch-reg r z t))     t₁ t₂ fs fs' fl _ sh@(lo , la , _) =
    shifted-test d t (t₁ ++ t₂) t₂ _ _ fs fs' sh
      (cong₂ (λ A L → polar z (reg-test A L r)) la lo) (fl t)
  shifted-instr d instr-call-closure                     t₁ t₂ fs fs' _  fe sh =
    shifted-call-closure d t₁ t₂ fs fs' (λ tg → fe (e-thunk tg)) sh

  flat-exec-instr-prog-irrelevant :
    ∀ (i : AbstractInstr) (t t' : AbstractTrace) (fs : FlatState)
    → ProgFree i → flat-exec-instr i t fs ≡ flat-exec-instr i t' fs
  flat-exec-instr-prog-irrelevant (instr-load _ _) t t' fs _ = refl
  flat-exec-instr-prog-irrelevant (instr-store _ _) t t' fs _ = refl
  flat-exec-instr-prog-irrelevant (instr-sigop _)                        t t' fs _  = refl
  flat-exec-instr-prog-irrelevant instr-save-closure-reg                 t t' fs _  = refl
  flat-exec-instr-prog-irrelevant (instr-alloc-heap _ _)                   t t' fs _  = refl
  flat-exec-instr-prog-irrelevant (instr-reg-op out-nz)                  t t' fs _  = refl
  flat-exec-instr-prog-irrelevant (instr-reg-op out-z)                   t t' fs _  = refl
  flat-exec-instr-prog-irrelevant (instr-reg-op (r-dead d₀))                   t t' fs _  = refl
  flat-exec-instr-prog-irrelevant (instr-reg-op (r-bit d₀))                   t t' fs _  = refl
  flat-exec-instr-prog-irrelevant (instr-reg-op (r-sigop _ _ _))         t t' fs _  = refl
  flat-exec-instr-prog-irrelevant (instr-free-heap _)                    t t' fs _  = refl
  flat-exec-instr-prog-irrelevant (instr-free-chain _ _ _)                   t t' fs _  = refl
  flat-exec-instr-prog-irrelevant (instr-list _)                   t t' fs _  = refl
  flat-exec-instr-prog-irrelevant (instr-room _)                         t t' fs _  = refl
  flat-exec-instr-prog-irrelevant (instr-ctrl (c-label _))               t t' fs _  = refl
  flat-exec-instr-prog-irrelevant (instr-ctrl (c-entry _ _))             t t' fs _  = refl
  flat-exec-instr-prog-irrelevant (instr-ctrl (c-start _ _))               t t' fs _  = refl
  flat-exec-instr-prog-irrelevant (instr-ctrl c-leave)                   t t' fs _  = refl
  flat-exec-instr-prog-irrelevant (instr-ctrl (c-call-fn _))             t t' fs ()
  flat-exec-instr-prog-irrelevant (instr-ctrl (c-ret _))                 t t' fs _  = refl
  flat-exec-instr-prog-irrelevant (instr-ctrl (c-push _))                t t' fs _  = refl
  flat-exec-instr-prog-irrelevant (instr-ctrl (c-pop _))                 t t' fs _  = refl
  flat-exec-instr-prog-irrelevant (instr-ctrl (c-push-at _ _))           t t' fs _  = refl
  flat-exec-instr-prog-irrelevant (instr-ctrl (c-keep _))                t t' fs _  = refl
  flat-exec-instr-prog-irrelevant (instr-ctrl (c-call-top _))            t t' fs ()
  flat-exec-instr-prog-irrelevant (instr-ctrl (c-jmp _))                 t t' fs ()
  flat-exec-instr-prog-irrelevant (instr-ctrl (c-branch-tag-zero _))     t t' fs ()
  flat-exec-instr-prog-irrelevant (instr-ctrl (c-branch-reg _ _ _))      t t' fs ()
  flat-exec-instr-prog-irrelevant instr-call-closure                     t t' fs ()

  ------------------------------------------------------------------------
  -- D155: RELOCATION, THE PREFIX HALF.
  --
  -- `g ∘ f` runs `f` at the FRONT of the composite trace, so `f`'s steps keep
  -- their pc coordinates: there is no shift, and the claim is a plain EQUATION
  -- rather than a simulation. What it does need is the mirror of the suffix's
  -- side condition — a label the prefix resolves must resolve the same way in
  -- the whole program — stated as AGREEMENT of the two scans, which is the
  -- form a caller can actually produce (`LabelScope`'s window lemmas).
  ------------------------------------------------------------------------
  -- (decision B: two programs whose scans agree, any two — `VCode.Compile.ZfJoin`'s rewrite keeps every
  -- label and entry where it was — run every instruction alike; the prefix is the case `t₁ ++ t₂`, `t₁`)
  do-call-code-agree : ∀ (t t′ : AbstractTrace) (mv : Maybe (StoredValue FS)) (fs : FlatState)
    → (∀ tg → find-thunk t tg ≡ find-thunk t′ tg)
    → do-call-code t mv fs ≡ do-call-code t′ mv fs
  do-call-code-agree t t′ (just (SV-Code ℓ))  fs ft = cong (λ mj → do-call-at mj fs) (ft ℓ)
  do-call-code-agree t t′ (just (SV-Tag _))   fs _  = refl
  do-call-code-agree t t′ (just (SV-Lit _ _)) fs _  = refl
  do-call-code-agree t t′ (just (SV-Ptr _))   fs _  = refl
  do-call-code-agree t t′ nothing             fs _  = refl

  do-call-sv-agree : ∀ (t t′ : AbstractTrace) (sv : StoredValue FS) (fs : FlatState)
    → (∀ tg → find-thunk t tg ≡ find-thunk t′ tg)
    → do-call-sv t sv fs ≡ do-call-sv t′ sv fs
  do-call-sv-agree t t′ (SV-Ptr (AtDynamic hl)) fs ft =
    do-call-code-agree t t′ (heapMem (floc fs) (sucHL hl)) fs ft
  do-call-sv-agree t t′ (SV-Ptr (AtStack _ _))  fs _  = refl
  do-call-sv-agree t t′ (SV-Tag _)              fs _  = refl
  do-call-sv-agree t t′ (SV-Lit _ _)            fs _  = refl
  do-call-sv-agree t t′ (SV-Code _)             fs _  = refl

  -- Enumerated, like every other dispatch in this module: `flat-exec-instr`'s
  -- catch-all does not reduce on a variable instruction, and `ProgFree` is a
  -- catch-all too, so there is no way to route the easy 32 through one clause.
  test-agree : ∀ (mb : Maybe Bool) (m : LabelId) (t t′ : AbstractTrace) (fs : FlatState)
             → find-label t m ≡ find-label t′ m
             → do-branch-test mb m t fs ≡ do-branch-test mb m t′ fs
  test-agree (just b) m t t′ fs e = cong (λ mj → do-branch-at b mj fs) e
  test-agree nothing  m t t′ fs e = refl

  flat-exec-instr-agree :
    ∀ (i : AbstractInstr) (t t′ : AbstractTrace) (fs : FlatState)
    → (∀ tg → find-label t tg ≡ find-label t′ tg)
    → (∀ tg → find-entry t tg ≡ find-entry t′ tg)
    → flat-exec-instr i t fs ≡ flat-exec-instr i t′ fs
  flat-exec-instr-agree (instr-load _ _) t t′ fs _ _ = refl
  flat-exec-instr-agree (instr-store _ _) t t′ fs _ _ = refl
  flat-exec-instr-agree (instr-sigop _)            t t′ fs _  _  = refl
  flat-exec-instr-agree instr-save-closure-reg     t t′ fs _  _  = refl
  flat-exec-instr-agree (instr-alloc-heap _ _)       t t′ fs _  _  = refl
  flat-exec-instr-agree (instr-reg-op out-nz)      t t′ fs _  _  = refl
  flat-exec-instr-agree (instr-reg-op out-z)       t t′ fs _  _  = refl
  flat-exec-instr-agree (instr-reg-op (r-dead d₀))       t t′ fs _  _  = refl
  flat-exec-instr-agree (instr-reg-op (r-bit d₀))       t t′ fs _  _  = refl
  flat-exec-instr-agree (instr-reg-op (r-sigop _ _ _)) t t′ fs _  _  = refl
  flat-exec-instr-agree (instr-free-heap _)        t t′ fs _  _  = refl
  flat-exec-instr-agree (instr-free-chain _ _ _)       t t′ fs _  _  = refl
  flat-exec-instr-agree (instr-list _)       t t′ fs _  _  = refl
  flat-exec-instr-agree (instr-room _)             t t′ fs _  _  = refl
  flat-exec-instr-agree (instr-ctrl (c-label _))   t t′ fs _  _  = refl
  flat-exec-instr-agree (instr-ctrl (c-entry _ _)) t t′ fs _  _  = refl
  flat-exec-instr-agree (instr-ctrl (c-start _ _))   t t′ fs _  _  = refl
  flat-exec-instr-agree (instr-ctrl c-leave)     t t′ fs _  _  = refl
  flat-exec-instr-agree (instr-ctrl (c-call-fn f)) t t′ fs _  fe =
    cong (λ mj → do-call-at mj fs) (fe (e-fn f))
  flat-exec-instr-agree (instr-ctrl (c-ret _))     t t′ fs _  _  = refl
  flat-exec-instr-agree (instr-ctrl (c-push _))    t t′ fs _  _  = refl
  flat-exec-instr-agree (instr-ctrl (c-pop _))     t t′ fs _  _  = refl
  flat-exec-instr-agree (instr-ctrl (c-push-at _ _)) t t′ fs _  _  = refl
  flat-exec-instr-agree (instr-ctrl (c-keep _))    t t′ fs _  _  = refl
  flat-exec-instr-agree (instr-ctrl (c-call-top f)) t t′ fs _  fe =
    cong (λ mj → do-call-at mj fs) (fe (e-fn f))
  flat-exec-instr-agree (instr-ctrl (c-jmp m))                 t t′ fs fl _  =
    cong (λ mj → do-jump mj fs) (fl m)
  flat-exec-instr-agree (instr-ctrl (c-branch-tag-zero m))     t t′ fs fl _  =
    test-agree (tag-test (flat-read-tag (falloc fs) (floc fs))) m t t′ fs (fl m)
  flat-exec-instr-agree (instr-ctrl (c-branch-reg r z m))     t t′ fs fl _  =
    test-agree (polar z (reg-test (falloc fs) (floc fs) r)) m t t′ fs (fl m)
  flat-exec-instr-agree instr-call-closure                     t t′ fs _  fe =
    do-call-sv-agree t t′ (fclosure fs) fs (λ tg → fe (e-thunk tg))

  flat-exec-instr-prefix :
    ∀ (i : AbstractInstr) (t₁ t₂ : AbstractTrace) (fs : FlatState)
    → (∀ tg → find-label (t₁ ++ t₂) tg ≡ find-label t₁ tg)
    → (∀ tg → find-entry (t₁ ++ t₂) tg ≡ find-entry t₁ tg)
    → flat-exec-instr i (t₁ ++ t₂) fs ≡ flat-exec-instr i t₁ fs
  flat-exec-instr-prefix i t₁ t₂ = flat-exec-instr-agree i (t₁ ++ t₂) t₁

  ------------------------------------------------------------------------
  -- `Shifted` IS AN EQUATION (D155). The relation names one equation per
  -- `FlatState` field and the record has exactly those fields, so by eta it
  -- says the left state IS the right one relocated. Naming the relocation as a
  -- FUNCTION is what lets a `FlatSteps` chain be relocated at all: a chain
  -- link's result state is `flat-exec-instr i prog fs` SYNTACTICALLY, so a
  -- relation between states cannot be threaded through one — an equation can.
  ------------------------------------------------------------------------
  shift : ℕ → FlatState → FlatState
  shift d fs = record fs { fpc   = d + fpc fs
                         ; fret  = map (d +_) (fret fs)
                         ; flink = mmap (d +_) (flink fs) }

  shifted-shift : ∀ (d : ℕ) (fs : FlatState) → Shifted d (shift d fs) fs
  shifted-shift d fs = refl , refl , refl , refl , refl , refl

  shifted-eq : ∀ (d : ℕ) (fs fs' : FlatState) → Shifted d fs fs' → fs ≡ shift d fs'
  shifted-eq d (mkFlatFull _ _ _ _ _ _) (mkFlatFull _ _ _ _ _ _)
             (refl , refl , refl , refl , refl , refl) = refl

  ----------------------------------------------------------------------
  -- WHERE THE LINK MOVES, and it is exactly two instructions (plan 0.65 G2,
  -- 2026-08-16). The CALL sets it and the body ENTRY clears it; every other
  -- instruction threads it, which is what makes `flink ≡ just _` a marker for
  -- the one-step call window rather than a value that drifts.
  --
  -- ENUMERATED, because `flat-exec-instr`'s catch-all does not reduce on a
  -- VARIABLE instruction — the recurring cost of a catch-all, and the reason
  -- this is stated once here instead of at each of the forty consumers. The
  -- three control clauses case-split on their own scrutinee (the resolved
  -- label, the branch condition, the return stack); everything else is `refl`.
  ----------------------------------------------------------------------
  flink-do-jump : ∀ (mj : Maybe ℕ) (fs : FlatState) → flink (do-jump mj fs) ≡ flink fs
  flink-do-jump (just _) fs = refl
  flink-do-jump nothing  fs = refl

  flink-do-branch : ∀ (c : Bool) (n : LabelId) (prog : AbstractTrace) (fs : FlatState)
                  → flink (do-branch c n prog fs) ≡ flink fs
  flink-do-branch true  n prog fs = flink-do-jump (find-label prog n) fs
  flink-do-branch false n prog fs = refl

  flink-do-branch-test : ∀ (mb : Maybe Bool) (n : LabelId) (prog : AbstractTrace) (fs : FlatState)
                       → flink (do-branch-test mb n prog fs) ≡ flink fs
  flink-do-branch-test (just b) n prog fs = flink-do-branch b n prog fs
  flink-do-branch-test nothing  n prog fs = refl

  flink-do-nz : ∀ (v : StoredValue FS) (fs : FlatState) → flink (do-nz v fs) ≡ flink fs
  flink-do-nz (SV-Lit fits-int _)   fs = flink-straight (instr-reg-op out-nz) fs
  flink-do-nz (SV-Lit fits-float _) fs = refl
  flink-do-nz (SV-Tag _)            fs = refl
  flink-do-nz (SV-Ptr _)            fs = refl
  flink-do-nz (SV-Code _)           fs = refl

  flink-do-ret : ∀ (b : ℕ) (l : List ℕ) (fs : FlatState) → flink (do-ret b l fs) ≡ flink fs
  flink-do-ret b []        fs = refl
  flink-do-ret b (p ∷ ps)  fs = to (by-call (marks (falloc fs)) ∧ (b ≡ᵇ frame-slots (falloc fs)))
    where to : ∀ t → flink (ret-land t p ps fs) ≡ flink fs
          to true  = refl
          to false = refl

  -- THE VIEW, rather than a lemma with disequality premises: every consumer
  -- has to case-split on which of the three an instruction is anyway, and the
  -- view hands back exactly the evidence that case needs.
  data FlinkView (i : AbstractInstr) : Set where
    fv-call  : i ≡ instr-call-closure → FlinkView i
    -- D245: a direct call sets the link as a closure call does.
    fv-call-fn : ∀ (f : CanonicalName) → i ≡ instr-ctrl (c-call-fn f) → FlinkView i
    fv-call-top : ∀ (f : CanonicalName) → i ≡ instr-ctrl (c-call-top f) → FlinkView i
    -- …and every callable ENTRY clears it, a closure body or a function.
    fv-thunk : ∀ (ℓ : EntryId) (bb : ℕ) → i ≡ instr-ctrl (c-entry ℓ bb) → FlinkView i
    -- plan 0.107: the program's start clears it too (it reserves a frame as an
    -- entry does) — but it is NOT an entry, so it is its own row.
    fv-start : ∀ (bb rsv : ℕ) → i ≡ instr-ctrl (c-start bb rsv) → FlinkView i
    fv-pres  : (∀ prog fs → flink (flat-exec-instr i prog fs) ≡ flink fs) → FlinkView i

  flinkView : ∀ (i : AbstractInstr) → FlinkView i
  flinkView (instr-load s r) = fv-pres (λ _ fs → flink-straight (instr-load s r) fs)
  flinkView (instr-store r p) = fv-pres (λ _ fs → flink-straight (instr-store r p) fs)
  flinkView (instr-ctrl (c-label _))               = fv-pres (λ _ _ → refl)
  flinkView (instr-ctrl (c-entry ℓ bb))            = fv-thunk ℓ bb refl
  flinkView (instr-ctrl (c-start bb rsv))              = fv-start bb rsv refl
  flinkView (instr-ctrl c-leave)                   = fv-pres (λ _ _ → refl)
  flinkView (instr-ctrl (c-call-fn f))             = fv-call-fn f refl
  flinkView (instr-ctrl (c-ret b))                 = fv-pres (λ _ fs → flink-do-ret b (fret fs) fs)
  flinkView (instr-ctrl (c-push r))                = fv-pres (λ _ fs → flink-push-if (just false) (opndWord (floc fs) (ro-reg r)) fs)
  flinkView (instr-ctrl (c-pop r))                 = fv-pres (λ _ fs → flink-pop (pop-ok r (falloc fs)) r fs)
  flinkView (instr-ctrl (c-push-at r k))           = fv-pres (λ _ fs → flink-push-if (reg-test (falloc fs) (floc fs) (cd-mem r k)) (opndWord (floc fs) (ro-at r k)) fs)
  flinkView (instr-ctrl (c-keep r))                = fv-pres (λ _ fs → flink-push-if (just false) (opndWord (floc fs) (ro-reg r)) fs)
  flinkView (instr-ctrl (c-call-top f))            = fv-call-top f refl
  flinkView (instr-ctrl (c-jmp n))                 = fv-pres (λ prog fs → flink-do-jump (find-label prog n) fs)
  flinkView (instr-ctrl (c-branch-tag-zero n))     =
    fv-pres (λ prog fs → flink-do-branch-test (tag-test (flat-read-tag (falloc fs) (floc fs))) n prog fs)
  flinkView (instr-ctrl (c-branch-reg r z n))      =
    fv-pres (λ prog fs → flink-do-branch-test (polar z (reg-test (falloc fs) (floc fs) r)) n prog fs)
  flinkView instr-call-closure                     = fv-call refl
  flinkView instr-save-closure-reg                 = fv-pres (λ _ fs → save-keeps (λ t → flink t ≡ flink fs) (regRd (floc fs) Input1) fs refl refl)
  flinkView (instr-alloc-heap d₀ n₀)                 = fv-pres (λ _ fs → flink-straight (instr-alloc-heap d₀ n₀) fs)
  flinkView (instr-sigop _)                        = fv-pres (λ _ _ → refl)
  flinkView (instr-reg-op out-nz)                  = fv-pres (λ _ fs → flink-do-nz (readReg (regs (floc fs)) Output) fs)
  flinkView (instr-reg-op out-z)                   = fv-pres (λ _ fs → flink-straight (instr-reg-op out-z) fs)
  flinkView (instr-reg-op (r-dead d₀))                   = fv-pres (λ _ fs → flink-straight (instr-reg-op (r-dead d₀)) fs)
  flinkView (instr-reg-op (r-bit d₀))                   = fv-pres (λ _ fs → flink-straight (instr-reg-op (r-bit d₀)) fs)
  flinkView (instr-reg-op (r-sigop si as d))      = fv-pres (λ _ fs → flink-straight (instr-reg-op (r-sigop si as d)) fs)
  flinkView (instr-free-heap n)                    = fv-pres (λ _ fs → flink-straight (instr-free-heap n) fs)
  flinkView (instr-free-chain n f l)                   = fv-pres (λ _ fs → flink-straight (instr-free-chain n f l) fs)
  flinkView (instr-list n)                   = fv-pres (λ _ fs → flink-straight (instr-list n) fs)
  flinkView (instr-room _)                         = fv-pres (λ _ _ → refl)

  -- B1.7b (D458): AN INSTRUCTION THAT ADDRESSES A SLOT STEPS STRAIGHT (its step is
  -- `flat-step-straight`, gated); so a reached one that did not fault had its slot
  -- in the frame (`slot-gate-ok`). Enumerated, as `slot-of` is.
  slot-straight : ∀ i prog fs {k} → slot-of i ≡ just k → flat-exec-instr i prog fs ≡ flat-step-straight i fs
  slot-straight (instr-load _ _) prog fs _ = refl
  slot-straight (instr-store _ _) prog fs _ = refl
  slot-straight instr-call-closure prog fs ()
  slot-straight (instr-sigop _) prog fs ()
  slot-straight instr-save-closure-reg prog fs ()
  slot-straight (instr-alloc-heap _ _) prog fs ()
  slot-straight (instr-reg-op _) prog fs ()
  slot-straight (instr-free-heap _) prog fs ()
  slot-straight (instr-free-chain _ _ _) prog fs ()
  slot-straight (instr-list _) prog fs ()
  slot-straight (instr-room _) prog fs ()
  slot-straight (instr-ctrl _) prog fs ()

  slot-gate-ok : ∀ i prog fs {k} → slot-of i ≡ just k
               → LocState.faulted (floc (flat-exec-instr i prog fs)) ≡ false → k < frame-slots (falloc fs)
  slot-gate-ok i prog fs sk nf =
    slot-in i (floc fs) (falloc fs) sk (straight-ok i fs (subst (λ t → LocState.faulted (floc t) ≡ false) (slot-straight i prog fs sk) nf))

  -- …and with its slot in the frame, the step is the plain one
  slot-go : ∀ i prog fs {k} → slot-of i ≡ just k → k < frame-slots (falloc fs) → flat-exec-instr i prog fs ≡ straight-go i fs
  slot-go i prog fs sk lt = trans (slot-straight i prog fs sk) (straight-pass i fs (slot-ok-in i (floc fs) (falloc fs) sk lt))

  -- …and its plain step is the step, so what did not fault there did not fault plainly
  slot-go-ok : ∀ i prog fs {k} → slot-of i ≡ just k
             → LocState.faulted (floc (flat-exec-instr i prog fs)) ≡ false → LocState.faulted (floc (straight-go i fs)) ≡ false
  slot-go-ok i prog fs sk nf =
    subst (λ t → LocState.faulted (floc t) ≡ false) (straight-pass i fs (straight-ok i fs nf′)) nf′
    where
      nf′ : LocState.faulted (floc (flat-step-straight i fs)) ≡ false
      nf′ = subst (λ t → LocState.faulted (floc t) ≡ false) (slot-straight i prog fs sk) nf

  ----------------------------------------------------------------------
  -- Fuel-bounded execution (with-free: dispatch on halted / fetch).
  ----------------------------------------------------------------------
  exec-flat      : ℕ → AbstractTrace → FlatState → FlatState
  step-dispatch  : Bool → ℕ → AbstractTrace → FlatState → FlatState
  fetch-dispatch : Maybe AbstractInstr → ℕ → AbstractTrace → FlatState → FlatState

  exec-flat zero    _    fs = fs
  exec-flat (suc n) prog fs = step-dispatch (halted (floc fs)) n prog fs

  step-dispatch true  _ _    fs = fs
  step-dispatch false n prog fs = fetch-dispatch (fetch prog (fpc fs)) n prog fs

  fetch-dispatch nothing  _ _    fs = record fs { floc = record (floc fs) { halted = true } }
  fetch-dispatch (just i) n prog fs = exec-flat n prog (flat-exec-instr i prog fs)

  ------------------------------------------------------------------------
  -- THE FUEL INDUCTION. Running `t₂` inside `t₁ ++ t₂` simulates running it
  -- alone, at shift `d = length t₁`.
  --
  -- With-free, mirroring `exec-flat`'s own three-level dispatch
  -- (`step-dispatch` on `halted`, `fetch-dispatch` on the fetched
  -- instruction). The two sides agree on both decisions: `halted` because the
  -- relation equates `floc`, and the fetched instruction because
  -- `fetch-++-right` says the composite fetches exactly what the suffix does
  -- at the shifted pc — which is why ONE instruction `i` serves both sides.
  ------------------------------------------------------------------------
  exec-flat-reloc :
    ∀ (fu : ℕ) (t₁ t₂ : AbstractTrace) (fs fs' : FlatState)
    → (∀ tg → find-label (t₁ ++ t₂) tg ≡ mmap (length t₁ +_) (find-label t₂ tg))
    → (∀ tg → find-entry (t₁ ++ t₂) tg ≡ mmap (length t₁ +_) (find-entry t₂ tg))
    → Shifted (length t₁) fs fs'
    → Shifted (length t₁) (exec-flat fu (t₁ ++ t₂) fs) (exec-flat fu t₂ fs')
  reloc-step :
    ∀ (b : Bool) (fu : ℕ) (t₁ t₂ : AbstractTrace) (fs fs' : FlatState)
    → (∀ tg → find-label (t₁ ++ t₂) tg ≡ mmap (length t₁ +_) (find-label t₂ tg))
    → (∀ tg → find-entry (t₁ ++ t₂) tg ≡ mmap (length t₁ +_) (find-entry t₂ tg))
    → Shifted (length t₁) fs fs'
    → Shifted (length t₁) (step-dispatch b fu (t₁ ++ t₂) fs) (step-dispatch b fu t₂ fs')
  reloc-fetch :
    ∀ (mi : Maybe AbstractInstr) (fu : ℕ) (t₁ t₂ : AbstractTrace) (fs fs' : FlatState)
    → (∀ tg → find-label (t₁ ++ t₂) tg ≡ mmap (length t₁ +_) (find-label t₂ tg))
    → (∀ tg → find-entry (t₁ ++ t₂) tg ≡ mmap (length t₁ +_) (find-entry t₂ tg))
    → Shifted (length t₁) fs fs'
    → Shifted (length t₁) (fetch-dispatch mi fu (t₁ ++ t₂) fs) (fetch-dispatch mi fu t₂ fs')

  exec-flat-reloc zero     t₁ t₂ fs fs' _  _  sh = sh
  exec-flat-reloc (suc fu) t₁ t₂ fs fs' fl ft sh@(lo , _) =
    subst (λ b → Shifted (length t₁)
                   (step-dispatch (halted (floc fs)) fu (t₁ ++ t₂) fs)
                   (step-dispatch b fu t₂ fs'))
          (cong halted lo)
          (reloc-step (halted (floc fs)) fu t₁ t₂ fs fs' fl ft sh)

  reloc-step true  fu t₁ t₂ fs fs' _  _  sh = sh
  reloc-step false fu t₁ t₂ fs fs' fl ft sh@(_ , _ , pc , _) =
    subst (λ mi → Shifted (length t₁)
                    (fetch-dispatch (fetch (t₁ ++ t₂) (fpc fs)) fu (t₁ ++ t₂) fs)
                    (fetch-dispatch mi fu t₂ fs'))
          (trans (cong (fetch (t₁ ++ t₂)) pc) (fetch-++-right t₁ t₂ (fpc fs')))
          (reloc-fetch (fetch (t₁ ++ t₂) (fpc fs)) fu t₁ t₂ fs fs' fl ft sh)

  reloc-fetch nothing  fu t₁ t₂ fs fs' _  _  sh = shifted-halt (length t₁) fs fs' sh
  reloc-fetch (just i) fu t₁ t₂ fs fs' fl ft sh =
    exec-flat-reloc fu t₁ t₂ _ _ fl ft (shifted-instr (length t₁) i t₁ t₂ fs fs' fl ft sh)

  ----------------------------------------------------------------------
  -- Plan 0.32 M3 Phase D: with-FREE reduction API over OPAQUE states.
  -- This is the real-path tool the exec-flat ↔ Semantics.exec
  -- correspondence proof uses (mirrors the x86 StepLemmas) — every lemma
  -- takes the decision value (halted / fetched instr) explicitly and is
  -- stated for an arbitrary `fs`, never a concrete construction.
  ----------------------------------------------------------------------
  open import Relation.Binary.PropositionalEquality using (refl)
  open import Data.Nat.Properties using (+-suc; +-identityʳ)
  open import Data.Product using (Σ; _×_; _,_)
  open import Data.List.Relation.Unary.All using (All; []; _∷_)

  -- A halted state is a fixpoint of exec-flat.
  exec-flat-halted : ∀ (n : ℕ) (prog : AbstractTrace) (fs : FlatState)
    → halted (floc fs) ≡ true
    → exec-flat n prog fs ≡ fs
  exec-flat-halted zero    _    fs _ = refl
  exec-flat-halted (suc n) prog fs h-eq rewrite h-eq = refl

  -- One fuel step: when not halted and the pc fetches `i`, exec-flat peels
  -- the instruction's effect and recurses. (The single reduction lemma the
  -- correspondence inducts on — one decision per rewrite, no `with`.)
  exec-flat-step : ∀ (n : ℕ) (prog : AbstractTrace) (fs : FlatState) (i : AbstractInstr)
    → halted (floc fs) ≡ false
    → fetch prog (fpc fs) ≡ just i
    → exec-flat (suc n) prog fs ≡ exec-flat n prog (flat-exec-instr i prog fs)
  exec-flat-step n prog fs i h-eq f-eq rewrite h-eq | f-eq = refl

  ----------------------------------------------------------------------
  -- WHERE THE SCAN LANDS (Plan 0.63, obligation (iii)).
  --
  -- `find-label prog m ≡ just j` puts a `c-label m` AT j. Obvious, and the
  -- reason it is worth stating: it is what lets label scoping be proved
  -- WITHOUT label uniqueness. The segment lemma then only has to say "every
  -- position holding `c-label m` has segment X" — a property of all of them —
  -- instead of "the unique such position does", which would need the emitter
  -- to never reuse a label number.
  --
  -- `acc` is an offset, so the induction states the position as a delta.
  ----------------------------------------------------------------------
  -- `(m ≡ᵇ n) ≡ true` gives `m ≡ n` (the stdlib's `≡ᵇ⇒≡` wants `T`, and the
  -- scan hands us the Bool equation).
  ≡ᵇ-true : ∀ (m n : ℕ) → (m ≡ᵇ n) ≡ true → m ≡ n
  ≡ᵇ-true zero    zero    _  = refl
  ≡ᵇ-true (suc m) (suc n) eq = cong suc (≡ᵇ-true m n eq)

  -- `label-of? x ≡ just m` pins the instruction: only `c-label` produces one.
  -- Enumerated, because the catch-all does not invert.
  lab-eq : ∀ (x : AbstractInstr) (m : LabelId) → label-of? x ≡ just m → x ≡ instr-ctrl (c-label m)
  lab-eq (instr-ctrl (c-label m')) m eq = cong (λ z → instr-ctrl (c-label z)) (just-inj eq)
    where just-inj : ∀ {a b : LabelId} → just a ≡ just b → a ≡ b
          just-inj refl = refl

  fl-go-lands : ∀ (t : AbstractTrace) (target : LabelId) (acc j : ℕ)
              → fl-go t target acc ≡ just j
              → Σ ℕ (λ d → (j ≡ acc + d)
                    × (fetch t d ≡ just (instr-ctrl (c-label target))))
  fl-go-lands [] target acc j ()
  fl-go-lands (x ∷ is) target acc j eq = go (label-of? x) refl eq
    where
      step : ∀ (j' : ℕ) → fl-go is target (suc acc) ≡ just j'
           → Σ ℕ (λ d → (j' ≡ acc + d) × (fetch (x ∷ is) d ≡ just (instr-ctrl (c-label target))))
      step j' e with fl-go-lands is target (suc acc) j' e
      ... | d , j'≡ , ft = suc d , trans j'≡ (sym (+-suc acc d)) , ft
      go : ∀ (mlab : Maybe LabelId) → label-of? x ≡ mlab → fl-go (x ∷ is) target acc ≡ just j
         → Σ ℕ (λ d → (j ≡ acc + d) × (fetch (x ∷ is) d ≡ just (instr-ctrl (c-label target))))
      go nothing  le e rewrite le = step j e
      go (just m) le e rewrite le = match (m ≡ᵇᴵ target) refl e
        where
          match : ∀ (b : Bool) → (m ≡ᵇᴵ target) ≡ b → fl-label-match (m ≡ᵇᴵ target) is target acc ≡ just j
                → Σ ℕ (λ d → (j ≡ acc + d) × (fetch (x ∷ is) d ≡ just (instr-ctrl (c-label target))))
          match true  beq e' rewrite beq =
            0 , trans (sym (just-inj e')) (sym (+-identityʳ acc))
              , cong just (trans (lab-eq x m le) (cong (λ z → instr-ctrl (c-label z)) (≡ᵇᴵ-true m target beq)))
            where just-inj : ∀ {a b : ℕ} → just a ≡ just b → a ≡ b
                  just-inj refl = refl
          match false beq e' rewrite beq = step j e'

  find-label-lands : ∀ (prog : AbstractTrace) (target : LabelId) (j : ℕ)
                   → find-label prog target ≡ just j
                   → fetch prog j ≡ just (instr-ctrl (c-label target))
  find-label-lands prog target j eq with fl-go-lands prog target 0 j eq
  ... | d , j≡0+d , ft rewrite j≡0+d = ft

  -- pc past the end halts.
  exec-flat-offend : ∀ (n : ℕ) (prog : AbstractTrace) (fs : FlatState)
    → halted (floc fs) ≡ false
    → fetch prog (fpc fs) ≡ nothing
    → exec-flat (suc n) prog fs ≡ record fs { floc = record (floc fs) { halted = true } }
  exec-flat-offend n prog fs h-eq f-eq rewrite h-eq | f-eq = refl

  ----------------------------------------------------------------------
  -- Plan 0.32 choice (a): straight (jump-free) traces. The atom below:
  -- a "straight" instruction is any non-`instr-ctrl`. Its `flat-exec-instr`
  -- never consults `prog` (no `find-label`), so it equals `flat-step-straight`
  -- — i.e. it threads `exec-abstract` and bumps the pc, exactly as
  -- `exec-trace` threads `exec-abstract` over the suffix.
  --
  -- Evidence is carried per instruction (`λ _ _ → refl` at every concrete
  -- non-ctrl constructor; `instr-ctrl` has none). This sidesteps splitting
  -- the ~20 non-ctrl constructors — `flat-exec-instr`'s catch-all will not
  -- reduce for an abstract `i`.
  ----------------------------------------------------------------------
  StraightStep : AbstractInstr → Set
  StraightStep i = ∀ prog fs → flat-exec-instr i prog fs ≡ flat-step-straight i fs

  -- One straight step under fuel: peel the fetched instruction and advance,
  -- threading `exec-abstract` (built on the with-free `exec-flat-step`).
  exec-flat-straight-step : ∀ (n : ℕ) (prog : AbstractTrace) (fs : FlatState) (i : AbstractInstr)
    → halted (floc fs) ≡ false
    → fetch prog (fpc fs) ≡ just i
    → StraightStep i
    → exec-flat (suc n) prog fs ≡ exec-flat n prog (flat-step-straight i fs)
  exec-flat-straight-step n prog fs i h-eq f-eq straight =
    trans (exec-flat-step n prog fs i h-eq f-eq)
          (cong (exec-flat n prog) (straight prog fs))

  -- A jump-free trace: every instruction is straight.
  Straight : AbstractTrace → Set
  Straight = All StraightStep

  -- `fetch` into a trace all of whose instructions satisfy `P` yields a
  -- `P`-instruction. The general lookup-into-`All`; proven HERE inside
  -- `FlatMachine` where `fetch` reduces on the cons pattern (it refuses to
  -- under a downstream `open FlatMachine {FS}`). Downstream invariants
  -- (e.g. `CataNextSlot`'s next-slot preservation) instantiate `P`.
  fetch-All : ∀ {P : AbstractInstr → Set} {prog k i}
            → All P prog → fetch prog k ≡ just i → P i
  fetch-All {prog = []}             _          ()
  fetch-All {prog = x ∷ xs} {zero}  (px ∷ _)   refl = px
  fetch-All {prog = x ∷ xs} {suc k} (_  ∷ pxs) eq   = fetch-All pxs eq

  -- `fetch` into a straight trace yields a straight instruction.
  fetch-Straight : ∀ {prog k i} → Straight prog → fetch prog k ≡ just i → StraightStep i
  fetch-Straight = fetch-All

  -- A projection `f` invariant under exec-flat, given it is preserved by
  -- every `P`-instruction's step (`pi`) and by the off-end halt (`ph`), on
  -- a trace all of whose instructions satisfy `P`. Proven HERE (where
  -- `exec-flat` reduces; downstream `open FlatMachine {FS}` makes the
  -- recursive `exec-flat`/`fetch` opaque). The frame-discipline invariant
  -- (`next-slot` preserved) is the `f = next-slot ∘ falloc` instance.
  exec-flat-invariant : ∀ {A : Set} (f : FlatState → A) (P : AbstractInstr → Set)
    → (∀ i prog fs → P i → f (flat-exec-instr i prog fs) ≡ f fs)
    → (∀ fs → f (record fs { floc = record (floc fs) { halted = true } }) ≡ f fs)
    → ∀ (prog : AbstractTrace) → All P prog → ∀ (n : ℕ) (fs : FlatState)
    → f (exec-flat n prog fs) ≡ f fs
  exec-flat-invariant f P pi ph prog allp zero    fs = refl
  exec-flat-invariant f P pi ph prog allp (suc n) fs with halted (floc fs)
  ... | true  = refl
  ... | false with fetch prog (fpc fs) in feq
  ...   | nothing = ph fs
  ...   | just i  = trans (exec-flat-invariant f P pi ph prog allp n (flat-exec-instr i prog fs))
                          (pi i prog fs (fetch-All allp feq))

  -- (B1.7b: the exec-flat ↔ exec-trace bridge — `shift-loc`, `exec-trace-is-flat`
  -- — is gone: the flat machine gates its slots and `exec-trace` does not, and
  -- nothing used it since master's lowering went, D467.)
