-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Machine.SMCore
--
-- Core types and operations for the SlotMachine abstract machine.
--
-- This is the SOURCE OF TRUTH for fundamental types.
-- SMPrimitives imports from here and adds lemmas/proofs.
--
-- Location-based abstract machine for IR correctness proofs.
--
-- This machine operates ENTIRELY on ValueLocations:
--   - Registers hold ValueLocations
--   - Memory stores ValueLocations (pointers to other locations)
--   - Instructions move Locations between registers and memory
--
-- No Words/addresses appear in this model. The correspondence with
-- concrete x86 maps ValueLocations to addresses.
------------------------------------------------------------------------

module Once.CCC.Machine.SMCore where

open import Relation.Binary.Definitions using (DecidableEquality)
open import Once.Spec.Type using (Base; b-Float; b-Int; b-Unit; b-*; b-+; ∅ₖ)

open import Data.Nat using (ℕ; zero; suc; _+_; _<_; _>_; _≥_; _<ᵇ_; _≡ᵇ_; _≤ᵇ_)
open import Data.Nat.Properties using (_≟_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Bool using (Bool; true; false; if_then_else_; _∨_; _∧_; not)
open import Data.Unit using (⊤; tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Product using (_×_; _,_; proj₁; proj₂; Σ)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.List using (List; []; _∷_; _++_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong; sym; trans)
open import Data.List.Properties using (++-assoc)
open import Relation.Nullary using (Dec; yes; no; ¬_)
import Relation.Nullary.Decidable

-- Import FrameSemantics for Frame type
open import Once.Spec.Numerics using (module TargetNum)
open import Once.Arith.CmpOp using (CmpOp; cmp-word; c-eq)
import Data.Maybe
import Once.Arith.Type
import Once.Arith.Machine.IR
import Once.Arith.Machine.Shape
import Data.Integer.Base
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi; module FrameSemantics)
open FrameSemantics using (fs-interp)
open import Once.IR.Semantics.Event using (SigOpEvent; mk-event)
open import Once.IR.Semantics.Trace using (callOp; answer; callKey; calls)
open import Once.Contract using (_∈K?_)
open import Data.List.Membership.Propositional using (_∈_)
-- Plan 0.63 (D089): the structured label identity. Re-exported, so every
-- importer of the abstract instruction set sees `LabelId` without a second
-- import — the same courtesy `Locations`/`HeapAddress` already get below.
open import Once.CCC.Label using (LabelId; EntryId; e-thunk)
open import Once.Spec.Name using (CanonicalName)

-- Import SigOpInfo so `instr-sigop` carries its full self-describing
-- info (name + semI + semM), not just the name. This unlocks per-name
-- discharge of `ir-to-trace-correct-sigop` and per-(arch, name)
-- discharge of `sigop-codegen-faithful`.
open import Once.Spec.Type using (Type; Unit; Int; Float; _*_)
open import Once.Type using (FitsInReg; fits-int; fits-float; fits-in-reg?)
import Once.Type as Ty
import Once.Type.Core as Ty
import Once.Spec.Type as Ty
open import Once.Semantics.Machine using (LitPayload; module Value)
open Value using (⟦_⟧)
open import Once.IR.Semantics.Boundary using (atTarget)
open import Once.SigOp.Info using (SigOpInfo; semM; effect; EffectShape; Pure; Emits; Halts; Answers; module SigOpInfo
                                  ; SigOpSem; blockV; primV; Internal; External; int-block; int-prim; sigop-owner)
open SigOpInfo using (name; baseA)
open import Once.Res using (Res; stopped; returns)

private
  -- Helper: just is injective (private to avoid name clashes)
  just-injective : ∀ {A : Set} {x y : A} → just x ≡ just y → x ≡ y
  just-injective refl = refl

-- D062: `Slot` and `ValueLocation` moved to Once.CCC.Machine.Locations so the
-- categorical IR can use the location TYPES without importing the machine.
-- Re-exported below (after HeapAddress, on which Locations depends).

------------------------------------------------------------------------
-- Heap addresses (HeapRef, HeapOffset, HeapLocation)
--
-- These are language-agnostic and live in Once.Memory.HeapAddress so
-- the allocator can depend on them without going through CCC.
------------------------------------------------------------------------

open import Once.Memory.HeapAddress
  using (HeapRef; mkHeapRef;
         HeapLocation; heap-loc; _≟HL_; module HeapLocation; module HeapRef)
open HeapLocation using (heap-ref; heap-offset)
open HeapRef using (ref-id)

-- D062: shared location types (Slot, ValueLocation/AtStack/AtDynamic), defined
-- below the machine so the IR can import them without the machine. Re-exported.
open import Once.CCC.Machine.Locations
open import Once.Float.Word using (round)
import Once.Spec.Word as Word
import Data.Nat as ℕ

-- Plan 0.14: the abstract-trace allocator instance lives in
-- Once.Allocator.AbstractInstance. SMCore consumes it for the
-- semantics of instr-alloc-heap — so the allocator interface is the
-- single source of truth, not a parallel definition.
import Once.Allocator.AbstractInstance as AI

------------------------------------------------------------------------
-- HeapRegion: A contiguous block of heap memory
--
-- Used for tracking ownership of heap-allocated objects.
-- A region starts at a HeapRef and has a fixed size.
------------------------------------------------------------------------

record HeapRegion : Set where
  constructor heap-region
  field
    region-ref : HeapRef
    region-size : ℕ

open HeapRegion

-- Positive predicate: HeapLocation is within a HeapRegion
-- Uses ordering: same ref AND offset < size
data InRegion : HeapLocation → HeapRegion → Set where
  in-region : ∀ {r o size} →
    o < size →
    InRegion (heap-loc r o) (heap-region r size)

-- HeapOwnership: set of owned heap regions
-- Empty list means no heap writes allowed (current behavior)
HeapOwnership : Set
HeapOwnership = List HeapRegion

-- Positive predicate: HeapLocation is outside all owned regions
-- Either different ref (by ordering) or offset ≥ size
data OutsideOwned : HeapLocation → HeapOwnership → Set where
  outside-nil : ∀ {hl} → OutsideOwned hl []
  outside-cons : ∀ {hl region regions} →
    (ref-id (heap-ref hl) < ref-id (region-ref region) ⊎
     ref-id (heap-ref hl) > ref-id (region-ref region) ⊎
     heap-offset hl ≥ region-size region) →
    OutsideOwned hl regions →
    OutsideOwned hl (region ∷ regions)

------------------------------------------------------------------------
-- ValueLocation: Where a value lives
--
-- AtStack locations can reference anything (stack or heap).
-- AtDynamic locations use HeapLocation, enforcing heap-only references.
------------------------------------------------------------------------

-- AbstractReg: declared here ahead of `regs : AbstractReg → ValueLocation`
-- so LocState can reference it. (Stage-E previously also needed
-- AbstractReg here for `InReg : AbstractReg → ValueLocation`; that
-- constructor has been retired, but AbstractReg's role for register
-- state stays the same.)
-- PLAN 0.66: `Input2` IS RETIRED (2026-08-17). It was the second argument
-- location of plan 0.2.4.5 Stage C's split-input calling convention; that
-- convention was REVERTED (see `IRToTrace.ir-to-trace' … fst/snd`, "Stage C
-- γ-revert: uniform packed-pair convention"), and the descend tally that also
-- lived there was split off into `Count` by plan 0.54 rung D. What was left
-- had NO PRODUCER on any arch: `mov-{output-to-input2,input2-to-output}` were
-- never emitted by `ir-to-trace`, and survived only in proof enumerations.
--
-- It was not free. x86-32 has eight GPRs and `ebp` is the live frame anchor
-- every epilogue restores `%esp` from (plan 0.65 G1c: the "assign it to ebp"
-- fix is a SIGSEGV, not a fix), so `Input2` and `Scratch` were both `edx`
-- there — a role map that could not be filled INJECTIVELY, which is what
-- `FlatCore.RegRoles` needs. Retiring the dead role is what makes x86-32's
-- seven realised roles fit its seven available registers.
--
-- Future: the split-input convention returns as a type-driven optimisation
-- pass for register-fittable primitive args (IRToTrace's note). It brings its
-- own register plumbing back WITH a producer, and x86-32's register pressure
-- becomes a real question then, answerable against real emitted code.
data AbstractReg : Set where
  Input1 : AbstractReg    -- first argument location
  Output : AbstractReg    -- result location
  -- plan 0.159 R4 (D525 (4), D530): THE REGISTER FILE. `Gp i` for every `i`;
  -- an arch realises `Gp i` for `i` below its allocatable count, and only
  -- those are ever emitted (an image fact). Caller-saved: a call clears them.
  Gp     : ℕ → AbstractReg
  -- plan 0.135: the loop-private `Scratch` (rbx) and the descend tally
  -- `Count` (r14) were RETIRED with `instr-loop`/`lea-indexed`, the only
  -- instructions that read them; nothing had written them since the loop
  -- pokes were deleted. Two roles remain.

-- `ValueLocation` (AtStack / AtDynamic) is defined in
-- Once.CCC.Machine.Locations (D062) and re-exported above.

-- Plan 0.13.2 — separation of address from value.
--
-- `ValueLocation` is the type of *addresses* — where in memory a
-- value lives. `StoredValue` is the type of *values* — what a
-- memory cell holds.
--
--   - `SV-Ptr loc`     — a pointer cell.
--   - `SV-Tag n`       — a sum-type tag literal (0 = inl, 1 = inr).
--   - `SV-Lit p v`     — a register-fittable primitive literal
--                        (replaces the `encode-const` postulate).
--                        `p : FitsInReg A` is the type evidence;
--                        `v : ⟦ A ⟧` is the value (ℕ for Int,
--                        AgdaFloat for Float, etc.).
--   - `SV-Code n`      — code-address label index (replaces
--                        `encode-code-addr`).
--
-- Closures, pairs, μ-cells are *records* spanning multiple
-- consecutive cells; they decompose into `SV-Ptr` + per-slot
-- contents and don't need their own constructor here. Sums are
-- the only construct where the runtime needs to inspect a tag in
-- memory — hence `SV-Tag`. See `plans/0.13.2-stored-value-type.md`
-- for full rationale.
--
-- `SV-Lit`'s payload is `⟦ A ⟧` — the target's REPRESENTATION — at every type,
-- including `Float` (D113). A `StoredValue` holds COMPUTED values, not only
-- literals: a Pure SigOp's result is `SV-Lit fitB (semM si a)`, which is bits
-- by construction and has no source syntax behind it. Source syntax appears
-- exactly once, at `instr-load-const` (see `LitPayload` below), which is the
-- instruction that MATERIALISES a literal — and it encodes as it executes.
data StoredValue (FS : FrameSemantics) : Set where
  SV-Ptr  : ValueLocation FS → StoredValue FS
  SV-Tag  : ℕ → StoredValue FS
  SV-Lit  : ∀ {A} → FitsInReg A → ⟦ A ⟧ → StoredValue FS
  -- Plan 0.63 (D089): a code address NAMES A LABEL, so it carries the label's
  -- identity rather than a raw counter value. The encoding to a machine word is
  -- unchanged (`idx`, the same number as before) — what a code address encodes
  -- to is D081's open question, not this one's.
  SV-Code : LabelId → StoredValue FS

-- Plan 0.2.4.5 D1 (Unit erasure) note: there is intentionally no
-- `Erased` sentinel here. The earlier Erased constructor encoded
-- "Unit values are nowhere" as a value, but that's a half-measure
-- — every memory operation needed a no-op clause for it. The
-- principled spec answer (per `Once.CCC.Machine.ClosureWellFormed`'s
-- `ResultPlace`) is to track Unit-typed results structurally:
-- `unit-result : ResultPlace Unit ...` carries no location at all.
-- So `ValueLocation` stays as the memory-locations type — exactly
-- what its name suggests.

-- Plan 0.2.4.5 Stage E retired (2026-05-07): the speculative
-- `InReg : AbstractReg → ValueLocation` constructor has been removed.
-- It was added as forward-compatible scaffolding for future
-- register-residency of FitsInReg-typed values, but never wired into
-- any consumer (no `valid-*-wf` ever produced an `InReg`-witness).
-- Its presence broke the `preserves-mem` family of lemmas
-- universally (`readLoc s (InReg Output)` shifts under `mov-to-output`)
-- without any compensating benefit. When register-residency lands for
-- real (Plan 0.2.4.5 D4), it should arrive as a SEPARATE polymorphic
-- "result place" type
--     data Place = AtStorage ValueLocation | InReg AbstractReg
-- so memory-only operations (`readLoc`, `writeLoc`, `stackMem`, `regs`)
-- keep their `ValueLocation`-typed (= storage-only) signatures and
-- `preserves-mem` retains its universal form. Result handles
-- (`IRResultAWF.result-loc`, `ValidAtWF`'s loc parameter) move to
-- `Place` only at handover points.

-- sucHL / offsetHL are now in Once.Memory.HeapAddress (re-exported
-- above via the public open).
open Once.Memory.HeapAddress using (sucHL; offsetHL)

-- | Successor location (for accessing pair.snd, closure.code-ptr, etc.)
sucLoc : ∀ {FS} → ValueLocation FS → ValueLocation FS
sucLoc (AtStack f k)  = AtStack f (suc k)
sucLoc (AtDynamic hl) = AtDynamic (sucHL hl)

-- | Offset location by n slots (for unboxed multi-slot values)
-- Note: n + k so that offsetLoc _ 1 = sucLoc definitionally.
offsetLoc : ∀ {FS} → ValueLocation FS → ℕ → ValueLocation FS
offsetLoc (AtStack f k)  n = AtStack f (n + k)
offsetLoc (AtDynamic hl) n = AtDynamic (offsetHL hl n)

------------------------------------------------------------------------
-- Memory: Stores Locations (not Words)
--
-- KEY INVARIANT: Heap can ONLY store heap locations.
-- This enforces that heap-allocated values never reference stack,
-- which is essential for safe frame deallocation.
--
-- Stack memory can store any ValueLocation (stack or heap).
-- Heap memory can only store HeapLocation (heap-only).
------------------------------------------------------------------------

-- Plan 0.13.2: stack memory holds `StoredValue`, not `ValueLocation`.
StackMem : (FS : FrameSemantics) → Set
StackMem FS = FrameSemantics.Frame FS → Slot → Maybe (StoredValue FS)

-- Heap memory stores StoredValue. The cross-region constraint
-- (no heap → stack pointers) is enforced at the writeLoc boundary,
-- not in the type — primitives (SV-Lit, SV-Tag, SV-Code) and
-- heap pointers (SV-Ptr (AtDynamic _)) are all valid cell contents.
HeapMem : (FS : FrameSemantics) → Set
HeapMem FS = HeapLocation → Maybe (StoredValue FS)

------------------------------------------------------------------------
-- Registers: Hold Locations (not Words)
--
--   Input1 - first argument location (maps to RDI in x86 SysV)
--   Output - result location (maps to RAX in x86)
--
-- Plan 0.2.4.5 D2 gave this a second input register for a split-input
-- convention; plan 0.66 retired it with the convention (see AbstractReg).
-- `apply` packs (env, arg) into a pair, so ONE input register carries every
-- CCC primitive's input.
--
-- Note: AbstractReg is declared earlier (above ValueLocation) so
-- LocState's `regs : AbstractReg → ValueLocation` field can reference
-- it. The decidable equality and helpers stay here.
------------------------------------------------------------------------

-- Decidable equality for AbstractReg
private
  gp-inj : ∀ {i j} → Gp i ≡ Gp j → i ≡ j
  gp-inj refl = refl

_≟R_ : DecidableEquality AbstractReg
Input1 ≟R Input1 = yes refl
Input1 ≟R Output = no (λ ())
Input1 ≟R Gp _   = no (λ ())
Output ≟R Input1 = no (λ ())
Output ≟R Output = yes refl
Output ≟R Gp _   = no (λ ())
Gp _   ≟R Input1 = no (λ ())
Gp _   ≟R Output = no (λ ())
Gp i   ≟R Gp j   = Relation.Nullary.Decidable.map′ (cong Gp) gp-inj (i ≟ j)

-- Plan 0.13.2: registers hold `StoredValue`, not `ValueLocation`.
-- Real machines load tags / ints / pointers into the same registers
-- and discriminate by what was loaded. So register state lifts to
-- the same value type as memory cells.
-- Plan 0.159 R4 (D530): the register file `gp`, and its VALIDITY bits `gp-ok`
-- — a write sets a register's bit, a call clears them all (caller-saved), and
-- reading a register whose bit is clear is a fault (the instruction's gate).
-- Plan 0.111 S3a (D770): `Input1` and `Output` have their bits too (`in1-ok`,
-- `out-ok`). An EXTERNAL call clears `in1-ok` (the argument register is
-- caller-saved under every convention, `Once.Spec.ABI.Frame`) and leaves
-- `out-ok` set only when the answer has a word in the return register
-- (`sigop-regs`); every other write sets the written register's bit.
record Registers (FS : FrameSemantics) : Set where
  constructor mkRegs
  field
    input1 output : StoredValue FS
    gp            : ℕ → StoredValue FS
    gp-ok         : ℕ → Bool
    in1-ok out-ok : Bool

open Registers

-- a function updated at one index
gp-upd : ∀ {A : Set} → ℕ → A → (ℕ → A) → ℕ → A
gp-upd i v f j = if j ≡ᵇ i then v else f j

readReg : ∀ {FS} → Registers FS → AbstractReg → StoredValue FS
readReg r Input1 = input1 r
readReg r Output = output r
readReg r (Gp i) = gp r i

writeReg : ∀ {FS} → Registers FS → AbstractReg → StoredValue FS → Registers FS
writeReg r Input1 v = record r { input1 = v ; in1-ok = true }
writeReg r Output v = record r { output = v ; out-ok = true }
writeReg r (Gp i) v = record r { gp = gp-upd i v (gp r) ; gp-ok = gp-upd i true (gp-ok r) }

-- a register's validity: its bit (D530; `Input1`/`Output` since D770)
reg-ok : ∀ {FS} → Registers FS → AbstractReg → Bool
reg-ok r Input1 = in1-ok r
reg-ok r Output = out-ok r
reg-ok r (Gp i) = gp-ok r i

-- a call clobbers every `Gp` (D525 (5) phase 1: all caller-saved)
clear-gp : ∀ {FS} → Registers FS → Registers FS
clear-gp r = record r { gp-ok = λ _ → false }

-- Plan 0.111 S3a (D770): WHAT AN EXTERNAL CALL LEAVES IN THE ROLES. The callee
-- is someone else's code (`Once.Spec.ABI.Call.Callee`): its `Frame` keeps the
-- convention's preserved registers and nothing else, so the argument register
-- holds some word afterwards (`in1-ok` cleared) and the return register holds
-- the answer only when the answer has a word there (`w`: a scalar, or a block's
-- destination, which the callee returns, D768 D4); `Unit` leaves it unread.
-- An INTERNAL SigOp is Once's own code (`ArithRun`: every role but `Output`
-- kept), so its registers are the write alone. Only the BITS depend on the
-- owner: every value projects through `sigop-regs` by reduction, whoever owns
-- the SigOp. An answer with no word in the register (`Unit`) is no write of
-- it: the internal op keeps `Output`'s value (`exec-sigop-output`) and so its
-- bit (`b₀`, the bit before), as it keeps every other role.
bit-after : ∀ {A B : Type} {s : SigOpSem A B} → Internal s ⊎ External s → Bool → Bool → Bool
bit-after (inj₁ _) kept ext = kept
bit-after (inj₂ _) kept ext = ext

-- the answer has a word in the return register: a scalar, or a block's address
ans-word : Type → Bool
ans-word Int        = true
ans-word Float      = true
ans-word (A * B)    = true
ans-word (A Ty.+ B) = true
{-# CATCHALL #-}
ans-word _          = false

-- Plan 0.166 (D789): THE CALLER-SAVED BLOCK. A buffer SigOp's code, Once's arith block or someone else's callee,
-- may write the allocatable registers `Gp i` for `i < fs-sclob` (the arch's caller-saved block, `RegOps.sig-clob`),
-- so their bits are cleared, whoever owns it; the registers above are kept (the arith frame's and the convention's
-- preserved registers). The values stay as they were: a cleared bit is what makes a read of them a fault.
sclob-ok : ∀ {FS} → (ℕ → Bool) → ℕ → Bool
sclob-ok {FS} g i = (FrameSemantics.fs-sclob FS ≤ᵇ i) ∧ g i

-- a bit the block keeps was set before
sclob-le : ∀ {FS} (g : ℕ → Bool) i → sclob-ok {FS} g i ≡ true → g i ≡ true
sclob-le {FS} g i = go (FrameSemantics.fs-sclob FS ≤ᵇ i)
  where go : ∀ b → b ∧ g i ≡ true → g i ≡ true
        go true  e = e
        go false ()

sigop-regs : ∀ {FS} {A B : Type} → SigOpInfo A B → Bool → Registers FS → Registers FS
sigop-regs {FS} {B = B} si b₀ r =
  record r { in1-ok = bit-after (sigop-owner (SigOpInfo.sem si)) (in1-ok r) false
           ; out-ok = bit-after (sigop-owner (SigOpInfo.sem si)) (ans-word B ∨ b₀) (ans-word B)
           ; gp-ok  = sclob-ok {FS} (gp-ok r) }

-- an internal SigOp's registers are its write alone, `Output`'s bit set when the answer has a word there, and the
-- caller-saved block's bits cleared
sigop-regs-int : ∀ {FS} {A B : Type} (si : SigOpInfo A B) → Internal (SigOpInfo.sem si)
               → ∀ b₀ (r : Registers FS) → sigop-regs si b₀ r ≡ record r { out-ok = ans-word B ∨ b₀ ; gp-ok = sclob-ok {FS} (gp-ok r) }
sigop-regs-int {FS} {B = B} si i b₀ r = go (SigOpInfo.sem si) i
  where go : ∀ (s : SigOpSem _ B) → Internal s
           → record r { in1-ok = bit-after (sigop-owner s) (in1-ok r) false
                      ; out-ok = bit-after (sigop-owner s) (ans-word B ∨ b₀) (ans-word B)
                      ; gp-ok  = sclob-ok {FS} (gp-ok r) } ≡ record r { out-ok = ans-word B ∨ b₀ ; gp-ok = sclob-ok {FS} (gp-ok r) }
        go .(blockV _ _ _) int-block = refl
        go .(primV _)      int-prim  = refl

-- the values are the write's, whoever owns the SigOp
sigop-regs-read : ∀ {FS} {A B : Type} (si : SigOpInfo A B) b₀ (r : Registers FS) x
                → readReg (sigop-regs si b₀ r) x ≡ readReg r x
sigop-regs-read si b₀ r Input1 = refl
sigop-regs-read si b₀ r Output = refl
sigop-regs-read si b₀ r (Gp i) = refl

-- Plan 0.111 S3a (D770): A MOVE BETWEEN THE ROLE REGISTERS IS NOT A USE. The
-- allocator's expansion (D470, `AllocExpand`) saves a role register through
-- the other and a scratch word of its record, and puts it back, whether or not
-- the register holds a written word (it does not after an external call, nor
-- at the entry); the machine copies whatever it holds. So `Input1 ↔ Output`
-- carries the bit with the word (`mv-reg`), the record's words hold a word only
-- when the stored register's bit is set (`ExecFinal.rec-store`), and a record
-- word holding none loads as a cleared bit (`ExecFinal.rec-load`). Every other
-- read stays checked (D642): a copy carries the bit, a use faults on it. The
-- values are a write's either way (`mv-reg-read`).
mv-reg : ∀ {FS} → Registers FS → AbstractReg → AbstractReg → Registers FS
mv-reg rg Input1 Output = record rg { output = input1 rg ; out-ok = in1-ok rg }
mv-reg rg Output Input1 = record rg { input1 = output rg ; in1-ok = out-ok rg }
{-# CATCHALL #-}
mv-reg rg r′ r          = writeReg rg r (readReg rg r′)

mv-reg-read : ∀ {FS} (rg : Registers FS) r′ r x → readReg (mv-reg rg r′ r) x ≡ readReg (writeReg rg r (readReg rg r′)) x
mv-reg-read rg Input1 Input1 x      = refl
mv-reg-read rg Input1 Output Input1 = refl
mv-reg-read rg Input1 Output Output = refl
mv-reg-read rg Input1 Output (Gp i) = refl
mv-reg-read rg Input1 (Gp j) x      = refl
mv-reg-read rg Output Input1 Input1 = refl
mv-reg-read rg Output Input1 Output = refl
mv-reg-read rg Output Input1 (Gp i) = refl
mv-reg-read rg Output Output x      = refl
mv-reg-read rg Output (Gp j) x      = refl
mv-reg-read rg (Gp i) r x           = refl

-- a cleared bit: what a record word holding no word loads (D770)
drop-bit : ∀ {FS} → Registers FS → AbstractReg → Registers FS
drop-bit rg Input1 = record rg { in1-ok = false }
drop-bit rg Output = record rg { out-ok = false }
drop-bit rg (Gp i) = record rg { gp-ok = gp-upd i false (gp-ok rg) }

-- (plan 0.159) THE SCRATCH REGISTERS OTHER THAN `d`, DROPPED: their words not to be read (their bits
-- cleared, the words kept). An allocation's contract (`instr-alloc-heap d`): its inline code uses
-- Input1 and Output as it goes and leaves them holding words of its own; a later read of either
-- before a write faults on the read check (D642), so the contract changes no run that does not.
dropScratch : ∀ {FS} → AbstractReg → Registers FS → Registers FS
dropScratch Input1 rg = drop-bit rg Output
dropScratch Output rg = drop-bit rg Input1
dropScratch (Gp i) rg = drop-bit (drop-bit rg Input1) Output

private
  ≡ᵇ-refl : ∀ i → (i ≡ᵇ i) ≡ true
  ≡ᵇ-refl zero    = refl
  ≡ᵇ-refl (suc i) = ≡ᵇ-refl i

  ≡ᵇ-ne : ∀ j i → (j ≡ i → ⊥) → (j ≡ᵇ i) ≡ false
  ≡ᵇ-ne zero    zero    ne = ⊥-elim (ne refl)
  ≡ᵇ-ne zero    (suc i) ne = refl
  ≡ᵇ-ne (suc j) zero    ne = refl
  ≡ᵇ-ne (suc j) (suc i) ne = ≡ᵇ-ne j i (λ e → ne (cong suc e))

gp-upd-same : ∀ {A : Set} i (v : A) f → gp-upd i v f i ≡ v
gp-upd-same i v f = cong (λ b → if b then v else f i) (≡ᵇ-refl i)

gp-upd-other : ∀ {A : Set} i j (v : A) f → (j ≡ i → ⊥) → gp-upd i v f j ≡ f j
gp-upd-other i j v f ne = cong (λ b → if b then v else f j) (≡ᵇ-ne j i ne)

-- two register files whose validity bits agree still agree after the same write
writeReg-ok : ∀ {FS} (rg rg′ : Registers FS) dst v v′ → (∀ r → reg-ok rg′ r ≡ reg-ok rg r)
            → ∀ r → reg-ok (writeReg rg′ dst v′) r ≡ reg-ok (writeReg rg dst v) r
writeReg-ok rg rg′ Input1 v v′ e Input1 = refl
writeReg-ok rg rg′ Input1 v v′ e Output = e Output
writeReg-ok rg rg′ Input1 v v′ e (Gp i) = e (Gp i)
writeReg-ok rg rg′ Output v v′ e Input1 = e Input1
writeReg-ok rg rg′ Output v v′ e Output = refl
writeReg-ok rg rg′ Output v v′ e (Gp i) = e (Gp i)
writeReg-ok rg rg′ (Gp j) v v′ e Input1 = e Input1
writeReg-ok rg rg′ (Gp j) v v′ e Output = e Output
writeReg-ok rg rg′ (Gp j) v v′ e (Gp i) = cong (λ b → if i ≡ᵇ j then true else b) (e (Gp i))

-- Key lemma: writing to one register preserves others
writeReg-preserves : ∀ {FS} (regs : Registers FS) dst r v →
  r ≢ dst →
  readReg (writeReg regs dst v) r ≡ readReg regs r
writeReg-preserves regs Input1 Input1 v r≢dst = ⊥-elim (r≢dst refl)
writeReg-preserves regs Input1 Output v r≢dst = refl
writeReg-preserves regs Input1 (Gp _) v r≢dst = refl
writeReg-preserves regs Output Input1 v r≢dst = refl
writeReg-preserves regs Output Output v r≢dst = ⊥-elim (r≢dst refl)
writeReg-preserves regs Output (Gp _) v r≢dst = refl
writeReg-preserves regs (Gp i) Input1 v r≢dst = refl
writeReg-preserves regs (Gp i) Output v r≢dst = refl
writeReg-preserves regs (Gp i) (Gp j) v r≢dst = gp-upd-other i j v (gp regs) (λ e → r≢dst (cong Gp e))

-- Key lemma: writing to a register and reading it back gives the written value
writeReg-same : ∀ {FS} (regs : Registers FS) dst v →
  readReg (writeReg regs dst v) dst ≡ v
writeReg-same regs Input1 v = refl
writeReg-same regs Output v = refl
writeReg-same regs (Gp i) v = gp-upd-same i v (gp regs)

-- ★ read after write, either way: the written value, or the old one
writeReg-read : ∀ {FS} (regs : Registers FS) dst r v →
  (readReg (writeReg regs dst v) r ≡ v) ⊎ (readReg (writeReg regs dst v) r ≡ readReg regs r)
writeReg-read regs dst r v = by (r ≟R dst)
  where
    by : Dec (r ≡ dst) → (readReg (writeReg regs dst v) r ≡ v) ⊎ (readReg (writeReg regs dst v) r ≡ readReg regs r)
    by (yes refl) = inj₁ (writeReg-same regs dst v)
    by (no ne)    = inj₂ (writeReg-preserves regs dst r v ne)

-- ★ D636: a register-operand SigOp's operand: a register's word, or word `k` of the block a register
-- points at (an operand in memory: x86's `addq 8(%r14), %r13`)
data ROpnd : Set where
  ro-reg : AbstractReg → ROpnd
  ro-at  : AbstractReg → ℕ → ROpnd
  -- (plan 0.159 build-loop prototype) a literal `Int` word, the instruction's immediate (x86 `$n`)
  ro-lit : ℕ → ROpnd

-- (0.159 build-proto, task 2b) a register SigOp's operands' literals: the literal at each operand position
-- (`ro-lit n` ↦ `just n`), what the target's inline decision reads (`FrameSemantics.fs-rsig`, `fs-rkill`).
-- `Flat.litOf`/`Flat.litsOf` name these.
ropndLit : ROpnd → Maybe ℕ
ropndLit (ro-reg r)  = nothing
ropndLit (ro-at r k) = nothing
ropndLit (ro-lit n)  = just n

ropndLits : List ROpnd → ℕ → Maybe ℕ
ropndLits []       i       = nothing
ropndLits (o ∷ os) zero    = ropndLit o
ropndLits (o ∷ os) (suc i) = ropndLits os i

-- D647, D918: operands the target reads, at its two flags: `m`, a word in memory (`RegOps.mem-opnd`), and
-- `i`, an immediate (`RegOps.imm-opnd`). A target that reads a word in memory reads an immediate (x86: every
-- operand form; riscv64 an immediate alone, `addi`'s; one that reads neither, registers alone). Here, not in
-- `Flat`, so that the file's symbol walk (`Target/<arch>/FileSymbols`) states its premise over it.
ropnds-fit : Bool → Bool → List ROpnd → Bool
ropnds-fit true  i     as                = true
ropnds-fit false i     []                = true
ropnds-fit false i     (ro-reg r ∷ os)   = ropnds-fit false i os
ropnds-fit false i     (ro-at r k ∷ os)  = false
ropnds-fit false true  (ro-lit n ∷ os)   = ropnds-fit false true os
ropnds-fit false false (ro-lit n ∷ os)   = false

-- a fit at one flag for both (a pass's, which reads the memop flag alone: `VCode.Compile.LitFuse`, `ZfJoin`)
-- is one at the target's two
ropnds-fit-mm : ∀ m i as → ropnds-fit m m as ≡ true → ropnds-fit m i as ≡ true
ropnds-fit-mm true  i as                f = refl
ropnds-fit-mm false i []                f = refl
ropnds-fit-mm false i (ro-reg r ∷ os)   f = ropnds-fit-mm false i os f
ropnds-fit-mm false i (ro-at r k ∷ os)  ()
ropnds-fit-mm false i (ro-lit n ∷ os)   ()

-- ★ (plan 0.165 C1) A BRANCH'S CONDITION: a register's word as a tag (D630: the tag 0 or not), or a
-- comparison of two words, signed at the target's width (`CmpOp.cmp-word`) — a compare whose `Bool` is
-- cased at once, `cmp; jcc` (x86), `beq`/`blt` (riscv), no 0/1 word and no tag. Its "tag 0" is the
-- comparison false (`Bool`'s `inl`, D263), so a branch's polarity reads the same over both.
-- (decision B) `cd-zf r`: the register's word compared with 0 (`zfTest`, `cd-cmp c-eq r (ro-lit 0)`'s answer
-- with no operand to gate), the compare a target whose arithmetic sets a zero flag need not repeat
-- after an arithmetic block into `r` (x86 a lone `jcc`; riscv `beqz`/`bnez`); the flags are the
-- arch's own fact (`CompiledCorrespondence`), not this machine's.
data Cond : Set where
  cd-tag : AbstractReg → Cond
  cd-cmp : CmpOp → AbstractReg → ROpnd → Cond
  cd-zf  : AbstractReg → Cond
  -- (plan 0.159 C11) the word `k` of the block the register points at, as a tag (x86 `cmp $0, k(r)`)
  cd-mem : AbstractReg → ℕ → Cond

-- Plan 0.29 (M5): register pokes for recursion-scheme loop bodies.
data RegOp : Set where
  -- plan 0.135: the loop pokes (`scratch-one`/`-zero`/`-dec`/`-load-count`,
  -- `count-zero`/`-inc`) were deleted with the shape-specialised cata
  -- codegens that emitted them; `out-nz` is the one register op left.
  -- plan 0.108: A WORD, AS A TAG. `Output := SV-Tag (Output ≠ 0)` — a
  -- comparison's 0/1 (its arith block's result) becomes the tag of its
  -- `Bool = Unit + Unit` (D263: true = inr = tag 1). On OUTPUT, the register
  -- the block itself just wrote — so the word is never behind a pointer.
  -- Lowered as real instructions (x86 `cmp; sbb; add`, riscv `snez`).
  out-nz             : RegOp
  -- (plan 0.159 bool L1 PROTOTYPE) A TAG FLIPPED: `Output := SV-Tag (Output = 0)`, the coproduct's braiding
  -- on `Bool = Unit + Unit` (inl ↔ inr) branch-free (x86 `cmp; sbb; imul`, riscv `addi -1; sltu`: on a tag)
  out-z              : RegOp
  -- (plan 0.159) A GHOST: the scratch registers other than `d` dropped (`dropScratch`), no machine code on
  -- any arch. The inline allocation's pop path ends with it, so both its paths leave the bits as the
  -- primitive does (`AllocExpand.alloc-code`)
  r-dead             : AbstractReg → RegOp
  -- (plan 0.159 C11) A GHOST: a comparison's answer, a word that is 0 or 1, READ AS THE TAG IT IS (inl, inr: the
  -- same word), where the comparison left it; no machine code on any arch. So a comparison whose `Bool` is kept is
  -- the comparison alone (x86 `cmp; setcc; movzx`)
  r-bit              : AbstractReg → RegOp
  -- ★ D629 (plan 0.159): a PURE SigOp on register words — its argument's words, in order, are the
  -- registers `as`, its answer is written to `d`. A sigop's code at the site, its operands where the
  -- register allocator put them (`VEmit`): an arith block is its body inline, `addq %rbp, %rbx` for
  -- `fst p + snd p` (the arch's arith compiler), not a call through a buffer.
  -- (D636: an operand a register or a word in memory, `ROpnd`)
  r-sigop            : ∀ {A B : Type} → SigOpInfo A B → List ROpnd → AbstractReg → RegOp

-- ★ plan 0.159 C3: what a loop that holds its free list's head in a register does with the allocator
-- (`VCode.Compile.LoopHeads`): the head of the list of `k`-word blocks taken into a register, given back from one,
-- and the next fresh block at the frontier into a register, the list not asked
data ListOp : Set where
  l-take l-give l-bump : AbstractReg → ℕ → ListOp
  -- plan 0.159 C4: the same in a loop with words pushed: the fresh block checked against the stack pointer itself (the
  -- limit is above the words pushed), and, where the loop is left, the frontier against the limit
  l-bumpt : AbstractReg → ℕ → ListOp
  l-fits  : ListOp
  -- plan 0.159 C9 (a recursion with words pushed): the room for `n` words asked of the stack pointer, once, where the
  -- function is entered: its pushes (`c-keep`) and calls (`c-call-top`) ask nothing
  l-room  : ℕ → ListOp
  -- D814 (PROTOTYPE, plan 0.159 arm 1 lever 4): the block at the register linked to a list: its word `free-link` :=
  -- the record's word `h` (the head). A chain free's expansion (`AllocExpand.chain-code`), compiled by the arch in
  -- one move where the head is in a register (x86-64 `%r14`): the hand's `SPLICE2`, its first half
  l-link  : AbstractReg → ℕ → ListOp
  -- (plan 0.159, the hand-gap sweep S3) its converse, a pop's step: the record's word `h` (the head) := the word
  -- `free-link` of the block at the register, in one move where the head is in a register (x86-64: the hand's
  -- `movq 8(dst), %r14`)
  l-next  : AbstractReg → ℕ → ListOp

-- ★ D636: what an arch's register SigOps admit (`Backend.reg-ops`): the SigOps it computes inline on
-- register words (D629), and whether an operand may be a word in memory
record RegOps : Set₁ where
  field
    inline   : ∀ {A B} → SigOpInfo A B → Bool
    -- PROTOTYPE (plan 0.165 step 3): inline at the operands known to be literals (by input word)
    inlineL  : ∀ {A B} → SigOpInfo A B → (ℕ → Maybe ℕ) → Bool
    mem-opnd : Bool
    -- (plan 0.159 build-loop prototype) an operand may be an immediate (`ro-lit`)
    imm-opnd : Bool
    -- (plan 0.159) an allocation may write any register: true in the inline mode (`--inline-alloc`, the
    -- bump writes it), false by call (the routine answers in Output; the emitter moves it). Set where the
    -- image is built, from the mode; the arch's own record says false
    alloc-any : Bool
    -- (plan 0.159 C3) one free list for every size (`--alloc=pool`), so a loop that holds a head holds that one.
    -- Set where the image is built, as `alloc-any`
    one-list : Bool
    -- the stack alignment an external call needs, in words, less one (`Convention.sp-align-words`,
    -- plan 0.111 S2.4b): what a frame's size is rounded to
    align-1  : ℕ
    -- plan 0.166 (D787, D788): the allocatable colours a buffer SigOp's code may write (an arith block, an external
    -- call), the caller-saved block `[0, sig-clob)` of the arch's register order; a name live across a SigOp sits above it
    sig-clob : ℕ
    -- (plan 0.159 build-proto, decision b) whether a register SigOp's code, at the operands' literals, writes the
    -- `Output`/`Input1` registers (x86's divide: `idiv` has fixed registers, `Chain.divides`): the flat machine
    -- kills both (`setReg`), and its gate keeps the operands out of them (`Flat.free-ok`)
    rkill    : ∀ {A B} → SigOpInfo A B → (ℕ → Maybe ℕ) → Bool

-- plan 0.108: a word's truth as a tag — 0 is false (inl), anything else true
-- (inr). Defined on the two value shapes a register word can be; `out-nz`
-- only ever meets an arith block's `Int` result.
sv-nz : ∀ {FS} → StoredValue FS → StoredValue FS
sv-nz (SV-Lit fits-int w) = SV-Tag (if w ℕ.≡ᵇ 0 then 0 else 1)
sv-nz (SV-Tag n)          = SV-Tag (if n ℕ.≡ᵇ 0 then 0 else 1)
sv-nz (SV-Lit fits-float _) = SV-Tag 1
sv-nz (SV-Ptr _)          = SV-Tag 1
sv-nz (SV-Code _)         = SV-Tag 1

-- (plan 0.159 bool L1 PROTOTYPE) a tag flipped: 0 (inl) ↦ 1 (inr), anything else ↦ 0
sv-z : ∀ {FS} → StoredValue FS → StoredValue FS
sv-z (SV-Lit fits-int w) = SV-Tag (if w ℕ.≡ᵇ 0 then 1 else 0)
sv-z (SV-Tag n)          = SV-Tag (if n ℕ.≡ᵇ 0 then 1 else 0)
sv-z (SV-Lit fits-float _) = SV-Tag 0
sv-z (SV-Ptr _)          = SV-Tag 0
sv-z (SV-Code _)         = SV-Tag 0

-- plan 0.111 (D774): WHAT `out-nz` MAY TEST: the register was written since the last external
-- call, and an `Int` in it is a word of the target (a wider number is in no register).
sv-word : ∀ {FS} → StoredValue FS → Bool
sv-word {FS} (SV-Lit fits-int w) = w ℕ.<ᵇ 2 ℕ.^ TargetNum.int-bits (fs-numerics FS)
sv-word (SV-Lit fits-float _)    = true
sv-word (SV-Tag _)               = true
sv-word (SV-Ptr _)               = true
sv-word (SV-Code _)              = true

nz-gate : ∀ {FS} → Registers FS → Bool
nz-gate r = out-ok r ∧ sv-word (output r)

nz-out : ∀ {FS} (r : Registers FS) → nz-gate r ≡ true → out-ok r ≡ true
nz-out r e = go (out-ok r) e
  where go : ∀ b {c} → b ∧ c ≡ true → b ≡ true
        go true _ = refl

nz-sv : ∀ {FS} (r : Registers FS) → nz-gate r ≡ true → sv-word (output r) ≡ true
nz-sv r e = go (out-ok r) e
  where go : ∀ b {c} → b ∧ c ≡ true → c ≡ true
        go true e′ = e′

nz-both : ∀ {a b} → a ≡ true → b ≡ true → a ∧ b ≡ true
nz-both refl refl = refl

-- a compare's answer is a word
bit-word : ∀ {FS} b → sv-word {FS} (SV-Lit fits-int (if b then 1 else 0)) ≡ true
bit-word {FS} false = pos (Data.Nat.Properties.m^n>0 2 (TargetNum.int-bits (fs-numerics FS)))
  where pos : ∀ {n} → 0 ℕ.< n → (0 ℕ.<ᵇ n) ≡ true
        pos (ℕ.s≤s _) = refl
bit-word {FS} true  = go (Data.Nat.Properties.<-≤-trans (ℕ.s≤s (ℕ.s≤s ℕ.z≤n)) (Data.Nat.Properties.^-monoʳ-≤ 2 (TargetNum.int-bits-pos (fs-numerics FS))))
  where go : ∀ {n} → 1 ℕ.< n → (1 ℕ.<ᵇ n) ≡ true
        go (ℕ.s≤s (ℕ.s≤s _)) = refl

------------------------------------------------------------------------
-- LocState: Abstract Machine State
------------------------------------------------------------------------

record LocState (FS : FrameSemantics) : Set where
  constructor mkLocState
  field
    regs : Registers FS
    stackMem : StackMem FS
    heapMem : HeapMem FS
    halted : Bool
    -- The SigOp events so far (plan 0.105). An answering call's result is the
    -- interpretation's answer GIVEN THE CALLS BEFORE IT, so the machine has to
    -- remember them, as the tree's `run` threads its history.
    ev-log : List SigOpEvent
    -- D320: the run has LEFT — `main` returned and the Host's `leave` ended
    -- it. Set by `c-leave` alone (with `halted`): a halted machine that has
    -- not left halted at a call with no answer or a fault.
    left : Bool
    -- D367: the run has FAULTED — it met a shape no target can follow (a
    -- load or store through a non-pointer, an unwritten cell or slot, a tag
    -- branch on anything but a tag or a heap pointer, `out-nz` on anything but
    -- an `Int` word). Set, with `halted`, by exactly those steps; a fragment
    -- that stops does so at a call, never at a fault (`ValueRealized.stops`
    -- reads it through `ending`), which is how the correspondence learns that
    -- the run never faults from `ir-obs-correct` (`RunContext.Sound`).
    faulted : Bool
    -- D770 (plan 0.111 S3a): the allocator record's words last stored from an
    -- unwritten register (`ExecFinal.rec-store`). Such a word holds none, and
    -- loads as a cleared bit (`rec-load`); a word never stored holds none and
    -- faults. A ghost: no instruction reads it but that load, and the arch
    -- has written the word (`FlatCorr.rdead-def`).
    rdead : ℕ → Bool

open LocState

-- D367: HOW A RUN HAS ENDED, other than at a call: by the Host's leave, or at
-- a fault. A fragment that stops leaves both as it found them.
ending : ∀ {FS} → LocState FS → Bool × Bool
ending s = left s , faulted s

-- Plan 0.29 (M5): LocState-only effect of a reg-op (alloc untouched —
-- kept separate so `proj₂ (exec-abstract (instr-reg-op op)) ≡ alloc`
-- holds uniformly, without case-splitting on `op`).
-- ★ D629: a SigOp's argument decoded from its words, in order (the rest given back); a scalar is
-- its word, a pair its components' words in turn; anything else (a sum, a pointer) does not decode
decodeWs : ∀ {FS A} → Base ∅ₖ A → List (StoredValue FS) → Maybe (⟦ A ⟧ × List (StoredValue FS))
decPair : ∀ {FS A B} → (List (StoredValue FS) → Maybe (⟦ B ⟧ × List (StoredValue FS)))
        → Maybe (⟦ A ⟧ × List (StoredValue FS)) → Maybe (⟦ A * B ⟧ × List (StoredValue FS))
decPair2 : ∀ {FS A B} → ⟦ A ⟧ → Maybe (⟦ B ⟧ × List (StoredValue FS)) → Maybe (⟦ A * B ⟧ × List (StoredValue FS))
decodeWs b-Unit                          ws = just (tt , ws)
decodeWs b-Int   (SV-Lit fits-int v ∷ ws)   = just (v , ws)
decodeWs b-Float (SV-Lit fits-float v ∷ ws) = just (v , ws)
decodeWs (b-* bl br)                     ws = decPair (decodeWs br) (decodeWs bl ws)
{-# CATCHALL #-}
decodeWs _                               ws = nothing
decPair k (just (a , ws)) = decPair2 a (k ws)
decPair k nothing         = nothing
decPair2 a (just (b , ws)) = just ((a , b) , ws)
decPair2 a nothing         = nothing

-- its answer: a Pure SigOp's, at a register codomain, on an argument that decodes (else the
-- sentinel `SV-Lit fits-int 0`: `VEmit` emits `r-sigop` for no other)
rSigopRes : ∀ {FS B} → FitsInReg B → Res ⟦ B ⟧ → StoredValue FS
rSigopRes fitB (returns v) = SV-Lit fitB v
rSigopRes fitB stopped     = SV-Lit fits-int 0

rSigopVal : ∀ {FS A B} → SigOpInfo A B → EffectShape B → Maybe (FitsInReg B) → Maybe (⟦ A ⟧ × List (StoredValue FS))
          → StoredValue FS
rSigopVal {FS} si Pure (just fitB) (just (a , _)) = rSigopRes fitB (semM (fs-ffi FS) si (fs-numerics FS) a)
{-# CATCHALL #-}
rSigopVal si e f a = SV-Lit fits-int 0

-- ★ D636: an operand's word: its register's, or the word `k` past the location its register points
-- at (none there, or no pointer: the argument does not decode)
atWord : ∀ {FS} → LocState FS → ℕ → StoredValue FS → Maybe (StoredValue FS)
atWord s k (SV-Ptr (AtStack f j))  = stackMem s f (k ℕ.+ j)
atWord s k (SV-Ptr (AtDynamic hl)) = heapMem s (offsetHL hl k)
atWord s k (SV-Tag _)              = nothing
atWord s k (SV-Lit _ _)            = nothing
atWord s k (SV-Code _)             = nothing

-- ★ D642: THE REGISTER CHECK OF EVERY READ (D531's, a move's): a register the target has
-- (`regIn`), and one the run has written (`reg-ok`)
regIn : FrameSemantics → AbstractReg → Bool
regIn FS Input1 = true
regIn FS Output = true
regIn FS (Gp i) = i <ᵇ FrameSemantics.fs-gp FS

regRd : ∀ {FS} → LocState FS → AbstractReg → Bool
regRd {FS} s r = regIn FS r ∧ reg-ok (regs s) r

ifRd : ∀ {X : Set} → Bool → Maybe X → Maybe X
ifRd true  m = m
ifRd false m = nothing

-- (D642: an operand whose register fails the check has no word: the gate faults it)
opndWord : ∀ {FS} → LocState FS → ROpnd → Maybe (StoredValue FS)
opndWord s (ro-reg r)  = ifRd (regRd s r) (just (readReg (regs s) r))
opndWord s (ro-at r k) = ifRd (regRd s r) (atWord s k (readReg (regs s) r))
-- (an immediate's word is the literal read at the target, as the arch reads an immediate: x86 `W.norm n`)
opndWord {FS} s (ro-lit n)  = just (SV-Lit fits-int (atTarget (fs-numerics FS) {0} Int n))

-- ★ (plan 0.165 C1) a COMPARISON'S TEST (`cd-cmp`): both words `Int`s, the comparison at the target's
-- width FALSE (the branch's "tag 0", as `Cond` says); a word of another shape, or one not read, no
-- answer (the gate faults it, as the tag test's does)
intOf : ∀ {FS} → StoredValue FS → Maybe ℕ
intOf (SV-Lit fits-int w)   = just w
intOf (SV-Lit fits-float _) = nothing
intOf (SV-Ptr _)            = nothing
intOf (SV-Tag _)            = nothing
intOf (SV-Code _)           = nothing

cmpTest : ∀ {FS} → CmpOp → Maybe (StoredValue FS) → Maybe (StoredValue FS) → Maybe Bool
cmpTest {FS} o a b =
  Data.Maybe.maybe′ (λ x → Data.Maybe.maybe′ (λ y → just (not (cmp-word (TargetNum.int-bits (fs-numerics FS)) o x y))) nothing
                             (Data.Maybe.maybe′ intOf nothing b))
                    nothing (Data.Maybe.maybe′ intOf nothing a)

-- (decision B) `cd-zf`'s test, the compare's with 0: true (the "tag 0", the comparison false) when the word is not 0
zfTest : ∀ {FS} → LocState FS → AbstractReg → Maybe Bool
zfTest s r = cmpTest c-eq (opndWord s (ro-reg r)) (opndWord s (ro-lit 0))

consW : ∀ {FS} → Maybe (StoredValue FS) → Maybe (List (StoredValue FS)) → Maybe (List (StoredValue FS))
consW (just w) (just ws) = just (w ∷ ws)
consW (just w) nothing   = nothing
consW nothing  _         = nothing

opndWords : ∀ {FS} → LocState FS → List ROpnd → Maybe (List (StoredValue FS))
opndWords s []       = just []
opndWords s (o ∷ os) = consW (opndWord s o) (opndWords s os)

decodeM : ∀ {FS A} → Base ∅ₖ A → Maybe (List (StoredValue FS)) → Maybe (⟦ A ⟧ × List (StoredValue FS))
decodeM b (just ws) = decodeWs b ws
decodeM b nothing   = nothing

-- (decision b) a register SigOp whose code writes `Output`/`Input1` (`FrameSemantics.fs-rkill`) kills them, as an
-- external call kills `Input1` (`ExternalCall.ext-regs`); its answer is written after
-- (the bits alone, so the words stay the registers' whatever the flag)
rkill : ∀ {FS} → Bool → Registers FS → Registers FS
rkill k r = record r { in1-ok = if k then false else in1-ok r ; out-ok = if k then false else out-ok r }

rkill-read : ∀ {FS} k (r : Registers FS) x → readReg (rkill k r) x ≡ readReg r x
rkill-read k r Input1 = refl
rkill-read k r Output = refl
rkill-read k r (Gp i) = refl

setReg : ∀ {FS} → RegOp → LocState FS → Registers FS
setReg out-nz             s = writeReg (regs s) Output (sv-nz (readReg (regs s) Output))
setReg out-z              s = writeReg (regs s) Output (sv-z (readReg (regs s) Output))
setReg (r-dead d)         s = dropScratch d (regs s)
setReg (r-bit d)          s = writeReg (regs s) d (sv-nz (readReg (regs s) d))
setReg {FS} (r-sigop {B = B} si as d) s =
  writeReg (rkill (FrameSemantics.fs-rkill FS si (ropndLits as)) (regs s)) d (rSigopVal si (effect si) (fits-in-reg? B) (decodeM (baseA si) (opndWords s as)))

-- Uniform record-update on `regs`: heapMem/stackMem/halted preserved
-- definitionally for ANY op (the op case-split lives inside setReg; D636: it reads the state, an
-- operand in memory, and writes the registers alone).
exec-reg-op : ∀ {FS} → RegOp → LocState FS → LocState FS
exec-reg-op op s = record s { regs = setReg op s }

------------------------------------------------------------------------
-- Allocation Mode
--
-- Where a value is allocated (output of escape analysis).
-- This is target-independent - any backend needs to distinguish
-- stack vs heap allocation.
------------------------------------------------------------------------

data AllocMode : Set where
  Stack : AllocMode  -- Value doesn't escape, allocate on stack
  Heap  : AllocMode  -- Value escapes, allocate on heap

------------------------------------------------------------------------
-- Allocation State
--
-- Tracks frame and heap allocation metadata.
--
--   - current-frame: which frame we're executing in
--   - next-slot: next available stack slot (for BeforeFrontier validity)
--   - next-heap-ref: next available heap block ID
--
-- Design note (Plan 0.63): there used to be TWO representations of the stack
-- pointer — `next-slot` (the compile-time frontier) and a `stackSlot` field in
-- the REGISTER FILE, documented as "mirrors rsp". The mirror is gone: the
-- current frame's slot count lives with the frame stack below, as
-- `frame-slots`, so a call updates ONE thing and the per-frame statement is
-- automatic rather than an extra invariant reconciling two.
--   - next-slot: Compile-time validity frontier (Dispatcher's view)
--   - frame-slots: the CURRENT frame's reserved slot count (what the
--     correspondence's `stack-eq` coverage is bounded by)
--
-- NOTE: frame-capacity was removed in Phase 3 refactoring. Capacity bounds
-- are now enforced per-IR via the scratch-bounded invariant, eliminating
-- the need for global capacity tracking in AllocState.
------------------------------------------------------------------------

-- The block-size update at an allocation: the fresh ref gets `n`, others keep
-- theirs. Aux-style (a `Dec` argument, no `with`) so it REDUCES at proof sites.
size-with-aux : ∀ (n : ℕ) {r st : ℕ} → (ℕ → ℕ) → Dec (r ≡ st) → ℕ
size-with-aux n         szs (yes _) = n
size-with-aux n {r} {_} szs (no  _) = szs r

size-with : ∀ (n st : ℕ) → (ℕ → ℕ) → ℕ → ℕ
size-with n st szs r = size-with-aux n {r} {st} szs (r ≟ st)

record AllocState {FS : FrameSemantics} : Set where
  constructor mkAllocState
  open FrameSemantics FS
  field
    current-frame : Frame
    -- Plan 0.61: the FRAME STACK — the caller frames, innermost first.
    --
    -- Frames MOVE with the stack pointer: the FLAT machine (`Machine.Flat`,
    -- which is THE semantics — `exec-flat`) shifts `current-frame` at every
    -- %rsp-moving instruction and restores the caller's frame here at the
    -- epilogue, so a callee's slot `k` is no longer the same cell as its
    -- caller's slot `k`. Without that the machine identifies two cells the
    -- hardware keeps apart and stack ADDRESSES have no meaning.
    --
    -- The legacy STRUCTURED layer (`exec-abstract` below, consumed only by the
    -- IR well-formedness modules — not on the apex path) keeps the degenerate
    -- model where the frame never moves; plan 0.61 stage 3 re-truths it when
    -- that layer is retired.
    -- Plan 0.63: each saved frame carries the slot count it reserved, so a
    -- return restores the caller's coverage bound along with its frame.
    saved-frames : List (Frame × ℕ)
    -- the CURRENT frame's reserved slot count (the old `Registers.stackSlot`,
    -- moved to where the frame actually lives)
    frame-slots : ℕ
    next-slot : ℕ
    next-heap-ref : ℕ
    -- THE BLOCK SIZES (2026-07-30 vacuity fix): how many slots each allocated
    -- block has (`0` for a ref the allocator has not handed out). The counter
    -- alone cannot say whether a heap pointer is IN BOUNDS, and in-bounds-ness is
    -- what makes "this cell is mapped by the correspondence" TRUE — without it the
    -- store-target coverage residuals (`store-indirect{,-suc}-live`) were false for
    -- any view, since a view legitimately excludes out-of-bounds cells (in the
    -- bump layout, block k's cell at offset ≥ its size IS block k+1's cell).
    -- Set by `instr-alloc-heap`; read only by proofs (the extracted pipeline never
    -- inspects `AllocState`).
    block-size : ℕ → ℕ
    -- D470: THE FREED BLOCKS. A free marks its block dead (and clears its cells);
    -- its size stays, so a stale pointer to it is still in bounds (`PtrB`) and its
    -- address still encodes. Read by the free gate (no double free, `Flat.free-ok`)
    -- and by the correspondence (an address is reused only by a live block).
    freed : ℕ → Bool
    -- plan 0.159 (P1): WHAT ENTERED EACH FRAME above a saved one, innermost first: a call (`true`) or a push
    -- (`false`, the frame of the pushed word). A push owes no return address, so a return under a pushed word
    -- and a pop of a call's frame fault (`Flat.do-ret`, `Flat.do-pop`). Read only where frames are saved.
    marks : List Bool
  -- Note: frame-capacity removed in Phase 3 of core invariants refactoring.
  -- Capacity bounds are now enforced per-closure via scratch-bounded invariant.

open AllocState

------------------------------------------------------------------------
-- Memory Operations
------------------------------------------------------------------------

module MemOps {FS : FrameSemantics} where
  open FrameSemantics FS

  -- | Read a value from stack memory (returns StoredValue)
  readStackLoc : LocState FS → Frame → Slot → Maybe (StoredValue FS)
  readStackLoc s f k = stackMem s f k

  -- | Read from heap memory (returns StoredValue).
  readHeapLoc : LocState FS → HeapLocation → Maybe (StoredValue FS)
  readHeapLoc s hl = heapMem s hl

  -- | Read a value from memory.
  --
  -- Plan 0.14: heap reads return StoredValue directly. The cell holds
  -- whatever was stored there (primitive, tag, code address, or heap
  -- pointer). The cross-region constraint — no stack pointers — is
  -- enforced at writeLoc, so heap reads can be trusted not to fabricate
  -- AtStack references.
  readLoc : LocState FS → ValueLocation FS → Maybe (StoredValue FS)
  readLoc s (AtStack f k) = stackMem s f k
  readLoc s (AtDynamic hl) = heapMem s hl
  -- Plan 0.2.4.5 D1 (Unit erasure): erased values have no content.

  -- | Write a Location to stack memory.
  -- Order of clauses preserves definitional equalities for the (no _)
  -- frame-mismatch case (load-bearing for `writeLoc-preserves-other`):
  -- the no-frame-match branch is a single clause that returns `old`
  -- regardless of the slot decision, so `writeStackMem-aux (no _) _ old _`
  -- reduces by `refl` without case-splitting the second arg.
  -- Plan 0.13.2: stack now holds StoredValue.
  writeStackMem-aux : ∀ {f f' : Frame} {k k' : Slot}
                    → Dec (f ≡ f') → Dec (k ≡ k')
                    → Maybe (StoredValue FS)  -- existing value at (f',k')
                    → StoredValue FS           -- new value
                    → Maybe (StoredValue FS)
  writeStackMem-aux (no _)  _       old _ = old
  writeStackMem-aux (yes _) (yes _) _   v = just v
  writeStackMem-aux (yes _) (no _)  old _ = old

  writeStackMem : StackMem FS → Frame → Slot → StoredValue FS → StackMem FS
  writeStackMem mem f k v f' k' = writeStackMem-aux (f ≟F f') (k ≟ k') (mem f' k') v

  -- | CLEAR a frame's reserved slots (Plan 0.54 rung D).
  --
  -- A frame ENTERED is a frame whose slots hold nothing yet. Without this the
  -- abstract machine keeps the PREVIOUS incarnation's writes at a re-entered
  -- frame — a closure applied twice at one depth gets the SAME `shift-frame cf
  -- b` — so "the callee frame is fresh" was simply FALSE abstractly, exactly as
  -- its concrete twin was. Clearing here makes it true BY COMPUTATION instead
  -- of by assumption, which is the whole reason it belongs in the machine and
  -- not in a premise.
  --
  -- Sound against the hardware, which clears nothing: with `Window`
  -- one-directional the correspondence claims a match only where the ABSTRACT
  -- cell is written, so a cleared abstract cell asserts nothing about the stale
  -- concrete one. The two halves are a pair — neither is sound alone.
  --
  -- Same aux idiom as `writeStackMem`: route on explicit `Dec`s so the
  -- frame-mismatch branch reduces without splitting the slot decision.
  clear-frame-aux : ∀ {f f' : Frame} {k' b : ℕ}
                  → Dec (f ≡ f') → Dec (k' < b)
                  → Maybe (StoredValue FS)
                  → Maybe (StoredValue FS)
  clear-frame-aux (no _)  _       old = old
  clear-frame-aux (yes _) (yes _) _   = nothing
  clear-frame-aux (yes _) (no _)  old = old

  clear-frame : StackMem FS → Frame → ℕ → StackMem FS
  clear-frame mem f b f' k' = clear-frame-aux (f ≟F f') (Data.Nat.Properties._<?_ k' b) (mem f' k')

  -- CLEARING ONLY FORGETS: whatever the cleared map still holds, the original
  -- held. This is all a one-directional `Window` needs to survive a frame
  -- entry — it claims nothing about absent cells, so a store that only removes
  -- values preserves every window, with no frame-distinctness reasoning.
  clear-frame-just : ∀ (mem : StackMem FS) (f : Frame) (b : ℕ) (f' : Frame) (k' : Slot)
                       (v : StoredValue FS)
                   → clear-frame mem f b f' k' ≡ just v → mem f' k' ≡ just v
  clear-frame-just mem f b f' k' v ev with f ≟F f' | Data.Nat.Properties._<?_ k' b
  ... | no  _ | _     = ev
  ... | yes _ | no  _ = ev

  -- | Write a StoredValue to heap memory.
  -- with-FREE (mirrors writeStackMem): route on the explicit ≟HL result
  -- through a helper instead of an internal `with`. Consequence: an
  -- external `with hl ≟HL hl'` reduces writeHeapMem too (the helper sees
  -- the same Dec), so no opaque case tree and no special read-after-write
  -- accessor lemmas are needed — callers just case-split on ≟HL.
  writeHeapMem-aux : ∀ {hl hl' : HeapLocation}
                   → Dec (hl ≡ hl')
                   → Maybe (StoredValue FS)  -- existing value at hl'
                   → StoredValue FS           -- new value
                   → Maybe (StoredValue FS)
  writeHeapMem-aux (yes _) _   v = just v
  writeHeapMem-aux (no _)  old _ = old

  writeHeapMem : HeapMem FS → HeapLocation → StoredValue FS → HeapMem FS
  writeHeapMem mem hl v hl' = writeHeapMem-aux (hl ≟HL hl') (mem hl') v

  -- D770 (plan 0.111 S3a): a heap cell made to hold no word (a record word
  -- given an unwritten register, `ExecFinal.rec-store`)
  forgetHeapMem-aux : ∀ {hl hl' : HeapLocation} → Dec (hl ≡ hl') → Maybe (StoredValue FS) → Maybe (StoredValue FS)
  forgetHeapMem-aux (yes _) _   = nothing
  forgetHeapMem-aux (no _)  old = old

  forgetHeapMem : HeapMem FS → HeapLocation → HeapMem FS
  forgetHeapMem mem hl hl' = forgetHeapMem-aux (hl ≟HL hl') (mem hl')

  -- | A freed block (D470): none of its cells holds anything any more, so its
  -- address can serve a later block while the run's ids stay fresh (D430).
  clearBlock-aux : ∀ {r r′ : ℕ} → Dec (r′ ≡ r) → Maybe (StoredValue FS) → Maybe (StoredValue FS)
  clearBlock-aux (yes _) _   = nothing
  clearBlock-aux (no _)  old = old

  clearBlock : HeapMem FS → ℕ → HeapMem FS
  clearBlock mem r hl = clearBlock-aux (HeapRef.ref-id (HeapLocation.heap-ref hl) ≟ r) (mem hl)

  -- | Write a value (StoredValue) to stack memory at a slot.
  -- Plan 0.13.2.
  writeLocToStack : LocState FS → Frame → Slot → StoredValue FS → LocState FS
  writeLocToStack s f k v = record s { stackMem = writeStackMem (stackMem s) f k v }

  -- | Write a StoredValue to heap memory at a HeapLocation.
  writeLocToHeap : LocState FS → HeapLocation → StoredValue FS → LocState FS
  writeLocToHeap s hl v = record s { heapMem = writeHeapMem (heapMem s) hl v }

  -- | Write a value (StoredValue) to memory.
  --
  -- A MEMORY WRITE WRITES (2026-07-31, plan 0.54 rung D). Plan 0.14 made the
  -- one cross-region case — a stack pointer into a heap cell — a silent NO-OP,
  -- on lifetime grounds: a heap cell outliving the frame it points into is a
  -- dangling reference. But the hardware has no such rule (`mov [rdi],rax`
  -- stores the address and moves on), so as a MACHINE model the no-op was
  -- simply wrong, and it is what forced the x86-64 correspondence to assume
  -- `store-{,suc-}output-not-stackref` — "the emitted code never has a stack
  -- pointer in Output at a store site" — a dataflow claim about codegen that
  -- was never proved and is not even expressible as a property of the trace.
  --
  -- The lifetime discipline is a LANGUAGE-level obligation (which is why plan
  -- 0.53 moved apply's (env,arg) pair to the heap after the x86-32 dangling
  -- read), not something a store instruction can enforce by losing the write.
  writeLoc : LocState FS → ValueLocation FS → StoredValue FS → LocState FS
  writeLoc s (AtStack f k)  v                          = writeLocToStack s f k v
  writeLoc s (AtDynamic hl) (SV-Ptr (AtStack f k))     = writeLocToHeap s hl (SV-Ptr (AtStack f k))
  writeLoc s (AtDynamic hl) (SV-Ptr (AtDynamic v))     = writeLocToHeap s hl (SV-Ptr (AtDynamic v))
  writeLoc s (AtDynamic hl) (SV-Tag t)                 = writeLocToHeap s hl (SV-Tag t)
  writeLoc s (AtDynamic hl) (SV-Lit p v)               = writeLocToHeap s hl (SV-Lit p v)
  writeLoc s (AtDynamic hl) (SV-Code c)                = writeLocToHeap s hl (SV-Code c)

  -- writeLoc preserves regs (for all cases). Plan 0.13.2: v : StoredValue.
  writeLoc-regs : ∀ (s : LocState FS) (loc : ValueLocation FS) (v : StoredValue FS) →
    regs (writeLoc s loc v) ≡ regs s
  writeLoc-regs s (AtStack f k)  v                      = refl
  writeLoc-regs s (AtDynamic hl) (SV-Ptr (AtDynamic v)) = refl
  writeLoc-regs s (AtDynamic hl) (SV-Ptr (AtStack _ _)) = refl
  writeLoc-regs s (AtDynamic hl) (SV-Tag _)             = refl
  writeLoc-regs s (AtDynamic hl) (SV-Lit _ _)             = refl
  writeLoc-regs s (AtDynamic hl) (SV-Code _)            = refl

  -- writeLoc preserves halted (for all cases). Plan 0.13.2: v : StoredValue.
  writeLoc-halted : ∀ (s : LocState FS) (loc : ValueLocation FS) (v : StoredValue FS) →
    halted (writeLoc s loc v) ≡ halted s
  writeLoc-halted s (AtStack f k)  v                      = refl
  writeLoc-halted s (AtDynamic hl) (SV-Ptr (AtDynamic v)) = refl
  writeLoc-halted s (AtDynamic hl) (SV-Ptr (AtStack _ _)) = refl
  writeLoc-halted s (AtDynamic hl) (SV-Tag _)             = refl
  writeLoc-halted s (AtDynamic hl) (SV-Lit _ _)             = refl
  writeLoc-halted s (AtDynamic hl) (SV-Code _)            = refl

  -- writeLoc AtStack preserves heapMem. Plan 0.13.2: v : StoredValue.
  writeLoc-heapMem-stack : ∀ (s : LocState FS) (f : Frame) (k : Slot) (v : StoredValue FS) →
    heapMem (writeLoc s (AtStack f k) v) ≡ heapMem s
  writeLoc-heapMem-stack s f k v = refl

  -- writeLoc commutes with register updates for AtStack locations.
  -- Plan 0.13.2: v : StoredValue.
  writeLoc-regs-commute : ∀ (s : LocState FS) (f : Frame) (k : Slot) (v : StoredValue FS)
    (r : Registers FS) →
    writeLoc (record s { regs = r }) (AtStack f k) v ≡
    record (writeLoc s (AtStack f k) v) { regs = r }
  writeLoc-regs-commute s f k v r = refl

  -- writeLoc preserves other locations (reading from a different location)
  -- Key lemma for frame-independence proofs.
  -- Inner-with logic extracted to a helper to keep the proof CATCHALL-free.
  writeLoc-preserves-other-stack-aux : ∀ {f1 f2 : Frame} {k1 k2 : Slot}
    (s : LocState FS) (v : StoredValue FS)
    (df : Dec (f1 ≡ f2)) (dk : Dec (k1 ≡ k2))
    → AtStack {FS} f1 k1 ≢ AtStack {FS} f2 k2
    → writeStackMem-aux df dk (stackMem s f2 k2) v ≡ stackMem s f2 k2
  writeLoc-preserves-other-stack-aux s v (yes refl) (yes refl) neq = ⊥-elim (neq refl)
    where open import Data.Empty using (⊥-elim)
  writeLoc-preserves-other-stack-aux s v (yes refl) (no _)     _   = refl
  writeLoc-preserves-other-stack-aux s v (no _)     (yes refl) _   = refl
  writeLoc-preserves-other-stack-aux s v (no _)     (no _)     _   = refl

  writeLoc-preserves-other : ∀ (s : LocState FS) (loc1 loc2 : ValueLocation FS)
    (v : StoredValue FS) →
    loc1 ≢ loc2 →
    readLoc (writeLoc s loc1 v) loc2 ≡ readLoc s loc2
  -- Writing to stack, reading from different stack location
  writeLoc-preserves-other s (AtStack f1 k1) (AtStack f2 k2) v neq =
    writeLoc-preserves-other-stack-aux s v (f1 ≟F f2) (k1 ≟ k2) neq
  -- Writing to stack, reading from heap (disjoint)
  writeLoc-preserves-other s (AtStack f k) (AtDynamic hl) v _ = refl
  -- Writing to heap (SV-Ptr (AtDynamic v)), reading from stack (disjoint)
  writeLoc-preserves-other s (AtDynamic hl) (AtStack f k) (SV-Ptr (AtDynamic hv)) _ = refl
  writeLoc-preserves-other s (AtDynamic hl) (AtStack f k) (SV-Ptr (AtStack _ _))  _ = refl
  -- Writing non-pointer to heap is no-op, so reading anywhere unchanged
  writeLoc-preserves-other s (AtDynamic hl) (AtStack f k) (SV-Tag _)              _ = refl
  writeLoc-preserves-other s (AtDynamic hl) (AtStack f k) (SV-Lit _ _)              _ = refl
  writeLoc-preserves-other s (AtDynamic hl) (AtStack f k) (SV-Code _)             _ = refl
  -- Writing to heap, reading from a different heap location.
  -- Plan 0.14: heap cells now accept any StoredValue except
  -- SV-Ptr (AtStack _ _), so all four "value" cases share the same
  -- "different cell" reasoning.
  writeLoc-preserves-other s (AtDynamic hl1) (AtDynamic hl2) (SV-Ptr (AtDynamic hv)) neq
    with hl1 ≟HL hl2
  ... | yes refl = ⊥-elim (neq refl)
    where open import Data.Empty using (⊥-elim)
  ... | no _ = refl
  writeLoc-preserves-other s (AtDynamic hl1) (AtDynamic hl2) (SV-Tag t) neq
    with hl1 ≟HL hl2
  ... | yes refl = ⊥-elim (neq refl)
    where open import Data.Empty using (⊥-elim)
  ... | no _ = refl
  writeLoc-preserves-other s (AtDynamic hl1) (AtDynamic hl2) (SV-Lit p v) neq
    with hl1 ≟HL hl2
  ... | yes refl = ⊥-elim (neq refl)
    where open import Data.Empty using (⊥-elim)
  ... | no _ = refl
  writeLoc-preserves-other s (AtDynamic hl1) (AtDynamic hl2) (SV-Code c) neq
    with hl1 ≟HL hl2
  ... | yes refl = ⊥-elim (neq refl)
    where open import Data.Empty using (⊥-elim)
  ... | no _ = refl
  -- …including a stack pointer, which a heap cell now accepts like any other
  -- value (2026-07-31: the cross-region no-op is gone — see `writeLoc`)
  writeLoc-preserves-other s (AtDynamic hl1) (AtDynamic hl2) (SV-Ptr (AtStack f k)) neq
    with hl1 ≟HL hl2
  ... | yes refl = ⊥-elim (neq refl)
    where open import Data.Empty using (⊥-elim)
  ... | no _ = refl

  -- writeLoc-read-same: Reading from the location we just wrote returns the written value
  -- Stack case: writeLoc s (AtStack f k) v → readLoc (AtStack f k) ≡ just v
  writeLoc-read-same-stack : ∀ (s : LocState FS) (f : Frame) (k : Slot) (v : StoredValue FS) →
    readLoc (writeLoc s (AtStack f k) v) (AtStack f k) ≡ just v
  writeLoc-read-same-stack s f k v with f ≟F f | k ≟ k
  ... | yes _ | yes _ = refl
  ... | yes _ | no k≢k = ⊥-elim (k≢k refl)
    where open import Data.Empty using (⊥-elim)
  ... | no f≢f | _ = ⊥-elim (f≢f refl)
    where open import Data.Empty using (⊥-elim)

------------------------------------------------------------------------
-- Location Source
------------------------------------------------------------------------

data LocSourceExt (FS : FrameSemantics) : Set where
  Loc : ValueLocation FS → LocSourceExt FS
  IndReg : AbstractReg → LocSourceExt FS
  IndRegSuc : AbstractReg → LocSourceExt FS

-- Helper: extract a `ValueLocation` from a `StoredValue` if it's
-- a pointer. Plan 0.13.2: registers hold StoredValue, but
-- `resolveSourceExt` needs to derive addresses for loads/stores.
-- A non-pointer register value (tag/int/code) means the program
-- is dereferencing something it shouldn't — return `nothing`.
sv-as-loc : ∀ {FS} → StoredValue FS → Maybe (ValueLocation FS)
sv-as-loc (SV-Ptr loc) = just loc
sv-as-loc (SV-Tag _)   = nothing
sv-as-loc (SV-Lit _ _)   = nothing
sv-as-loc (SV-Code _)  = nothing

resolveSourceExt : ∀ {FS} → Registers FS → LocSourceExt FS → Maybe (ValueLocation FS)
resolveSourceExt regs (Loc loc) = just loc
resolveSourceExt regs (IndReg r) = sv-as-loc (readReg regs r)
resolveSourceExt regs (IndRegSuc r) with sv-as-loc (readReg regs r)
... | just loc = just (sucLoc loc)
... | nothing  = nothing

------------------------------------------------------------------------
-- Instructions
------------------------------------------------------------------------

data Instr (FS : FrameSemantics) : Set where
  load : AbstractReg → LocSourceExt FS → Instr FS
  store : LocSourceExt FS → AbstractReg → Instr FS
  mov : AbstractReg → AbstractReg → Instr FS

------------------------------------------------------------------------
-- Execution
------------------------------------------------------------------------

-- D454: a live frame named `f` counts when it reserves the slot
win-pick : ∀ {A : Set} → Dec A → Bool → Bool → Bool
win-pick (yes _) here later = here ∨ later
win-pick (no _)  here later = later

module ExecFinal {FS : FrameSemantics} where
  open MemOps {FS}

  -- Helper: Apply the result of a memory read to produce new state.
  -- Plan 0.13.2: the read result is `Maybe StoredValue`.
  exec-load-with-value : AbstractReg → Maybe (StoredValue FS) →
                         LocState FS → LocState FS
  exec-load-with-value dst (just v) s = record s { regs = writeReg (regs s) dst v }
  exec-load-with-value dst nothing s = record s { halted = true ; faulted = true }

  -- Helper: bind through Maybe-resolved address. If resolveSourceExt
  -- returned `nothing` (non-pointer in register), halt.
  exec-load-via-resolved : AbstractReg → Maybe (ValueLocation FS) →
                           LocState FS → LocState FS
  exec-load-via-resolved dst (just loc) s = exec-load-with-value dst (readLoc s loc) s
  exec-load-via-resolved dst nothing    s = record s { halted = true ; faulted = true }

  -- D770 (plan 0.111 S3a): THE RECORD'S WORDS CARRY A REGISTER'S BIT (`mv-reg`'s
  -- note). A load of a record word holding no word clears the register's bit
  -- (the hardware loads whatever the word holds; nothing reads it unchecked).
  -- (`d`: the word was stored dead, `rdead`; a word never stored faults, as any)
  rec-load-value : AbstractReg → Maybe (StoredValue FS) → Bool → LocState FS → LocState FS
  rec-load-value dst (just v) d     s = record s { regs = writeReg (regs s) dst v }
  rec-load-value dst nothing  true  s = record s { regs = drop-bit (regs s) dst }
  rec-load-value dst nothing  false s = record s { halted = true ; faulted = true }

  rec-load : AbstractReg → ℕ → Maybe (ValueLocation FS) → LocState FS → LocState FS
  rec-load dst k (just loc) s = rec-load-value dst (readLoc s loc) (rdead s k) s
  rec-load dst k nothing    s = record s { halted = true ; faulted = true }

  -- …and a store of an unwritten register leaves the word holding none
  rec-forget : ℕ → Maybe (ValueLocation FS) → LocState FS → LocState FS
  rec-forget k (just (AtDynamic hl)) s = record s { heapMem = forgetHeapMem (heapMem s) hl ; rdead = gp-upd k true (rdead s) }
  rec-forget k (just (AtStack _ _))  s = record s { halted = true ; faulted = true }
  rec-forget k nothing               s = record s { halted = true ; faulted = true }

  -- Same shape for stores: if dst-resolution fails, halt.
  exec-store-via-resolved : Maybe (ValueLocation FS) → StoredValue FS →
                            LocState FS → LocState FS
  exec-store-via-resolved (just loc) v s = writeLoc s loc v
  exec-store-via-resolved nothing    _ s = record s { halted = true ; faulted = true }

  -- D770: a record word stored from a register with its bit (`b`): the word, or none
  rec-store : ℕ → Maybe (ValueLocation FS) → Bool → StoredValue FS → LocState FS → LocState FS
  rec-store k g b v s = if b then exec-store-via-resolved g v s else rec-forget k g s

  -- Plan 0.27: `-suc` variants of the resolved load/store helpers, dispatching
  -- on the resolved Maybe address EXPLICITLY (no `with`). exec-abstract's
  -- load-indirect-suc / store-indirect-suc route through these so that a
  -- `sv-as-loc … ≡ just loc` hypothesis can be `rewrite`-n to reduce the
  -- result transparently — the old `with sv-as-loc …` froze that behind a
  -- generated auxiliary (the StoredValue-with-block reduction problem).


  -- Plan 0.123 B.4 R1: the offset forms, `with`-free for the same reason.
  exec-load-at-resolved : ℕ → AbstractReg → Maybe (ValueLocation FS) → LocState FS → LocState FS
  exec-load-at-resolved k dst (just loc) s = exec-load-with-value dst (readLoc s (offsetLoc loc k)) s
  exec-load-at-resolved k dst nothing    s = record s { halted = true ; faulted = true }

  -- D385: a store at an offset writes a cell OF ITS BLOCK, or faults (D367: a
  -- target cannot follow a store past its block — it would write another
  -- block's words). The pointer's own cell is in bounds by `PtrB`; the words
  -- after it are not, so the offset store checks. A stack location is not
  -- checked: no register holds one (`StackPtrWF`) until frames hold values (β).
  in-block? : (ℕ → ℕ) → ValueLocation FS → Bool
  in-block? bs (AtStack _ _)  = true
  in-block? bs (AtDynamic hl) = heap-offset hl <ᵇ bs (ref-id (heap-ref hl))

  exec-store-in-block : Bool → ValueLocation FS → StoredValue FS → LocState FS → LocState FS
  exec-store-in-block true  loc v s = writeLoc s loc v
  exec-store-in-block false _   _ s = record s { halted = true ; faulted = true }

  exec-store-at-resolved : (ℕ → ℕ) → ℕ → Maybe (ValueLocation FS) → StoredValue FS → LocState FS → LocState FS
  exec-store-at-resolved bs k (just loc) v s = exec-store-in-block (in-block? bs (offsetLoc loc k)) (offsetLoc loc k) v s
  exec-store-at-resolved bs k nothing    _ s = record s { halted = true ; faulted = true }

  -- D385: an address at an offset is a cell OF ITS BLOCK, or the step faults:
  -- a heap pointer always addresses a cell of its block (`PtrB`).
  exec-addr-in-block : AbstractReg → Bool → ValueLocation FS → LocState FS → LocState FS
  exec-addr-in-block dst true  loc s = record s { regs = writeReg (regs s) dst (SV-Ptr loc) }
  exec-addr-in-block dst false _   s = record s { halted = true ; faulted = true }

  exec-addr-at-resolved : AbstractReg → (ℕ → ℕ) → ℕ → Maybe (ValueLocation FS) → LocState FS → LocState FS
  exec-addr-at-resolved dst bs k (just loc) s = exec-addr-in-block dst (in-block? bs (offsetLoc loc k)) (offsetLoc loc k) s
  exec-addr-at-resolved dst bs k nothing    s = record s { halted = true ; faulted = true }

  -- D454: an offset access through a STACK pointer reaches a slot of a LIVE
  -- frame (the current one or a saved one), inside its window; anything else
  -- faults (the resolution is `nothing`). A heap location passes unchanged.
  live-frames : AllocState {FS} → List (FrameSemantics.Frame FS × ℕ)
  live-frames al = (current-frame al , frame-slots al) ∷ saved-frames al

  in-window : List (FrameSemantics.Frame FS × ℕ) → FrameSemantics.Frame FS → ℕ → Bool
  in-window []             f j = false
  in-window ((g , b) ∷ fr) f j = win-pick (FrameSemantics._≟F_ FS g f) (j <ᵇ b) (in-window fr f j)

  stack-gate : Bool → ValueLocation FS → Maybe (ValueLocation FS)
  stack-gate true  loc = just loc
  stack-gate false _   = nothing

  -- D470: the allocator record's word `k` (the reserved ref 0), once the record
  -- is handed out (the counter past it; the start's state has it at 1)
  -- D470 (3c3): a store's block must be live — a freed block's size is 0 to the
  -- store gate (its own size stays, for the other gates), so a run that does not
  -- fault writes no freed block
  live-size : AllocState {FS} → ℕ → ℕ
  live-size al r = if freed al r then 0 else block-size al r

  rec-at : ℕ → ℕ → Maybe (ValueLocation FS)
  rec-at zero    _ = nothing
  rec-at (suc _) k = just (AtDynamic (heap-loc (mkHeapRef 0) k))

  rec-gate : AllocState {FS} → ℕ → Maybe (ValueLocation FS)
  rec-gate al k = rec-at (next-heap-ref al) k

  frame-gate : AllocState {FS} → ℕ → Maybe (ValueLocation FS) → Maybe (ValueLocation FS)
  frame-gate al k (just (AtStack f j))  = stack-gate (in-window (live-frames al) f (k + j)) (AtStack f j)
  frame-gate al k (just (AtDynamic hl)) = just (AtDynamic hl)
  frame-gate al k nothing               = nothing

  -- D454: an offset ADDRESS is formed inside a heap block only; a stack
  -- address comes from `lea-slot` alone (D453)
  heap-gate : Maybe (ValueLocation FS) → Maybe (ValueLocation FS)
  heap-gate (just (AtDynamic hl)) = just (AtDynamic hl)
  heap-gate (just (AtStack _ _))  = nothing
  heap-gate nothing               = nothing

  -- the gate passes the location as it is, or faults
  stack-gate-or : ∀ (b : Bool) (loc : ValueLocation FS) → (stack-gate b loc ≡ just loc) ⊎ (stack-gate b loc ≡ nothing)
  stack-gate-or true  loc = inj₁ refl
  stack-gate-or false loc = inj₂ refl

  -- a passed stack location had its window check succeed
  stack-gate-true : ∀ (b : Bool) (loc : ValueLocation FS) → stack-gate b loc ≡ just loc → b ≡ true
  stack-gate-true true  loc _ = refl
  stack-gate-true false loc ()

  gate-or : ∀ (al : AllocState {FS}) (k : ℕ) (loc : ValueLocation FS)
          → (frame-gate al k (just loc) ≡ just loc) ⊎ (frame-gate al k (just loc) ≡ nothing)
  gate-or al k (AtStack f j)  = stack-gate-or (in-window (live-frames al) f (k + j)) (AtStack f j)
  gate-or al k (AtDynamic hl) = inj₁ refl

  -- D454 (d): a value of `n` words passed BY ADDRESS (a SigOp's argument, its
  -- answer's buffer) is inside a live frame's window: its last word is (a window
  -- is a prefix of its frame, so every word below is too). A value of no words
  -- passes; a heap address (plan 0.111 S4: the lowering copies an argument to
  -- the call's area, and a heap block's extent is not known here) and a word
  -- that is no address do not.
  -- (`fr` the live frames, `live-frames al`)
  range-ok : List (FrameSemantics.Frame FS × ℕ) → ℕ → StoredValue FS → Bool
  range-ok fr zero    _                          = true
  range-ok fr (suc n) (SV-Ptr (AtStack f j))     = in-window fr f (n + j)
  range-ok fr (suc n) (SV-Ptr (AtDynamic _))     = false
  range-ok fr (suc n) (SV-Lit _ _)               = false
  range-ok fr (suc n) (SV-Tag _)                 = false
  range-ok fr (suc n) (SV-Code _)                = false

  -- D470 (3c3b): an in-memory ANSWER is written without the store gate, so its
  -- words must lie in a live frame (D451: a caller's buffer); a heap pointer
  -- fails, and (plan 0.111 S4) a word that is no address
  ans-ok : List (FrameSemantics.Frame FS × ℕ) → ℕ → StoredValue FS → Bool
  ans-ok fr zero    _                          = true
  ans-ok fr (suc n) (SV-Ptr (AtStack f j))     = in-window fr f (n + j)
  ans-ok fr (suc n) (SV-Ptr (AtDynamic _))     = false
  ans-ok fr (suc n) (SV-Lit _ _)               = false
  ans-ok fr (suc n) (SV-Tag _)                 = false
  ans-ok fr (suc n) (SV-Code _)                = false

  -- plan 0.111 S4: an answer's buffer comes after the argument's `n` words, in
  -- the same frame, so that a callee may write the one while it reads the other
  -- (`Once.Spec.ABI`'s `dst-apart`)
  same-frame : ∀ {P : Set} → Dec P → Bool → Bool
  same-frame (yes _) b = b
  same-frame (no _)  _ = false

  after-arg : ℕ → StoredValue FS → StoredValue FS → Bool
  after-arg zero    _ _ = true
  after-arg (suc n) (SV-Ptr (AtStack f j)) (SV-Ptr (AtStack g k)) = same-frame (FrameSemantics._≟F_ FS f g) ((n + j) <ᵇ k)
  {-# CATCHALL #-}
  after-arg (suc n) _ _ = false

  exec : Instr FS → LocState FS → LocState FS

  exec (load dst src) s =
    exec-load-via-resolved dst (resolveSourceExt (regs s) src) s

  exec (store dst src) s =
    exec-store-via-resolved
      (resolveSourceExt (regs s) dst)
      (readReg (regs s) src)
      s

  exec (mov dst src) s =
    record s { regs = writeReg (regs s) dst (readReg (regs s) src) }

  -- Lemmas for exec-load behavior (definitionally equal, but named for clarity)
  exec-load-just : ∀ dst v s →
    exec-load-with-value dst (just v) s ≡ record s { regs = writeReg (regs s) dst v }
  exec-load-just _ _ _ = refl

  exec-load-nothing : ∀ dst s →
    exec-load-with-value dst nothing s ≡ record s { halted = true ; faulted = true }
  exec-load-nothing _ _ = refl

  execList : List (Instr FS) → LocState FS → LocState FS
  execList [] s = s
  execList (i ∷ is) s with halted s
  ... | true  = s
  ... | false = execList is (exec i s)

------------------------------------------------------------------------
-- Execution Lemmas
------------------------------------------------------------------------

module ExecLemmas {FS : FrameSemantics} where
  open MemOps {FS}
  open ExecFinal {FS}

  -- | Plan 0.13.2: helper to unify the two Maybe-layers introduced
  -- by resolveSourceExt now returning `Maybe ValueLocation`.
  -- Combines "resolve the source address" and "read the cell".
  resolved-readLoc : LocState FS → LocSourceExt FS → Maybe (StoredValue FS)
  resolved-readLoc s src with resolveSourceExt (regs s) src
  ... | just loc = readLoc s loc
  ... | nothing  = nothing

  -- | After load, dst holds the value from memory (when successful).
  -- Plan 0.13.2: takes the resolved address as an explicit arg to
  -- avoid double-`with` unification issues.
  load-result : ∀ dst src loc (s : LocState FS) v →
    resolveSourceExt (regs s) src ≡ just loc →
    readLoc s loc ≡ just v →
    readReg (regs (exec (load dst src) s)) dst ≡ v
  load-result dst src loc s v r-eq mem-eq
    with resolveSourceExt (regs s) src | r-eq
  ... | just loc' | refl with readLoc s loc' | mem-eq
  ...   | just v' | refl = writeReg-same (regs s) dst v'

  -- | After load (successful), other registers are preserved
  load-preserves-reg : ∀ dst src loc (s : LocState FS) r v →
    resolveSourceExt (regs s) src ≡ just loc →
    readLoc s loc ≡ just v →
    r ≢ dst →
    readReg (regs (exec (load dst src) s)) r ≡ readReg (regs s) r
  load-preserves-reg dst src loc s r v r-eq mem-eq r≢dst
    with resolveSourceExt (regs s) src | r-eq
  ... | just loc' | refl with readLoc s loc' | mem-eq
  ...   | just v' | refl = writeReg-preserves (regs s) dst r v' r≢dst

  -- | After load (resolve failed), registers unchanged
  load-failed-resolve-preserves : ∀ dst src (s : LocState FS) →
    resolveSourceExt (regs s) src ≡ nothing →
    regs (exec (load dst src) s) ≡ regs s
  load-failed-resolve-preserves dst src s r-eq
    with resolveSourceExt (regs s) src | r-eq
  ... | nothing | refl = refl

  -- | After load (read returned nothing), registers unchanged
  load-failed-read-preserves : ∀ dst src loc (s : LocState FS) →
    resolveSourceExt (regs s) src ≡ just loc →
    readLoc s loc ≡ nothing →
    regs (exec (load dst src) s) ≡ regs s
  load-failed-read-preserves dst src loc s r-eq mem-eq
    with resolveSourceExt (regs s) src | r-eq
  ... | just loc' | refl with readLoc s loc' | mem-eq
  ...   | nothing | refl = refl

  -- | Load preserves stack memory
  load-preserves-stackMem : ∀ dst src (s : LocState FS) →
    stackMem (exec (load dst src) s) ≡ stackMem s
  load-preserves-stackMem dst src s
    with resolveSourceExt (regs s) src
  ... | nothing  = refl
  ... | just loc with readLoc s loc
  ...   | just _  = refl
  ...   | nothing = refl

  -- | Load preserves heap memory
  load-preserves-heapMem : ∀ dst src (s : LocState FS) →
    heapMem (exec (load dst src) s) ≡ heapMem s
  load-preserves-heapMem dst src s
    with resolveSourceExt (regs s) src
  ... | nothing  = refl
  ... | just loc with readLoc s loc
  ...   | just _  = refl
  ...   | nothing = refl

  -- | After mov, dst holds what src held
  mov-result : ∀ dst src (s : LocState FS) →
    readReg (regs (exec (mov dst src) s)) dst ≡ readReg (regs s) src
  mov-result dst src s = writeReg-same (regs s) dst (readReg (regs s) src)

  -- | Mov preserves other registers
  mov-preserves-reg : ∀ dst src (s : LocState FS) r →
    r ≢ dst →
    readReg (regs (exec (mov dst src) s)) r ≡ readReg (regs s) r
  mov-preserves-reg dst src s r r≢dst =
    writeReg-preserves (regs s) dst r (readReg (regs s) src) r≢dst

  -- | Mov preserves memory
  mov-preserves-stackMem : ∀ dst src (s : LocState FS) →
    stackMem (exec (mov dst src) s) ≡ stackMem s
  mov-preserves-stackMem dst src s = refl

  mov-preserves-heapMem : ∀ dst src (s : LocState FS) →
    heapMem (exec (mov dst src) s) ≡ heapMem s
  mov-preserves-heapMem dst src s = refl

  -- | Load preserves halted status when memory read succeeds
  load-preserves-halted : ∀ dst src loc (s : LocState FS) v →
    resolveSourceExt (regs s) src ≡ just loc →
    readLoc s loc ≡ just v →
    halted (exec (load dst src) s) ≡ halted s
  load-preserves-halted dst src loc s v r-eq mem-eq
    with resolveSourceExt (regs s) src | r-eq
  ... | just loc' | refl with readLoc s loc' | mem-eq
  ...   | just _ | refl = refl

  -- | Load doesn't halt when memory read succeeds and not already halted
  load-no-halt : ∀ dst src loc (s : LocState FS) v →
    resolveSourceExt (regs s) src ≡ just loc →
    readLoc s loc ≡ just v →
    halted s ≡ false →
    halted (exec (load dst src) s) ≡ false
  load-no-halt dst src loc s v r-eq mem-eq not-halted =
    trans (load-preserves-halted dst src loc s v r-eq mem-eq) not-halted

  -- | Memory read is preserved when stackMem and heapMem unchanged.
  -- Now universal (post-Stage-E retirement): readLoc only depends on
  -- (stackMem, heapMem) for AtStack/AtDynamic, and is constantly
  -- `nothing` for Erased. The Stage-E InReg-postulate is gone with
  -- the constructor it was working around.
  readLoc-stackMem-eq : ∀ (s₁ s₂ : LocState FS) loc →
    stackMem s₁ ≡ stackMem s₂ →
    heapMem s₁ ≡ heapMem s₂ →
    readLoc s₁ loc ≡ readLoc s₂ loc
  readLoc-stackMem-eq s₁ s₂ (AtStack f k) stack-eq heap-eq =
    cong (λ m → m f k) stack-eq
  readLoc-stackMem-eq s₁ s₂ (AtDynamic hl) stack-eq heap-eq =
    cong (λ m → m hl) heap-eq

------------------------------------------------------------------------
-- Abstract Instructions
--
-- Higher-level instructions that map directly to IR operations.
-- Each AbstractInstr has a clear semantics at the LocState level
-- and compiles to one or more x86 instructions.
--
-- This is the trace layer: IR execution produces AbstractTrace,
-- which compiles to x86 and has per-instruction simulation proofs.
------------------------------------------------------------------------

-- Plan 0.32 (M3, flatten): FLAT control flow for the abstract machine,
-- mirroring the target (pc + label/je/jmp). Wrapped in a single
-- `instr-ctrl` AbstractInstr constructor to bound the exhaustive-match
-- cascade to one clause per function. Run by the pc/fuel flat `exec`
-- (a FlatState carries the pc + zero-flag); the legacy structured
-- `exec-trace`/`exec-abstract` (no pc) simply HALT on these — they are
-- never emitted into a structured trace, only into a flat program.
-- Plan 0.63 (D089): the label ARGUMENTS are `LabelId`, not `ℕ`. Provenance
-- stays where it already was — in WHICH CONSTRUCTOR (`c-label` vs `c-thunk`)
-- and WHICH LOOKUP (`find-label` vs `find-thunk`) — so this layer needs no
-- provenance field; only the identity becomes structured. See D089 for why a
-- bare counter cannot be unique: `cata-dispatch` emits its algebra's trace
-- twice, and a counter distinguishes occurrences only under a linear walk.
data FlatCtrl : Set where
  c-label              : LabelId → FlatCtrl  -- label marker (pc passes through)
  c-jmp                : LabelId → FlatCtrl  -- unconditional jump to label
  -- Plan 0.34: a conditional branch is ONE portable unit (condition +
  -- target), lowered per target (x86: cmp+je = 2 instrs; RISC-V: beqz = 1).
  -- No flags register in the abstract machine — the condition is computed
  -- and consumed inside this single step.
  c-branch-tag-zero     : LabelId → FlatCtrl -- if *Input1 tag ≟ SV-Tag 0, jump
  -- ★ D630 (plan 0.159): a branch on a REGISTER's word — jump when its being the tag 0 is `z` (as
  -- `c-branch-tag-zero`'s test: a tag, or a heap pointer (not 0); else a fault). x86 `test r, r; je/jne`.
  -- Either polarity, so the emitter falls into whichever side is laid out next.
  c-branch-reg          : Cond → Bool → LabelId → FlatCtrl
  -- Plan 0.63: the call/return half of flat control. A RETURN is pure
  -- control flow, so it belongs here rather than as a top-level
  -- AbstractInstr (which would force a clause at the 13 sites that treat
  -- `instr-ctrl c` opaquely). `c-thunk` marks a closure body's entry: it
  -- is a label like `c-label`, but in the `thunk` provenance (D082), so a
  -- jump can never land on a body entry and a call can never land on a
  -- jump label — definitionally, not by counter accident.
  -- Plan 0.63 step 2a: the markers CARRY THE BODY'S SLOT BUDGET, because
  -- the per-body frame is part of them. The concrete body is
  -- `.L_thunk_n: subq $b*8,%rsp ; … ; addq $b*8,%rsp ; ret` — and that
  -- `subq` is LOAD-BEARING: `call` pushes a return address, so a frameless
  -- body's slot k would sit at `caller_base − 8 + 8k` and clobber the
  -- caller's slots from k = 1 on. Keeping the reservation ON THE MARKER
  -- (rather than giving `instr-alloc-stack` a producer again) means the
  -- frame moves at exactly the two instructions that also move the pc, and
  -- it moves via `enter-frame`/`leave-frame` — an AllocState-only update,
  -- so the register file is untouched.
  -- D245: the marker is a CALLABLE ENTRY (`EntryId`): a closure body
  -- (`e-thunk ℓ`, written `c-thunk ℓ b` below) or one of the program's own
  -- functions (`e-fn f`), which a direct call enters. It is one notion with one
  -- frame discipline, so the invariants about entries are stated once.
  c-entry               : EntryId → ℕ → FlatCtrl -- callable entry: identity, budget
  c-ret                 : ℕ → FlatCtrl     -- return: budget to release
  -- D245: a DIRECT call of the program's function `f` (IR `Call f`). It is a
  -- closure call whose target is named statically instead of read from a
  -- closure record.
  c-call-fn             : CanonicalName → FlatCtrl
  -- Plan 0.107: THE PROGRAM STARTS — the first instruction of every program
  -- image, and of the emitted file (`_start`). It reserves the outermost unit's
  -- frame (its budget) exactly as a body entry does, and it is where each
  -- target initialises its heap register to the runtime's `.bss` heap — the
  -- only runtime set-up there is, written in the machine, not beside it.
  -- Nothing calls the program, so unlike `c-entry` it spills no return.
  -- D492 (stage 4): and the stack it reserves above the limit, in words (the start's
  -- function's static depth; the certificate checks it: `StackDepth.Cert.start-le`)
  c-start               : ℕ → ℕ → FlatCtrl
  -- D320: THE PROGRAM LEAVES — where `main`'s unit returns, the run ends by the
  -- Host's `leave` (`enter ; main ; leave`). The compiler never knows the Host:
  -- every target lowers it to a call of the one fixed symbol the Host defines.
  c-leave               : FlatCtrl
  -- ★ plan 0.159 shape 1 (a tree freed): A WORD PUSHED, AND POPPED — how a loop keeps the subtrees that wait, its
  -- depth the data's, without a call. A push enters a frame of one word and writes it there, a pop reads it and
  -- leaves the frame (`Flat.do-push`/`do-pop`: `enter-frame`/`leave-frame`, as an entry and a return), so a
  -- function with words pushed has no slots of its own in reach. Like `c-start`, a push checks its own room.
  c-push                : AbstractReg → FlatCtrl
  c-pop                 : AbstractReg → FlatCtrl
  -- …and the word `k` past the one a register points at, pushed UNLESS IT IS THE TAG 0 (a null child does not wait)
  c-push-at             : AbstractReg → ℕ → FlatCtrl
  -- ★ plan 0.159 C9 (a tree's fold): a word pushed, and a function called while words are pushed, the room for both asked
  -- before (`l-room`)
  c-keep                : AbstractReg → FlatCtrl
  c-call-top            : CanonicalName → FlatCtrl

-- A closure-body entry, the marker's original form (Plan 0.63, D082).
pattern c-thunk ℓ b = c-entry (e-thunk ℓ) b


-- D472: the cell allocator's record (ref 0, at the region's bottom) is a fixed
-- 64 words — word 0 the arch's (D488: the stack limit, which the start writes),
-- words 1 and 2 scratch, a head per class from word 3 — so the blocks begin 64
-- words up
rec-size : ℕ
rec-size = 64

-- D488: the record's words the abstract code may use — all but word 0, the arch's
-- stack limit, which no abstract step reads or writes
RecW : ℕ → Set
RecW zero    = ⊥
RecW (suc k) = suc k < rec-size

recw-< : ∀ k → RecW k → k < rec-size
recw-< (suc k) lt = lt

-- D488: the stack the start reserves above the limit, in words, for a program
-- whose depth is not bounded statically (a stated default, as CakeML fixes its
-- stack's size at start): 256 KiB on the 64-bit targets, 128 KiB on x86-32,
-- inside seL4's 1 MiB program regions
-- (opaque: no proof needs its value, and a literal this size under `_*_`
-- unfolds one `suc` at a time in conversion)
opaque
  start-stack-words : ℕ
  start-stack-words = 32768

-- D488: a room check's need, in words: cells (`room-h`) and stack (`room-s`)
record Room : Set where
  constructor room
  field
    room-h room-s : ℕ

-- D528: a move is a LOAD into a register or a STORE from one. Every target
-- lowers each to one instruction (x86 `mov`/`lea`, riscv load/store/`mv`/`addi`/
-- `li`). A `Place` is a word that can be read and written; a `Src` is what a
-- load reads. Both are generic in the register, so a register file (plan 0.159
-- R4) adds registers, not forms.
data Place : Set where
  p-slot : Slot → Place                 -- the current frame's slot
  p-at   : AbstractReg → ℕ → Place      -- word k at the register's pointer (gated, D454)
  p-rec  : ℕ → Place                    -- the allocator record's word (D470)

data Src : Set where
  s-reg       : AbstractReg → Src                    -- a register
  s-word      : Place → Src                          -- a place's word
  s-addr-slot : Slot → Src                           -- a slot's address
  s-addr-at   : AbstractReg → ℕ → Src                -- word k's address (gated, D385)
  s-tag       : ℕ → Src                              -- a sum's tag
  s-const     : ∀ {A : Type} (p : FitsInReg A) → LitPayload p → Src   -- a literal (plan 0.11)
  s-code      : LabelId → Src                        -- a closure body's address

data AbstractInstr : Set where
  -- D528: the moves. (D527 deleted the forms no lowering emitted; the old
  -- fixed-operand forms are the pattern synonyms below.)
  instr-load  : Src → AbstractReg → AbstractInstr        -- r := src
  instr-store : AbstractReg → Place → AbstractInstr      -- place := r

  instr-call-closure : AbstractInstr              -- jump to closure code

  -- Plan 0.10 Phase B / Phase A step 1: SigOp dispatch.
  --
  -- Carries the SigOpInfo (name + semI + semM). Per-arch
  -- compile-abstract uses `name si` to decide what assembly to emit
  -- (e.g., "exit" → mov $60, %rax; syscall). The proof layer can
  -- consult `semI si` / `semM si` for per-name discharge of
  -- `sigop-codegen-faithful` and `ir-to-trace-correct-sigop` — see
  -- `Once.SigOp.Info` for the spec layer.
  --
  -- Type indices A, B are implicit and recoverable when needed by
  -- pattern-matching on `instr-sigop {A} {B} si`.
  instr-sigop : ∀ {A B : Type} → SigOpInfo A B → AbstractInstr

  -- Plan 0.2.4.2 Phase A: Load the address of a closure-body label
  -- into Output. The argument `n : ℕ` indexes into the parent
  -- function's per-function table of closure-body labels — Plan
  -- 0.2.4.2 D5 (stateful counter, local to each parent function).
  --
  -- Per-arch `compile-abstract` lowers this to a label-relative
  -- address load (`lea .L_thunk_<n>(%rip), %rax` on x86-64).
  --
  -- Plan 0.2.4.2 Phase D follow-up: capture the current Input1
  -- register into the closure-register convention slot (e.g.
  -- `%r12` on x86-64). Used in `apply`'s setup trace to keep the
  -- closure pointer alive across pair-construction so that
  -- `instr-call-closure` (lowered to `call *0x8(%r12)`) has a
  -- valid target.
  --
  -- Abstract semantics: identity. We don't model the closure
  -- register separately at the abstract level — it's purely a
  -- per-arch calling-convention concern.
  -- Used by `curry`'s codegen to set up the closure record's
  -- code-pointer slot.
  instr-save-closure-reg : AbstractInstr

  -- Plan 0.14 Phase A — heap allocation primitive.
  --
  -- `instr-alloc-heap n`: allocate a fresh heap block (n cells), bump
  -- `next-heap-ref`, write the resulting `SV-Ptr (AtDynamic …)` to Output.
  -- Caller subsequently writes the cells via `store-indirect` /
  -- `store-indirect-suc` and reads them via `load-indirect` /
  -- `load-indirect-suc`.
  --
  -- The `n` parameter is the cell count for codegen / sigop dispatch;
  -- the abstract semantics treats every `instr-alloc-heap _` as a single
  -- fresh `AtDynamic` whose `sucLoc` chains give access to all n cells
  -- (HeapLocation already supports this).
  instr-alloc-heap : AbstractReg → ℕ → AbstractInstr   -- PROTOTYPE (0.159 build loop): the block into the register given

  -- Plan 0.29 (M5): register-only ops (plan 0.135: just `out-nz` now).
  -- No heap, no slot, frame-preserving — its whole cascade mirrors
  -- `mov-to-output`.
  instr-reg-op : RegOp → AbstractInstr

  -- Plan 0.32 (M3): flat control flow (label/jump/test). Added LAST for
  -- MAlonzo ctor-index stability. Structured exec halts on these; the
  -- flat pc/fuel exec interprets them. See FlatCtrl above.
  instr-ctrl : FlatCtrl → AbstractInstr

  -- Plan 0.123 M2: `instr-free-heap n` frees the `n`-cell heap block whose
  -- base `Input1` points at. The run's frees are what the no-leak claim
  -- (`Once.Implementation.NoLeak`, B.0) counts. Memory-non-destructive: no
  -- machine state changes (the bump allocator never reuses a block), and
  -- not emittable yet (`EmittableI`): the compiler emits it from M4 on.
  -- Added LAST for MAlonzo ctor-index stability.
  instr-free-heap : ℕ → AbstractInstr

  -- Plan 0.123 A.4 (D374): `instr-room k` checks that the next `k` words fit
  -- between the cell frontier and the stack, and ends the run `exhausted` (a
  -- call of the Host's `once_exhausted`) when they do not. The abstract
  -- machine has unbounded memory, so here it is a no-op; the run that ends
  -- is the concrete one. Not emittable yet (`EmittableI`). Added LAST for
  -- MAlonzo ctor-index stability.
  -- D488: the need is two parts, `Room`: cell words (`frontier + h ≤ L`) and
  -- stack words (`L + s ≤ sp`).
  instr-room : Room → AbstractInstr

  -- D634 (plan 0.159): `instr-free-chain n` frees a CHAIN of `n`-cell blocks: `Output`'s block, then
  -- the block its word `free-link` points at, to `Input1`'s block (inclusive). A consumed list whose
  -- cells link there is already a free list's chain, so the allocator frees it whole in one splice
  -- (`AllocExpand.chain-code`), as the hand code's `SPLICE2`. Added LAST for MAlonzo ctor-index
  -- stability.
  -- D814 (PROTOTYPE): the first and the last block in registers, its operands (no marshalling through
  -- Output/Input1).
  instr-free-chain : ℕ → AbstractReg → AbstractReg → AbstractInstr

  -- plan 0.159 C3: a loop's own hold on a free list (`ListOp`). Added LAST for MAlonzo ctor-index stability.
  instr-list : ListOp → AbstractInstr

-- the word a free block links its list through (the allocator's lists, `AllocExpand`, and a chain)
free-link : ℕ
free-link = 0

-- D528: the fixed-operand forms the lowerings emit, as what they are. A flat
-- value's word k is at an offset from Input1 (plan 0.123 B.4, D381: `load-at`,
-- `store-at`, `addr-at`); the allocator record's word k (D470: `load-rec`,
-- `store-rec`); a literal, a tag, a closure body's address (plans 0.11, 0.13.1,
-- 0.2.4.2).
pattern mov-to-output          = instr-load (s-reg Input1) Output
pattern mov-to-input           = instr-load (s-reg Output) Input1
pattern load-from-slot k       = instr-load (s-word (p-slot k)) Output
pattern restore-input k        = instr-load (s-word (p-slot k)) Input1
pattern store-at-slot k        = instr-store Output (p-slot k)
pattern lea-slot k             = instr-load (s-addr-slot k) Output
pattern load-at k              = instr-load (s-word (p-at Input1 k)) Output
pattern store-at k             = instr-store Output (p-at Input1 k)
pattern addr-at k              = instr-load (s-addr-at Input1 k) Output
pattern load-rec k             = instr-load (s-word (p-rec k)) Output
pattern store-rec k            = instr-store Output (p-rec k)
pattern instr-load-tag-lit n   = instr-load (s-tag n) Output
pattern instr-load-const p v   = instr-load (s-const p v) Output
pattern instr-load-code-addr ℓ = instr-load (s-code ℓ) Output

-- | A trace is a sequence of abstract instructions
-- D245: the two CALLS, a closure call and a direct call of a program function.
-- A return address is one past either.
CallI : AbstractInstr → Set
CallI instr-call-closure         = ⊤
CallI (instr-ctrl (c-call-fn _)) = ⊤
CallI (instr-ctrl (c-call-top _)) = ⊤
{-# CATCHALL #-}
CallI _                          = ⊥

AbstractTrace : Set
AbstractTrace = List AbstractInstr

-- (decision c) a compare-and-branch's operand is one the target reads (`ropnds-fit` at its memop flag;
-- the run's check, `Flat.reg-test`): what the image owes so that the lowering is the branch and not the
-- trap (riscv64's `cmpBr` catch-all `unimp`, which references no label). The view: the compare's operand.
cmp-opnd : AbstractInstr → Maybe ROpnd
cmp-opnd (instr-ctrl (c-branch-reg (cd-cmp o a x) z n)) = just x
{-# CATCHALL #-}
cmp-opnd _                                              = nothing

-- (decision B) A WRITER WHOSE ZERO FLAG IS ITS ANSWER'S: a register SigOp into a general register, its block's root an
-- `Int` subtract, or a remainder by a literal ≥ 2 (its last operation subtracts): a two-address target subtracts in
-- place, whatever its registers. An add is none: it may be an address sum (x86 `lea`), which writes no flag.
divisor : (ℕ → Maybe ℕ) → ∀ {sh} → Once.Arith.Machine.IR.MArithIR sh Once.Arith.Type.NInt → Maybe ℕ
divisor ls (Once.Arith.Machine.IR.alit (Data.Integer.Base.+ n)) = just n
divisor ls (Once.Arith.Machine.IR.ainput p)                = ls (Once.Arith.Machine.Shape.flat-off p)
{-# CATCHALL #-}
divisor ls e                                               = nothing

two≤ : Maybe ℕ → Bool
two≤ (just (suc (suc _))) = true
{-# CATCHALL #-}
two≤ _                    = false

zfRoot : ∀ {A B} → SigOpSem A B → (ℕ → Maybe ℕ) → Bool
zfRoot (blockV {n = Once.Arith.Type.NInt} (Once.Arith.Machine.IR.asub _ _) _ _) ls = true
zfRoot (blockV {n = Once.Arith.Type.NInt} (Once.Arith.Machine.IR.amod _ y) _ _) ls = two≤ (divisor ls y)
{-# CATCHALL #-}
zfRoot _                                                                        ls = false

data ZfWriter : AbstractInstr → AbstractReg → Set where
  zw : ∀ {A B} (si : SigOpInfo A B) (as : List ROpnd) (g : ℕ) → zfRoot (SigOpInfo.sem si) (ropndLits as) ≡ true
     → ZfWriter (instr-reg-op (r-sigop si as (Gp g))) (Gp g)

FitAt : Bool → Bool → Maybe ROpnd → Set
FitAt m i nothing  = ⊤
FitAt m i (just x) = ropnds-fit m i (x ∷ []) ≡ true

CmpFit : Bool → Bool → AbstractInstr → Set
CmpFit m i j = FitAt m i (cmp-opnd j)

------------------------------------------------------------------------
-- D159 / plan 0.89 Phase B: A PROGRAM IS A COMPILATION UNIT.
--
-- The type lives HERE, beside `AbstractTrace`, and not in the emitter where
-- D159 first put it. A program is what the MACHINE runs; the emitter merely
-- produces one. Phase B is what showed this: `Machine.Flat` must take a unit
-- (so `fetch` can be block-relative and `find-label` block-LOCAL), and `Flat`
-- is below `IRToTrace`, so the emitter cannot be the type's home.
--
-- `entry-budget` is the entry block's frame reservation — the terminator
-- `c-ret` carries it, mirroring the concrete `functionEpilogue`. `blocks` are
-- the called bodies, NAMED: `(label , frame budget , trace)`, exactly the shape
-- the three backends' `emit-thunk-body` already consumes. No global positions
-- appear anywhere in this type; that is the whole point.
--
-- No `CanonicalName` is needed: block labels are raw `ℕ` here. `link` and
-- `block-layout`, which build `ℓ o lbl`, stay in the emitter.
------------------------------------------------------------------------
record CompUnit : Set where
  constructor unit
  field
    entry-budget : ℕ
    entry        : AbstractTrace
    blocks       : List (LabelId × ℕ × AbstractTrace)
open CompUnit

block-layout : LabelId × ℕ × AbstractTrace → AbstractTrace
block-layout (lbl , b , t) =
  instr-ctrl (c-thunk lbl b) ∷ t ++ instr-ctrl (c-ret b) ∷ []

blocks-layout : List (LabelId × ℕ × AbstractTrace) → AbstractTrace
blocks-layout []       = []
blocks-layout (b ∷ bs) = block-layout b ++ blocks-layout bs

-- The block channel is a `++`-homomorphism: every composite emitter clause
-- concatenates its sub-IRs' block lists, and every whole-program walk over
-- `blocks-layout` needs to follow that split (D160).
blocks-layout-++ : ∀ (bs cs : List (LabelId × ℕ × AbstractTrace))
                 → blocks-layout (bs ++ cs) ≡ blocks-layout bs ++ blocks-layout cs
blocks-layout-++ []       cs = refl
blocks-layout-++ (b ∷ bs) cs =
  trans (cong (block-layout b ++_) (blocks-layout-++ bs cs))
        (sym (++-assoc (block-layout b) (blocks-layout bs) (blocks-layout cs)))

-- THE PLACEMENT, and the only one. Mirrors `Compile.agda`'s
-- `asm ++ functionEpilogue ++ bodies`: the entry block, ITS TERMINATOR, then
-- the named blocks. The terminator is what the abstract trace never had — it
-- ended by falling off, which is only correct while nothing follows it.
link : CompUnit → AbstractTrace
link u = entry u ++ instr-ctrl (c-ret (entry-budget u)) ∷ blocks-layout (blocks u)

-- THE OUTERMOST UNIT, linked. Nothing called the program, so there is nothing
-- to return to: where a body returns, the program LEAVES (D320) — the Host's
-- `leave` ends the run, which is observed as `returned`. (Plan 0.107 stopped
-- silently here, a jump to itself — observed as a run that never ends; linked
-- with `c-ret`, the model said "halted" while the hardware returned into
-- whatever word sat on the stack.)
link-top : CompUnit → AbstractTrace
link-top u =
  entry u ++ instr-ctrl c-leave ∷ blocks-layout (blocks u)

------------------------------------------------------------------------
-- D168 / plan 0.89 Phase D1 — WHERE A BLOCK'S BODY SITS IN THE LINKED IMAGE.
--
-- A closure body is a fragment in the MIDDLE of `link u`: the entry, its
-- terminator and the earlier blocks precede it; its own `c-ret` and the later
-- blocks follow. Relocating it therefore needs `link u` presented as
-- `pre ++ (body ++ post)`, and this is that presentation — pure list algebra,
-- so it is proved once here rather than re-derived at each use.
--
-- `link-pre` is also the block's OFFSET: `length link-pre` is where the body
-- starts, which is what `FlatSteps-middle` shifts by.
------------------------------------------------------------------------

link-pre : CompUnit → List (LabelId × ℕ × AbstractTrace) → LabelId → ℕ → AbstractTrace
link-pre u before lbl b =
  entry u ++ instr-ctrl (c-ret (entry-budget u)) ∷
  (blocks-layout before ++ instr-ctrl (c-thunk lbl b) ∷ [])

link-post : List (LabelId × ℕ × AbstractTrace) → ℕ → AbstractTrace
link-post after b = instr-ctrl (c-ret b) ∷ blocks-layout after

link-block-split :
  ∀ (u : CompUnit) (before after : List (LabelId × ℕ × AbstractTrace))
    (lbl : LabelId) (b : ℕ) (t : AbstractTrace)
  → blocks u ≡ before ++ (lbl , b , t) ∷ after
  → link u ≡ link-pre u before lbl b ++ (t ++ link-post after b)
link-block-split u before after lbl b t eq =
  trans (cong (λ bs → entry u ++ instr-ctrl (c-ret (entry-budget u)) ∷ blocks-layout bs) eq)
  (trans (cong (λ z → entry u ++ instr-ctrl (c-ret (entry-budget u)) ∷ z) inner)
         -- …and pull `entry u` back out: the goal's right-hand side is
         -- `(entry u ++ X) ++ Y`, not `entry u ++ _`.
         (sym (++-assoc (entry u)
                 (instr-ctrl (c-ret (entry-budget u)) ∷
                   (blocks-layout before ++ instr-ctrl (c-thunk lbl b) ∷ []))
                 (t ++ link-post after b))))
  where
    -- `blocks-layout (before ++ blk ∷ after)` unfolded, then re-associated so
    -- the body `t` is the middle factor.
    inner : blocks-layout (before ++ (lbl , b , t) ∷ after)
          ≡ (blocks-layout before ++ instr-ctrl (c-thunk lbl b) ∷ [])
            ++ (t ++ (instr-ctrl (c-ret b) ∷ blocks-layout after))
    inner =
      trans (blocks-layout-++ before ((lbl , b , t) ∷ after))
        (trans (cong (blocks-layout before ++_)
                 (++-assoc (instr-ctrl (c-thunk lbl b) ∷ t) (instr-ctrl (c-ret b) ∷ [])
                           (blocks-layout after)))
               (sym (++-assoc (blocks-layout before) (instr-ctrl (c-thunk lbl b) ∷ [])
                              (t ++ (instr-ctrl (c-ret b) ∷ blocks-layout after)))))


------------------------------------------------------------------------
-- Abstract Instruction Semantics
--
-- Operational semantics for AbstractInstr. Each instruction transforms
-- (LocState, AllocState) → (LocState, AllocState).
--
-- This is the specification that x86 refinement must preserve.
------------------------------------------------------------------------

-- D451 (top level: no machine in it)
-- the answers that are in memory: a product's, a sum's (a static fact of the
-- codomain, so a sigop at any other writes no memory)
in-memory? : Type → Bool
in-memory? (A * B)    = true
in-memory? (A Ty.+ B) = true
{-# CATCHALL #-}
in-memory? _          = false

in-memory-nofit : ∀ (B : Type) → in-memory? B ≡ true → fits-in-reg? B ≡ nothing
in-memory-nofit (A * B)    _ = refl
in-memory-nofit (A Ty.+ B) _ = refl
in-memory-nofit Int        ()
in-memory-nofit Float      ()
in-memory-nofit Unit       ()
in-memory-nofit Ty.Void    ()
in-memory-nofit (Ty.var _) ()
in-memory-nofit (_ Ty.⇒[ _ ] _) ()
in-memory-nofit (Ty.μ _)   ()
in-memory-nofit (Ty.ν _ _) ()

module AbstractExec {FS : FrameSemantics} where
  open FrameSemantics FS
  open MemOps {FS}
  open ExecFinal {FS}

  ------------------------------------------------------------------------
  -- Helper functions for instructions that read from memory
  --
  -- These expose the decision point (Maybe result) for external proofs.
  -- Using these helpers, external code can prove properties by cases on
  -- the Maybe value rather than needing with-pattern alignment.
  ------------------------------------------------------------------------

  -- Helper for load-from-slot: applies memory read result.
  -- Plan 0.13.2: read result is now `Maybe StoredValue`.
  exec-load-from-slot-with-value : Maybe (StoredValue FS) → LocState FS →
                                   AllocState {FS} → LocState FS × AllocState {FS}
  -- D528: the load of `s-word (p-slot k)` into Output (`load-src`), paired.
  exec-load-from-slot-with-value mv s alloc = exec-load-with-value Output mv s , alloc

  -- Helper for restore-input: applies memory read result.
  -- Plan 0.13.2: read result is now `Maybe StoredValue`.
  exec-restore-input-with-value : Maybe (StoredValue FS) → LocState FS →
                                  AllocState {FS} → LocState FS × AllocState {FS}
  -- D528: the load of `s-word (p-slot k)` into Input1 (`load-src`), paired.
  exec-restore-input-with-value mv s alloc = exec-load-with-value Input1 mv s , alloc

  -- Lemmas for load-from-slot helper
  exec-load-from-slot-just : ∀ v s alloc →
    exec-load-from-slot-with-value (just v) s alloc ≡
    (record s { regs = writeReg (regs s) Output v } , alloc)
  exec-load-from-slot-just _ _ _ = refl

  exec-load-from-slot-nothing : ∀ s alloc →
    exec-load-from-slot-with-value nothing s alloc ≡
    (record s { halted = true ; faulted = true } , alloc)
  exec-load-from-slot-nothing _ _ = refl

  -- Lemmas for restore-input helper
  exec-restore-input-just : ∀ v s alloc →
    exec-restore-input-with-value (just v) s alloc ≡
    (record s { regs = writeReg (regs s) Input1 v } , alloc)
  exec-restore-input-just _ _ _ = refl

  exec-restore-input-nothing : ∀ s alloc →
    exec-restore-input-with-value nothing s alloc ≡
    (record s { halted = true ; faulted = true } , alloc)
  exec-restore-input-nothing _ _ = refl

  ------------------------------------------------------------------------
  -- Plan 0.25 — SigOp dispatch via EffectClass.
  --
  -- The abstract semantics of `instr-sigop si` is now derived from
  -- `effect si : EffectClass` rather than per-SigOp postulates:
  --
  --   - `Halts` → halted := true; output := unit-storedvalue
  --   - `Emits` → halted := false; output := unit-storedvalue
  --   - `Pure`  → halted := false; output := pure-sigop-output si s
  --
  -- The `exec-sigop-halts` postulate is GONE: halting is now a
  -- definitional consequence of the effect class. The output of
  -- `Halts`/`Emits` is unit-shaped (their `R ≡ Unit` coherence law
  -- means the value in Output is observably irrelevant), so the
  -- old `exec-sigop-output` postulate is GONE for those classes too.
  --
  -- The remaining `pure-sigop-output` postulate covers only `Pure`
  -- SigOps. It is the per-name discharge target (e.g. for
  -- `arith.block.<digest>` SigOps whose machine output is
  -- `SV-Lit fits-int (semM si <input>)`). Pure outputs are
  -- type-dependent (Int wraps as SV-Lit; Sums require allocation)
  -- so a generic `wrap : M.⟦B⟧ → StoredValue` does not exist at
  -- this layer — per-name discharge stays. The trusted base is now
  -- *classified* (Pure-only) rather than blanket (every SigOp).
  --
  -- The relaxed CCC discipline contract continues to hold
  -- *definitionally* for `instr-sigop si`: frame, alloc, memory,
  -- Input1 register are unchanged.
  ------------------------------------------------------------------------

  -- | A "unit-shaped" StoredValue for Halts/Emits SigOps whose
  -- `R ≡ Unit`. The concrete bytes don't matter (the consumer never
  -- inspects Output for Unit-typed values); we pick `SV-Lit fits-int 0`
  -- as a canonical sentinel.
  unit-storedvalue : StoredValue FS
  unit-storedvalue = SV-Lit fits-int 0

  -- Plan 0.54 Phase B rung A (A4): the type-directed VALUE READER — the inverse
  -- of how `ValidAtWF` stores a value. `readTyped A loc s` materialises the
  -- `⟦ A ⟧` a representation at `loc` denotes (Int/Float from the `SV-Lit`, a
  -- product from the two `SV-Ptr` slots recursively, Unit trivially). This is
  -- what lets `pure-sigop-output` COMPUTE a Pure SigOp's real `semM` result
  -- instead of a sentinel. Non-arith shapes → `nothing`; arith inputs are tuples
  -- of Unit/Int (`Arith.SigOp.Block.shape-as-type`), the covered cases.
  combine-typed : ∀ {A B : Type} → Maybe ⟦ A ⟧ → Maybe ⟦ B ⟧ → Maybe ⟦ A * B ⟧
  combine-typed (just a) (just b) = just (a , b)
  {-# CATCHALL #-}
  combine-typed _        _        = nothing

  -- Aux-style (Maybe-argument) helpers so the adequacy proof
  -- (`ReadTypedAdequate`) can `rewrite` the `readLoc` results — a `with` on the
  -- abstract `readLoc s loc` would not reduce under the proof's rewrites.
  readTyped-int : Maybe (StoredValue FS) → Maybe ⟦ Int {0} ⟧
  readTyped-int (just (SV-Lit fits-int v))   = just v
  readTyped-int (just (SV-Lit fits-float _)) = nothing
  readTyped-int (just (SV-Ptr _))            = nothing
  readTyped-int (just (SV-Tag _))            = nothing
  readTyped-int (just (SV-Code _))           = nothing
  readTyped-int nothing                      = nothing

  readTyped-float : Maybe (StoredValue FS) → Maybe ⟦ Float {0} ⟧
  readTyped-float (just (SV-Lit fits-float v)) = just v
  readTyped-float (just (SV-Lit fits-int _))   = nothing
  readTyped-float (just (SV-Ptr _))            = nothing
  readTyped-float (just (SV-Tag _))            = nothing
  readTyped-float (just (SV-Code _))           = nothing
  readTyped-float nothing                      = nothing

  -- D187: A PAIR CELL IS A POINTER **OR** THE COMPONENT ITSELF. The emitter
  -- does not box: every compound build copies whatever the source cell held,
  -- so a component that arrived as a register literal lands in the cell as
  -- itself (`SV-Lit`). Following a pointer unconditionally made `readTyped`
  -- return `nothing` for exactly those pairs — which the old pointer-only
  -- `valid-pair-wf` hid, because no witness could describe them.
  --
  -- `readCell` is the one dispatch: a pointer is followed, a literal is read
  -- where it lies (that is `readReg-typed`'s job, and it already exists for
  -- the register-resident case — same three shapes, same answers).
  -- ENUMERATED, not a catch-all: under `--exact-split` a catch-all over
  -- `StoredValue` is not preserved as a definitional equality, and the
  -- adequacy proof's inline case reduces through exactly this dispatch.
  readTyped-cell : ∀ {A : Type} → (ValueLocation FS → Maybe ⟦ A ⟧)
                 → (StoredValue FS → Maybe ⟦ A ⟧)
                 → Maybe (StoredValue FS) → Maybe ⟦ A ⟧
  readTyped-cell rA rr (just (SV-Ptr l))   = rA l
  readTyped-cell rA rr (just (SV-Tag t))   = rr (SV-Tag t)
  readTyped-cell rA rr (just (SV-Lit f v)) = rr (SV-Lit f v)
  readTyped-cell rA rr (just (SV-Code lb)) = rr (SV-Code lb)
  readTyped-cell rA rr nothing             = nothing

  readTyped-pair : ∀ {A B : Type}
                 → (ValueLocation FS → Maybe ⟦ A ⟧) → (ValueLocation FS → Maybe ⟦ B ⟧)
                 → (StoredValue FS → Maybe ⟦ A ⟧) → (StoredValue FS → Maybe ⟦ B ⟧)
                 → Maybe (StoredValue FS) → Maybe (StoredValue FS) → Maybe ⟦ A * B ⟧
  readTyped-pair rA rB rrA rrB mf ms =
    combine-typed (readTyped-cell rA rrA mf) (readTyped-cell rB rrB ms)

  -- Read a register-resident value of type `A` straight out of a register cell
  -- (the input-side dual of `readTyped`, which follows a pointer into memory).
  readReg-typed : (A : Type) → StoredValue FS → Maybe ⟦ A ⟧
  -- D074: a unit value is materialisable from ANY register content (mirrors
  -- `readTyped Unit`) — unit has no representation, so a unit input imposes
  -- no residence discipline on `Input1`.
  readReg-typed Unit _                  = just tt
  readReg-typed Int (SV-Lit fits-int v) = just v
  readReg-typed Float (SV-Lit fits-float v) = just v
  {-# CATCHALL #-}
  readReg-typed _   _                   = nothing

  -- Plan 0.105 §g: A SUM is its tag cell (`SV-Tag 0`/`SV-Tag 1`) and its
  -- payload cell, which — like a pair's — is a pointer or the payload itself
  -- (`valid-inl-wf` / `valid-inl-reg-wf`). Read the tag, then the cell.
  readTyped-sum : ∀ {A B : Type}
                → (Maybe (StoredValue FS) → Maybe ⟦ A ⟧) → (Maybe (StoredValue FS) → Maybe ⟦ B ⟧)
                → Maybe (StoredValue FS) → Maybe (StoredValue FS) → Maybe ⟦ A Ty.+ B ⟧
  readTyped-sum cA cB (just (SV-Tag zero))          mp = Data.Maybe.map inj₁ (cA mp)
  readTyped-sum cA cB (just (SV-Tag (suc zero)))    mp = Data.Maybe.map inj₂ (cB mp)
  readTyped-sum cA cB (just (SV-Tag (suc (suc _)))) mp = nothing
  readTyped-sum cA cB (just (SV-Ptr _))             mp = nothing
  readTyped-sum cA cB (just (SV-Lit _ _))           mp = nothing
  readTyped-sum cA cB (just (SV-Code _))            mp = nothing
  readTyped-sum cA cB nothing                       mp = nothing

  -- plan 0.123 B.4 α (D381): a base value's size in words — Unit 0, a scalar
  -- 1, a product the sum, a sum a tag and the larger payload (`Spec.ABI.words`).
  tsize : Type → ℕ
  tsize Unit       = 0
  tsize Ty.Void    = 0
  tsize Int        = 1
  tsize Float      = 1
  tsize (A * B)    = tsize A + tsize B
  tsize (A Ty.+ B) = suc (tsize A ℕ.⊔ tsize B)
  {-# CATCHALL #-}
  tsize _          = 1

  -- plan 0.123 B.4 α: THE FLAT READER. A base value is its words in place (D381):
  -- a product's second component after the first's words, a sum's payload
  -- after its tag (a scalar payload is its word there, Unit none). No pointer
  -- is followed: a base value holds none.
  readTyped : (A : Type) → ValueLocation FS → LocState FS → Maybe ⟦ A ⟧
  readTyped Unit    loc s = just tt
  readTyped Int     loc s = readTyped-int (readLoc s loc)
  readTyped (A * B) loc s =
    combine-typed (readTyped A loc s) (readTyped B (offsetLoc loc (tsize A)) s)
  readTyped Float   loc s = readTyped-float (readLoc s loc)
  readTyped (A Ty.+ B) loc s =
    readTyped-sum (λ _ → readTyped A (sucLoc loc) s) (λ _ → readTyped B (sucLoc loc) s)
      (readLoc s loc) (readLoc s (sucLoc loc))
  {-# CATCHALL #-}
  readTyped _       loc s = nothing

  -- D451: THE FLAT WRITER, `readTyped`'s mirror. A base value written in place,
  -- its words from the address up: a product's second component after the
  -- first's words, a sum's tag then its payload, then its padding to the larger
  -- alternative (`Spec.ABI`: any words; zero words here, so every word of the
  -- value is written, as the image's own sums are).
  zero-word : StoredValue FS
  zero-word = SV-Lit fits-int 0

  writeZeros : ℕ → ValueLocation FS → LocState FS → LocState FS
  writeZeros zero    loc s = s
  writeZeros (suc n) loc s = writeZeros n (sucLoc loc) (writeLoc s loc zero-word)

  writeTyped : (A : Type) → ⟦ A ⟧ → ValueLocation FS → LocState FS → LocState FS
  writeTyped Unit       _        loc s = s
  writeTyped Int        v        loc s = writeLoc s loc (SV-Lit fits-int v)
  writeTyped Float      v        loc s = writeLoc s loc (SV-Lit fits-float v)
  writeTyped (A * B)    (a , b)  loc s = writeTyped B b (offsetLoc loc (tsize A)) (writeTyped A a loc s)
  writeTyped (A Ty.+ B) (inj₁ a) loc s =
    writeZeros ((tsize A ℕ.⊔ tsize B) ℕ.∸ tsize A) (offsetLoc loc (suc (tsize A)))
      (writeTyped A a (sucLoc loc) (writeLoc s loc (SV-Tag 0)))
  writeTyped (A Ty.+ B) (inj₂ b) loc s =
    writeZeros ((tsize A ℕ.⊔ tsize B) ℕ.∸ tsize B) (offsetLoc loc (suc (tsize B)))
      (writeTyped B b (sucLoc loc) (writeLoc s loc (SV-Tag 1)))
  {-# CATCHALL #-}
  writeTyped _          _        loc s = s

  -- the words `writeTyped` writes: literals and tags, never a pointer
  data PlainWord : StoredValue FS → Set where
    pw-lit : ∀ {A} {p : FitsInReg A} {v} → PlainWord (SV-Lit p v)
    pw-tag : ∀ {n} → PlainWord (SV-Tag n)

  -- what writing a plain word keeps, writing zero words keeps…
  zeros-keeps : (P : LocState FS → Set)
              → (∀ s loc w → PlainWord w → P s → P (writeLoc s loc w))
              → ∀ n loc s → P s → P (writeZeros n loc s)
  zeros-keeps P k zero    loc s p = p
  zeros-keeps P k (suc n) loc s p = zeros-keeps P k n (sucLoc loc) _ (k s loc _ pw-lit p)

  -- …and writing a value in place
  writeTyped-keeps : (P : LocState FS → Set)
                   → (∀ s loc w → PlainWord w → P s → P (writeLoc s loc w))
                   → ∀ (A : Type) v loc s → P s → P (writeTyped A v loc s)
  writeTyped-keeps P k Unit       v        loc s p = p
  writeTyped-keeps P k Int        v        loc s p = k s loc _ pw-lit p
  writeTyped-keeps P k Float      v        loc s p = k s loc _ pw-lit p
  writeTyped-keeps P k (A * B)    (a , b)  loc s p =
    writeTyped-keeps P k B b (offsetLoc loc (tsize A)) _ (writeTyped-keeps P k A a loc s p)
  writeTyped-keeps P k (A Ty.+ B) (inj₁ a) loc s p =
    zeros-keeps P k ((tsize A ℕ.⊔ tsize B) ℕ.∸ tsize A) (offsetLoc loc (suc (tsize A)))
      (writeTyped A a (sucLoc loc) (writeLoc s loc (SV-Tag 0))) (writeTyped-keeps P k A a (sucLoc loc) _ (k s loc _ pw-tag p))
  writeTyped-keeps P k (A Ty.+ B) (inj₂ b) loc s p =
    zeros-keeps P k ((tsize A ℕ.⊔ tsize B) ℕ.∸ tsize B) (offsetLoc loc (suc (tsize B)))
      (writeTyped B b (sucLoc loc) (writeLoc s loc (SV-Tag 1))) (writeTyped-keeps P k B b (sucLoc loc) _ (k s loc _ pw-tag p))
  writeTyped-keeps P k (Ty.var _) v        loc s p = p
  writeTyped-keeps P k Ty.Void    v        loc s p = p
  writeTyped-keeps P k (_ Ty.⇒[ _ ] _) v   loc s p = p
  writeTyped-keeps P k (Ty.μ _)   v        loc s p = p
  writeTyped-keeps P k (Ty.ν _ _) v        loc s p = p

  -- Plan 0.26 — `pure-sigop-output` discharged via `FitsInReg`.
  --
  -- For codomains satisfying `FitsInReg` (i.e. `Int`, `Float`), the
  -- abstract `ValidAtWF` is location-only (see `valid-primitive-wf`
  -- in `ClosureWellFormed`), so the content of `Output` is irrelevant
  -- at this layer — we return `unit-storedvalue` as a canonical
  -- sentinel. The per-arch concrete machine's actual primitive value
  -- is established by the Simulation lemma. For non-FitsInReg
  -- codomains the answer is in memory (D451, below).
  -- D451: a SigOp whose codomain is not a register value (a product, a sum,
  -- Unit) answers IN PLACE: it writes the answer's words at the address
  -- `Output` holds (`sigop-store`, the caller's buffer of `Spec.ABI.answer`),
  -- and `Output` keeps that address (was a postulate, D061).
  structured-pure-sigop-output : ∀ {A B} → SigOpInfo A B → LocState FS →
                                 StoredValue FS
  structured-pure-sigop-output si s = readReg (regs s) Output

  -- THE ARGUMENT, READ FROM MEMORY (plan 0.105 §g). A scalar argument sits in
  -- `Input1` itself; a compound one is a pointer, read back through `readTyped`
  -- (whose adequacy is `ReadTypedAdequate`). What cannot be read decodes to
  -- `nothing`. (Replaces D114's `decode-unread : Base ∅ₖ A → StoredValue →
  -- ⟦ A ⟧`, which gave `⊥` at `b-Void` once an interpretation was
  -- inhabited, and decoded a boxed value from the pointer alone.)
  decode-at : ∀ {A} → Base ∅ₖ A → StoredValue FS → LocState FS → Maybe ⟦ A ⟧
  -- D398: a SCALAR argument is its register (D389: a scalar has no memory
  -- residence), so a pointer at a scalar base does not decode — the step
  -- faults (D392), as the block's code, which takes the register itself as
  -- the value (D396), would compute from an address.
  decode-at b-Unit  _                      _ = just tt
  decode-at b-Int   (SV-Lit fits-int   v)  _ = just v
  decode-at b-Float (SV-Lit fits-float v)  _ = just v
  decode-at {A} (b-* _ _) (SV-Ptr loc)    s = readTyped A loc s
  decode-at {A} (b-+ _ _) (SV-Ptr loc)    s = readTyped A loc s
  {-# CATCHALL #-}
  decode-at _          _                      _ = nothing

  -- The events a SigOp invocation is: its call, at the argument decoded from
  -- `Input1`. An argument the machine cannot read logs nothing.
  -- (Aux-style, not `with`: the decoded argument stays a real argument, so a
  -- consumer's `rewrite` of it reduces the events.)
  events-at-arg : ∀ {A B} → SigOpInfo A B → Maybe ⟦ A ⟧ → List SigOpEvent
  events-at-arg {A} si (just a) = mk-event (name si) A (baseA si) a ∷ []
  events-at-arg     si nothing  = []

  machine-events : ∀ {A B} → SigOpInfo A B → LocState FS → List SigOpEvent
  machine-events si s = events-at-arg si (decode-at (baseA si) (readReg (regs s) Input1) s)

  -- An ANSWERING SigOp's result (plan 0.105): the interpretation's answer to
  -- this call, given the calls before it (the log), at the argument the event
  -- records. A register value when the codomain fits one; a compound answer
  -- would be written to memory, which this layer does not model yet, so it
  -- takes the sentinel (as an unreadable argument does).
  -- Plan 0.105 (D257 amendment 2): read through the membership DECISION, as
  -- `run` does; a call outside the interpretation's signatures takes the
  -- sentinel (unreachable for a program linked against them).
  call-sigop-ans-at : ∀ {A B} (si : SigOpInfo A B) → LocState FS → FitsInReg B
                    → callKey (callOp (name si) A (baseA si) B) ∈ calls (fs-interp FS)
                    → Maybe ⟦ A ⟧ → StoredValue FS
  -- D397: the answer is read at the target
  call-sigop-ans-at {A} {B} si s fitB p (just a) =
    SV-Lit fitB (atTarget (fs-numerics FS) B (answer (fs-interp FS) (ev-log s) (callOp (name si) A (baseA si) B) p a))
  call-sigop-ans-at si s fitB p nothing = unit-storedvalue

  call-sigop-ans : ∀ {A B} (si : SigOpInfo A B) → LocState FS → FitsInReg B
                 → Dec (callKey (callOp (name si) A (baseA si) B) ∈ calls (fs-interp FS)) → StoredValue FS
  call-sigop-ans si s fitB (yes p) =
    call-sigop-ans-at si s fitB p (decode-at (baseA si) (readReg (regs s) Input1) s)
  call-sigop-ans si s fitB (no _) = unit-storedvalue

  -- Is the call one of the interpretation's declared answering SigOps?
  call-sigop-dec : ∀ {A B} (si : SigOpInfo A B) → Dec (callKey (callOp (name si) A (baseA si) B) ∈ calls (fs-interp FS))
  call-sigop-dec {A} {B} si = callKey (callOp (name si) A (baseA si) B) ∈K? calls (fs-interp FS)

  call-sigop-val : ∀ {A B} → SigOpInfo A B → LocState FS → Maybe (FitsInReg B) → StoredValue FS
  call-sigop-val si s (just fitB) = call-sigop-ans si s fitB (call-sigop-dec si)
  -- D451: a structured answer is in memory; `Output` keeps the buffer's address
  call-sigop-val si s nothing = readReg (regs s) Output

  call-sigop-output : ∀ {A B} → SigOpInfo A B → LocState FS → StoredValue FS
  call-sigop-output {B = B} si s = call-sigop-val si s (fits-in-reg? B)

  pure-sigop-output : ∀ {A B} → SigOpInfo A B → LocState FS →
                      StoredValue FS
  -- Plan 0.54 rung A (A4): compute the REAL output. For a fits-in-reg codomain,
  -- read the SigOp's input `⟦ A ⟧` off `Input1`'s pointee (`readTyped`) and apply
  -- `semM` — the flat machine now computes the arith value (was `unit-storedvalue`
  -- sentinel). If the input can't be read (register-resident scalar / unstaged),
  -- fall back to the sentinel (kept total; that path is a later refinement).
  -- Aux-style (explicit `Maybe` arguments), NOT `with`: a `with`-application is
  -- OPAQUE — its scrutinees are not subterms of the goal, so downstream proofs
  -- cannot `rewrite` them (this blocked the `pure-sigop-value-correct`
  -- discharge). With the dispatches as real arguments the caller's `rewrite`s
  -- (fits-in-reg? / Input1 pointer / readTyped-adequate) all reduce the term.
  pure-sigop-out-val : ∀ {A B} → SigOpInfo A B → FitsInReg B → Maybe ⟦ A ⟧
                     → StoredValue FS
  -- Plan 0.74 J5: the SigOp's semantics is target-relative now, and the
  -- machine's target is `fs-numerics FS`. That this is the SAME `TargetNum`
  -- the spec uses (`arch-numerics arch`) is the standing `fmt-agree` premise —
  -- the one remaining width channel, and what item 5 of J6 removes.
  -- plan 0.98: `semM` lands in `Res` — a HALTING SigOp has no result. The
  -- Output register is still written (the ABI says so), but what it holds is
  -- unconstrained, so the stopped row takes the same sentinel the unreadable
  -- row does. Named helper rather than a `with`, per the note above: the
  -- `Res` must stay a real argument so downstream `rewrite`s reduce it.
  res-sv : ∀ {B} → FitsInReg B → Res ⟦ B ⟧ → StoredValue FS
  res-sv fitB (returns v) = SV-Lit fitB v
  res-sv _     stopped    = unit-storedvalue

  pure-sigop-out-val si fitB (just a) = res-sv fitB (semM (fs-ffi FS) si (fs-numerics FS) a)
  pure-sigop-out-val si fitB nothing  = unit-storedvalue

  pure-sigop-out-aux : ∀ {A B} → SigOpInfo A B → LocState FS
                     → Maybe (FitsInReg B) → Maybe (ValueLocation FS)
                     → StoredValue FS
  pure-sigop-out-aux {A} si s (just fitB) (just in-loc) =
    pure-sigop-out-val si fitB (readTyped A in-loc s)
  -- Plan 0.54 rung A: REGISTER-RESIDENT INPUT. `Input1` is not a pointer, so it
  -- holds the value itself (`SV-Lit`) — the input-side mirror of `at-reg`. Read
  -- it straight out of the register instead of falling back to the sentinel.
  -- Forced top-down by `comp-step`: after a primitive-returning `f`,
  -- `mov-to-input` leaves `Input1` holding an `SV-Lit`, so `g` must be able to
  -- consume it. (Values travel in registers; memory is the spill path.)
  pure-sigop-out-aux {A} si s (just fitB) nothing =
    pure-sigop-out-val si fitB (readReg-typed A (readReg (regs s) Input1))
  pure-sigop-out-aux si s nothing     _       = structured-pure-sigop-output si s

  pure-sigop-output {A} {B} si s =
    pure-sigop-out-aux si s (fits-in-reg? B) (sv-as-loc (readReg (regs s) Input1))

  -- | Shape-direct output dispatch. Pattern-matches on EffectShape
  -- directly, so `with effect si` in downstream proofs reduces the
  -- goal cleanly (no with-abstraction nesting that would block
  -- `pure-sigop-output`'s definitional reductions). Wrapper below.
  exec-sigop-output-of : ∀ {A B} → EffectShape B → SigOpInfo A B →
                         LocState FS → StoredValue FS
  exec-sigop-output-of Pure      si s = pure-sigop-output si s
  exec-sigop-output-of (Emits _) _  _ = unit-storedvalue
  exec-sigop-output-of (Halts _) _  _ = unit-storedvalue
  exec-sigop-output-of Answers   si s = call-sigop-output si s

  -- | The SigOp events a step makes: none for a pure SigOp, its invocation
  -- otherwise. Shape-direct, as the output dispatch is.
  sigop-events-of : ∀ {A B} → EffectShape B → SigOpInfo A B → LocState FS → List SigOpEvent
  sigop-events-of Pure      _  _ = []
  sigop-events-of (Emits _) si s = machine-events si s
  sigop-events-of (Halts _) si s = machine-events si s
  sigop-events-of Answers   si s = machine-events si s

  sigop-events : ∀ {A B} → SigOpInfo A B → LocState FS → List SigOpEvent
  sigop-events si s = sigop-events-of (effect si) si s

  -- | Dispatch-derived output (wrapper that unfolds to the
  -- shape-direct helper).
  exec-sigop-output : ∀ {A B} → SigOpInfo A B → LocState FS →
                      StoredValue FS
  exec-sigop-output si s = exec-sigop-output-of (effect si) si s

  -- | Shape-direct halt-flag dispatch.
  -- D392: a PURE SigOp whose argument does not decode FAULTS (as D385's
  -- `store-at` outside its block): it has no meaning there, and a fault is what
  -- lets a run's not faulting say that the argument decoded (a site fact, as
  -- `load-at`'s). Aux-style (an explicit `Maybe`), so a consumer's `rewrite` of
  -- the decode reduces it.
  unread? : ∀ {X : Set} → Maybe X → Bool
  unread? (just _) = false
  unread? nothing  = true

  exec-sigop-faults-of : ∀ {A B} → EffectShape B → SigOpInfo A B →
                         LocState FS → Bool
  -- D470 (3c3b): every effect faults on an argument that does not decode (as D392's pure one)
  exec-sigop-faults-of Pure      si s = unread? (decode-at (baseA si) (readReg (regs s) Input1) s)
  exec-sigop-faults-of (Halts _) si s = unread? (decode-at (baseA si) (readReg (regs s) Input1) s)
  exec-sigop-faults-of (Emits _) si s = unread? (decode-at (baseA si) (readReg (regs s) Input1) s)
  exec-sigop-faults-of Answers   si s = unread? (decode-at (baseA si) (readReg (regs s) Input1) s)

  exec-sigop-faults : ∀ {A B} → SigOpInfo A B → LocState FS → Bool
  exec-sigop-faults si s = exec-sigop-faults-of (effect si) si s

  exec-sigop-halts-of : ∀ {A B} → EffectShape B → SigOpInfo A B →
                        LocState FS → Bool
  exec-sigop-halts-of (Halts _) _  _ = true
  exec-sigop-halts-of Pure      si s = exec-sigop-faults-of Pure si s
  exec-sigop-halts-of (Emits e) si s = exec-sigop-faults-of (Emits e) si s
  exec-sigop-halts-of Answers   si s = exec-sigop-faults-of Answers si s

  -- | Dispatch-derived halt-flag (wrapper).
  exec-sigop-halts : ∀ {A B} → SigOpInfo A B → LocState FS → Bool
  exec-sigop-halts si s = exec-sigop-halts-of (effect si) si s

  -- | D451: A STRUCTURED ANSWER IS WRITTEN IN PLACE. The answer's value: a
  -- pure SigOp's semantics or the interpretation's answer, at the argument
  -- decoded from `Input1` (as the events); none when it halts, emits, or the
  -- argument does not decode. Aux-style, so a consumer's `rewrite` reduces it.
  res-just : ∀ {X : Set} → Res X → Maybe X
  res-just (returns v) = just v
  res-just stopped     = nothing

  call-ans-at : ∀ {A B} (si : SigOpInfo A B) → LocState FS
              → Dec (callKey (callOp (name si) A (baseA si) B) ∈ calls (fs-interp FS))
              → Maybe ⟦ A ⟧ → Maybe ⟦ B ⟧
  call-ans-at {A} {B} si s (yes p) (just a) =
    just (atTarget (fs-numerics FS) B (answer (fs-interp FS) (ev-log s) (callOp (name si) A (baseA si) B) p a))
  call-ans-at si s (yes p) nothing = nothing
  call-ans-at si s (no _)  _       = nothing

  pure-ans-at : ∀ {A B} → SigOpInfo A B → Maybe ⟦ A ⟧ → Maybe ⟦ B ⟧
  pure-ans-at si (just a) = res-just (semM (fs-ffi FS) si (fs-numerics FS) a)
  pure-ans-at si nothing  = nothing

  sigop-answer-of : ∀ {A B} → EffectShape B → SigOpInfo A B → LocState FS → Maybe ⟦ B ⟧
  sigop-answer-of Pure      si s = pure-ans-at si (decode-at (baseA si) (readReg (regs s) Input1) s)
  sigop-answer-of Answers   si s = call-ans-at si s (call-sigop-dec si) (decode-at (baseA si) (readReg (regs s) Input1) s)
  sigop-answer-of (Emits _) _  _ = nothing
  sigop-answer-of (Halts _) _  _ = nothing

  sigop-answer : ∀ {A B} → SigOpInfo A B → LocState FS → Maybe ⟦ B ⟧
  sigop-answer si s = sigop-answer-of (effect si) si s

  -- the store: none for an answer not in memory (`Output` holds it, or it has
  -- no words); otherwise its words at the address in `Output`, when there is both
  sigop-store-at : ∀ {B} → Bool → Maybe (ValueLocation FS) → Maybe ⟦ B ⟧
                 → LocState FS → LocState FS
  sigop-store-at         false _          _        s = s
  sigop-store-at {B = B} true  (just loc) (just v) s = writeTyped B v loc s
  sigop-store-at         true  (just loc) nothing  s = s
  sigop-store-at         true  nothing    _        s = s

  -- D454 (d): the words a SigOp reaches through a pointer register — its
  -- argument (D447: a compound one by address, `decode-at`) and its answer's
  -- buffer (D451, `sigop-store`) — are inside a live frame's window when they
  -- are on the stack (`range-ok`); else the step faults, as `load-at` does.
  -- (the argument's words reached through `Input1`: a compound's, `decode-at`'s
  -- pointer cases; a scalar is its register, D398)
  arg-words : ∀ {A} → Base ∅ₖ A → ℕ
  arg-words {A} (b-* _ _) = tsize A
  arg-words {A} (b-+ _ _) = tsize A
  {-# CATCHALL #-}
  arg-words _             = 0

  ans-words : Type → ℕ
  ans-words B = if in-memory? B then tsize B else 0

  -- D752: a returning sigop whose answer is in memory (`Output` its destination) and
  -- missing (`sigop-answer … ≡ nothing`: the pure semantics stops, or the interpretation
  -- has no call) FAULTS, as D392's undecoded argument does: the store would write nothing
  -- and leave the buffer's old words. Aux-style, its clauses `sigop-store-at`'s.
  ans-had : ∀ {B : Type} → Bool → Maybe (ValueLocation FS) → Maybe ⟦ B ⟧ → Bool
  ans-had false _        _        = true
  ans-had true  (just _) (just _) = true
  ans-had true  (just _) nothing  = false
  ans-had true  nothing  _        = true

  -- an answer not in memory is never missing
  ans-had-reg : ∀ {B : Type} (mf : Bool) ml (ma : Maybe ⟦ B ⟧) → mf ≡ false → ans-had {B} mf ml ma ≡ true
  ans-had-reg false _ _ _ = refl

  -- an answer that exists is not missing
  ans-had-just : ∀ {B : Type} (mf : Bool) ml (v : ⟦ B ⟧) → ans-had {B} mf ml (just v) ≡ true
  ans-had-just false _        _ = refl
  ans-had-just true  (just _) _ = refl
  ans-had-just true  nothing  _ = refl

  -- D770 (plan 0.111 S3a): the registers it reads were written (D642's check):
  -- the argument's, and the destination's when the answer is in memory
  sigop-regs-ok : Type → LocState FS → Bool
  sigop-regs-ok B s = reg-ok (regs s) Input1 ∧ (not (in-memory? B) ∨ reg-ok (regs s) Output)

  -- ★ the gate: the argument's window, the answer's buffer (after the argument), and (D752) the answer there
  sigop-gate : ∀ {A B} → AllocState {FS} → SigOpInfo A B → LocState FS → Bool
  sigop-gate {A} {B} al si s =
    sigop-regs-ok B s ∧
    (range-ok (live-frames al) (arg-words (baseA si)) (readReg (regs s) Input1)
     ∧ (ans-ok (live-frames al) (ans-words B) (readReg (regs s) Output)
        ∧ (not (in-memory? B) ∨ after-arg (arg-words (baseA si)) (readReg (regs s) Input1) (readReg (regs s) Output))
        ∧ ans-had {B} (in-memory? B) (sv-as-loc (readReg (regs s) Output)) (sigop-answer si s)))

  sigop-store : ∀ {A B} → SigOpInfo A B → LocState FS → LocState FS
  sigop-store {B = B} si s =
    sigop-store-at (in-memory? B) (sv-as-loc (readReg (regs s) Output)) (sigop-answer si s) s

  sigop-store-keeps : (P : LocState FS → Set)
                    → (∀ s loc w → PlainWord w → P s → P (writeLoc s loc w))
                    → ∀ {A B} (si : SigOpInfo A B) s → P s → P (sigop-store si s)
  sigop-store-keeps P k {B = B} si s p = go (in-memory? B) (sv-as-loc (readReg (regs s) Output)) (sigop-answer si s)
    where go : ∀ (mf : Bool) ml (ma : Maybe ⟦ B ⟧) → P (sigop-store-at {B = B} mf ml ma s)
          go false _          _        = p
          go true  (just loc) (just v) = writeTyped-keeps P k B v loc s p
          go true  (just loc) nothing  = p
          go true  nothing    _        = p

  -- a sigop whose answer is not in memory writes none
  sigop-store-id : ∀ {A B} (si : SigOpInfo A B) s → in-memory? B ≡ false → sigop-store si s ≡ s
  sigop-store-id {B = B} si s e = go (in-memory? B) e
    where go : ∀ b → b ≡ false → sigop-store-at {B = B} b (sv-as-loc (readReg (regs s) Output)) (sigop-answer si s) s ≡ s
          go false _ = refl
          go true  ()

  -- Plan 0.13.2: `encode-const` and `encode-code-addr` deleted —
  -- their roles are now real `StoredValue` constructors.
  -- `instr-load-const fits-int n` writes `SV-Int n` to Output;
  -- `instr-load-code-addr n` writes `SV-Code n`. Two trusted-base
  -- axioms removed.

  ------------------------------------------------------------------------
  -- Main exec-abstract definition
  ------------------------------------------------------------------------


  -- | MATERIALISE a literal: turn its source payload into the target's
  -- representation (plan 0.73, D113).
  --
  -- An `Int` literal is already the machine value — the residue carrier is
  -- width-free, so there is nothing to do. A `Float` literal is a dyadic, and
  -- becomes bits only once a FORMAT is known, which is why the machine carries
  -- the target's `float-format`. This is the one place source syntax turns
  -- into bits; everything downstream of it, `SV-Lit` included, is bits.
  lit-value : ∀ {A} (p : FitsInReg A) → LitPayload p → ⟦ A ⟧
  -- D115: at THIS target's width. `frame-word` is the machine word in BYTES,
  -- so `8 * frame-word FS` is the bit width — the machine already had the
  -- fact, which is why baking `Word64` anywhere was avoidable. `fromℤ` is
  -- two's complement (D054: `Int` is SIGNED), so `-5` becomes `2^w - 5`.
  lit-value fits-int   z = Word.Width.fromℤ (8 ℕ.* FrameSemantics.frame-word FS) z
  -- PLAN 0.74 K1: the machine rounds the DECIMAL at its own format. Same
  -- function the denotation calls, which is what keeps the correspondence
  -- `refl`-shaped and needs no rounding theorem.
  lit-value fits-float d = round (FrameSemantics.float-format FS) d

  -- | A free (D470): the block a heap pointer points at, its cells cleared and the
  -- block marked freed; anything else is left alone (the flat machine's gate faults it).
  -- (the case is inside the two fields it changes, so every other field of the
  -- state is the old one by `refl`)
  -- the block a value points at, if it is a heap pointer
  heapRefOf : StoredValue FS → Maybe ℕ
  heapRefOf (SV-Ptr (AtDynamic hl)) = just (HeapRef.ref-id (HeapLocation.heap-ref hl))
  {-# CATCHALL #-}
  heapRefOf _ = nothing

  freeAtMem : Maybe ℕ → HeapMem FS → HeapMem FS
  freeAtMem (just r) mem = clearBlock mem r
  freeAtMem nothing  mem = mem

  freeAtMark : Maybe ℕ → (ℕ → Bool) → ℕ → Bool
  freeAtMark (just r) fr r′ = (r′ ≡ᵇ r) ∨ fr r′
  freeAtMark nothing  fr r′ = fr r′

  freeMem : StoredValue FS → HeapMem FS → HeapMem FS
  freeMem v mem = freeAtMem (heapRefOf v) mem

  freeMark : StoredValue FS → (ℕ → Bool) → ℕ → Bool
  freeMark v fr = freeAtMark (heapRefOf v) fr

  -- what holds of an empty cell and of the old one holds of a cell after a free
  freeMem-keeps : ∀ (P : Maybe (StoredValue FS) → Set) v mem hl → P nothing → P (mem hl) → P (freeMem v mem hl)
  freeMem-keeps P v mem hl pn pm = at (heapRefOf v)
    where
      clear : ∀ {r r′ : ℕ} (d : Dec (r′ ≡ r)) → P (clearBlock-aux d (mem hl))
      clear (yes _) = pn
      clear (no _)  = pm
      at : ∀ m → P (freeAtMem m mem hl)
      at (just r) = clear (HeapRef.ref-id (HeapLocation.heap-ref hl) ≟ r)
      at nothing  = pm

  -- …so a cell that holds a word after a free held it before
  freeMem-just : ∀ v mem hl {w} → freeMem v mem hl ≡ just w → mem hl ≡ just w
  freeMem-just v mem hl {w} = freeMem-keeps (λ m → m ≡ just w → mem hl ≡ just w) v mem hl (λ ()) (λ e → e)

  private
    clear-no : ∀ {r r′ : ℕ} (d : Dec (r′ ≡ r)) (old : Maybe (StoredValue FS)) → ¬ (r′ ≡ r) → clearBlock-aux d old ≡ old
    clear-no (yes e) _ ne = ⊥-elim (ne e)
    clear-no (no _)  _ _  = refl

    ≡ᵇ-false : ∀ (a b : ℕ) → (a ≡ᵇ b) ≡ false → ¬ (a ≡ b)
    ≡ᵇ-false zero    zero    () _
    ≡ᵇ-false (suc a) (suc b) e  refl = ≡ᵇ-false a b e refl

    ∨-false : ∀ (a b : Bool) → (a ∨ b) ≡ false → a ≡ false
    ∨-false false _ _ = refl

  -- a free of block `r` leaves the cells of every other block alone
  freeMem-miss : ∀ mem (hl : HeapLocation) r hl′ → ¬ (HeapRef.ref-id (HeapLocation.heap-ref hl′) ≡ r)
               → HeapRef.ref-id (HeapLocation.heap-ref hl) ≡ r
               → freeMem (SV-Ptr (AtDynamic hl)) mem hl′ ≡ mem hl′
  freeMem-miss mem hl r hl′ ne refl = clear-no (HeapRef.ref-id (HeapLocation.heap-ref hl′) ≟ r) (mem hl′) ne

  -- …and a cell whose block the free did not mark is as it was
  freeMem-unmarked : ∀ v mem (fr : ℕ → Bool) (hl : HeapLocation)
                   → freeMark v fr (HeapRef.ref-id (HeapLocation.heap-ref hl)) ≡ false → freeMem v mem hl ≡ mem hl
  freeMem-unmarked v mem fr hl f = at (heapRefOf v) f
    where
      at : ∀ m → freeAtMark m fr (HeapRef.ref-id (HeapLocation.heap-ref hl)) ≡ false → freeAtMem m mem hl ≡ mem hl
      at (just r) e = clear-no (HeapRef.ref-id (HeapLocation.heap-ref hl) ≟ r) (mem hl)
                        (≡ᵇ-false (HeapRef.ref-id (HeapLocation.heap-ref hl)) r (∨-false _ _ e))
      at nothing  _ = refl

  -- a free marks only more blocks freed
  freeMark-mono : ∀ v (fr : ℕ → Bool) r → fr r ≡ true → freeMark v fr r ≡ true
  freeMark-mono v fr r e = at (heapRefOf v)
    where
      ∨-true : ∀ (a b : Bool) → b ≡ true → (a ∨ b) ≡ true
      ∨-true true  _ _ = refl
      ∨-true false _ e = e
      at : ∀ m → freeAtMark m fr r ≡ true
      at (just r′) = ∨-true (r ≡ᵇ r′) (fr r) e
      at nothing   = e

  freeBlock : StoredValue FS → LocState FS → AllocState {FS} → LocState FS × AllocState {FS}
  freeBlock v s alloc = record s { heapMem = freeMem v (heapMem s) } , record alloc { freed = freeMark v (freed alloc) }

  -- | D634: a chain freed, from `v`'s block along each block's word `free-link` to `l`'s block
  -- (inclusive); a walk off a heap pointer, or past its fuel `f`, faults. D641: each block it frees is
  -- gated as `instr-free-heap n`'s is (`baseOk`: the base of a live block of the size `n`), so the chain
  -- is that many frees, and a link into a block's middle, or to a block of another size, faults.
  baseAt : ℕ → StoredValue FS → (ℕ → ℕ) → (ℕ → Bool) → Bool
  baseAt n (SV-Ptr (AtDynamic hl)) bs fr =
    (heap-offset hl ≡ᵇ 0) ∧ (bs (ref-id (heap-ref hl)) ≡ᵇ n) ∧ (0 <ᵇ n) ∧ not (fr (ref-id (heap-ref hl)))
  {-# CATCHALL #-}
  baseAt n _ bs fr = false

  baseOk : ℕ → StoredValue FS → AllocState {FS} → Bool
  baseOk n v al = baseAt n v (block-size al) (freed al)

  -- the check reads the sizes and the marks alone
  baseOk-alloc : ∀ n v (a a′ : AllocState {FS}) → block-size a ≡ block-size a′ → freed a ≡ freed a′ → baseOk n v a ≡ baseOk n v a′
  baseOk-alloc n v a a′ bs fr = trans (cong (λ b → baseAt n v b (freed a)) bs) (cong (baseAt n v (block-size a′)) fr)

  sameBlock : Maybe ℕ → Maybe ℕ → Bool
  sameBlock (just a) (just b) = a ≡ᵇ b
  sameBlock (just a) nothing  = false
  sameBlock nothing  _        = false

  linkOf : StoredValue FS → LocState FS → Maybe (StoredValue FS)
  linkOf v s = linkAt (sv-as-loc v)
    where
      linkAt : Maybe (ValueLocation FS) → Maybe (StoredValue FS)
      linkAt (just loc) = readLoc s (offsetLoc loc free-link)
      linkAt nothing    = nothing

  chainFault : LocState FS → AllocState {FS} → LocState FS × AllocState {FS}
  chainFault s al = record s { halted = true ; faulted = true } , al

  chainFree : ℕ → ℕ → StoredValue FS → StoredValue FS → LocState FS → AllocState {FS} → LocState FS × AllocState {FS}
  chainStep : ℕ → ℕ → StoredValue FS → StoredValue FS → Bool → Bool → Maybe (StoredValue FS) → LocState FS → AllocState {FS}
            → LocState FS × AllocState {FS}
  chainOn : ℕ → ℕ → StoredValue FS → StoredValue FS → LocState FS × AllocState {FS} → LocState FS × AllocState {FS}
  chainFree n zero    v l s al = chainFault s al
  chainFree n (suc f) v l s al = chainStep n f v l (baseOk n v al) (sameBlock (heapRefOf v) (heapRefOf l)) (linkOf v s) s al
  chainStep n f v l false b     mn        s al = chainFault s al
  chainStep n f v l true  true  mn        s al = freeBlock v s al
  chainStep n f v l true  false (just nx) s al = chainOn n f nx l (freeBlock v s al)
  chainStep n f v l true  false nothing   s al = chainFault s al
  chainOn n f nx l (s′ , al′) = chainFree n f nx l s′ al′

  -- ★ D634: the chain free changes the allocator's marks alone (the frontier, the frames, the slots as
  -- they were): the one fact its consumers need of the allocator, for every field but `freed`
  chain-alloc : ∀ n f v l s al → Σ (ℕ → Bool) (λ m → proj₂ (chainFree n f v l s al) ≡ record al { freed = m })
  step-alloc  : ∀ n f v l g b mn s al → Σ (ℕ → Bool) (λ m → proj₂ (chainStep n f v l g b mn s al) ≡ record al { freed = m })
  chain-alloc n zero    v l s al = freed al , refl
  chain-alloc n (suc f) v l s al = step-alloc n f v l (baseOk n v al) (sameBlock (heapRefOf v) (heapRefOf l)) (linkOf v s) s al
  step-alloc n f v l false b     mn        s al = freed al , refl
  step-alloc n f v l true  true  mn        s al = freeMark v (freed al) , refl
  step-alloc n f v l true  false (just nx) s al =
    chain-alloc n f nx l (proj₁ (freeBlock v s al)) (proj₂ (freeBlock v s al))
  step-alloc n f v l true  false nothing   s al = freed al , refl

  -- ★ its induction: what a block's free and a fault keep, the chain keeps (each step is one of them)
  chain-ind : ∀ (P : LocState FS → AllocState {FS} → Set)
            → (∀ v s al → P s al → P (proj₁ (freeBlock v s al)) (proj₂ (freeBlock v s al)))
            → (∀ s al → P s al → P (record s { halted = true ; faulted = true }) al)
            → ∀ n f v l s al → P s al → P (proj₁ (chainFree n f v l s al)) (proj₂ (chainFree n f v l s al))
  step-ind  : ∀ (P : LocState FS → AllocState {FS} → Set)
            → (∀ v s al → P s al → P (proj₁ (freeBlock v s al)) (proj₂ (freeBlock v s al)))
            → (∀ s al → P s al → P (record s { halted = true ; faulted = true }) al)
            → ∀ n f v l g b mn s al → P s al → P (proj₁ (chainStep n f v l g b mn s al)) (proj₂ (chainStep n f v l g b mn s al))
  chain-ind P pf pt n zero    v l s al p = pt s al p
  chain-ind P pf pt n (suc f) v l s al p =
    step-ind P pf pt n f v l (baseOk n v al) (sameBlock (heapRefOf v) (heapRefOf l)) (linkOf v s) s al p
  step-ind P pf pt n f v l false b     mn        s al p = pt s al p
  step-ind P pf pt n f v l true  true  mn        s al p = pf v s al p
  step-ind P pf pt n f v l true  false (just nx) s al p =
    chain-ind P pf pt n f nx l (proj₁ (freeBlock v s al)) (proj₂ (freeBlock v s al)) (pf v s al p)
  step-ind P pf pt n f v l true  false nothing   s al p = pt s al p

  -- an allocator update that keeps the sizes and the marks, and commutes with marking
  record KeepsMarks (u : AllocState {FS} → AllocState {FS}) : Set where
    field
      km-upd  : ∀ a m → u (record a { freed = m }) ≡ record (u a) { freed = m }
      km-fr   : ∀ a → freed (u a) ≡ freed a
      km-size : ∀ a → block-size (u a) ≡ block-size a

  -- the marks after one free, through such an update
  km-free : ∀ {u} → KeepsMarks u → ∀ v s al → proj₂ (freeBlock v s (u al)) ≡ u (proj₂ (freeBlock v s al))
  km-free {u} k v s al =
    trans (cong (λ m → record (u al) { freed = freeMark v m }) (KeepsMarks.km-fr k al)) (sym (KeepsMarks.km-upd k al (freeMark v (freed al))))

  -- …and its state reads of the allocator only the sizes and the marks (the walk's fuel aside)
  chain-state : ∀ n f v l s (al : AllocState {FS}) {u} → KeepsMarks u
              → proj₁ (chainFree n f v l s (u al)) ≡ proj₁ (chainFree n f v l s al)
  step-state  : ∀ n f v l g b mn s (al : AllocState {FS}) {u} → KeepsMarks u
              → proj₁ (chainStep n f v l g b mn s (u al)) ≡ proj₁ (chainStep n f v l g b mn s al)
  chain-state n zero    v l s al k = refl
  chain-state n (suc f) v l s al {u} k =
    trans (cong (λ g → proj₁ (chainStep n f v l g (sameBlock (heapRefOf v) (heapRefOf l)) (linkOf v s) s (u al)))
                (baseOk-alloc n v (u al) al (KeepsMarks.km-size k al) (KeepsMarks.km-fr k al)))
          (step-state n f v l (baseOk n v al) (sameBlock (heapRefOf v) (heapRefOf l)) (linkOf v s) s al k)
  step-state n f v l false b     mn        s al k = refl
  step-state n f v l true  true  mn        s al k = refl
  step-state n f v l true  false (just nx) s al {u} k =
    trans (cong (λ a → proj₁ (chainFree n f nx l (proj₁ (freeBlock v s al)) a)) (km-free k v s al))
          (chain-state n f nx l (proj₁ (freeBlock v s al)) (proj₂ (freeBlock v s al)) k)
  step-state n f v l true  false nothing   s al k = refl

  -- …and what a heap write and a fault keep of the state, it keeps (the log, the flags: its steps are
  -- those two)
  chain-keeps : ∀ {X : Set} (F : LocState FS → X) → (∀ s m → F (record s { heapMem = m }) ≡ F s)
              → (∀ s → F (record s { halted = true ; faulted = true }) ≡ F s)
              → ∀ n f v l s (al : AllocState {FS}) → F (proj₁ (chainFree n f v l s al)) ≡ F s
  step-keeps  : ∀ {X : Set} (F : LocState FS → X) → (∀ s m → F (record s { heapMem = m }) ≡ F s)
              → (∀ s → F (record s { halted = true ; faulted = true }) ≡ F s)
              → ∀ n f v l g b mn s (al : AllocState {FS}) → F (proj₁ (chainStep n f v l g b mn s al)) ≡ F s
  chain-keeps F fh ff n zero    v l s al = ff s
  chain-keeps F fh ff n (suc f) v l s al =
    step-keeps F fh ff n f v l (baseOk n v al) (sameBlock (heapRefOf v) (heapRefOf l)) (linkOf v s) s al
  step-keeps F fh ff n f v l false b     mn        s al = ff s
  step-keeps F fh ff n f v l true  true  mn        s al = fh s (freeMem v (heapMem s))
  step-keeps F fh ff n f v l true  false (just nx) s al =
    trans (chain-keeps F fh ff n f nx l (proj₁ (freeBlock v s al)) (proj₂ (freeBlock v s al))) (fh s (freeMem v (heapMem s)))
  step-keeps F fh ff n f v l true  false nothing   s al = ff s

  -- …and a walk that does not halt has not faulted (its one fault halts)
  chain-flt : ∀ n f v l s (al : AllocState {FS}) → LocState.halted (proj₁ (chainFree n f v l s al)) ≡ false
            → LocState.faulted (proj₁ (chainFree n f v l s al)) ≡ LocState.faulted s
  step-flt  : ∀ n f v l g b mn s (al : AllocState {FS}) → LocState.halted (proj₁ (chainStep n f v l g b mn s al)) ≡ false
            → LocState.faulted (proj₁ (chainStep n f v l g b mn s al)) ≡ LocState.faulted s
  chain-flt n zero    v l s al ()
  chain-flt n (suc f) v l s al h = step-flt n f v l (baseOk n v al) (sameBlock (heapRefOf v) (heapRefOf l)) (linkOf v s) s al h
  step-flt n f v l false b     mn        s al ()
  step-flt n f v l true  true  mn        s al h = refl
  step-flt n f v l true  false (just nx) s al h = chain-flt n f nx l (proj₁ (freeBlock v s al)) (proj₂ (freeBlock v s al)) h
  step-flt n f v l true  false nothing   s al ()

  -- ★ D643: the heap it leaves is a part of the heap it was given (it only clears)…
  chain-heap : ∀ n f v l s (al : AllocState {FS}) hl {w}
             → heapMem (proj₁ (chainFree n f v l s al)) hl ≡ just w → heapMem s hl ≡ just w
  chain-heap n f v l s al hl {w} =
    chain-ind (λ s′ _ → heapMem s′ hl ≡ just w → heapMem s hl ≡ just w)
              (λ v′ s′ al′ p e → p (freeMem-just v′ (heapMem s′) hl e)) (λ s′ al′ p → p) n f v l s al (λ e → e)

  -- …and it halts only where it faults
  chain-halt : ∀ n f v l s (al : AllocState {FS}) → LocState.faulted (proj₁ (chainFree n f v l s al)) ≡ false
             → LocState.halted (proj₁ (chainFree n f v l s al)) ≡ LocState.halted s
  chain-halt n f v l s al nf =
    out (chain-ind (λ s′ _ → (LocState.halted s′ ≡ LocState.halted s) ⊎ (LocState.faulted s′ ≡ true))
                   (λ _ _ _ p → p) (λ _ _ _ → inj₂ refl) n f v l s al (inj₁ refl))
    where
      out : (LocState.halted (proj₁ (chainFree n f v l s al)) ≡ LocState.halted s)
            ⊎ (LocState.faulted (proj₁ (chainFree n f v l s al)) ≡ true)
          → LocState.halted (proj₁ (chainFree n f v l s al)) ≡ LocState.halted s
      out (inj₁ e) = e
      out (inj₂ e) = ⊥-elim (t≢f (trans (sym e) nf))
        where t≢f : true ≡ false → ⊥
              t≢f ()

  -- …and the allocator it gives is the one it was given, marked: a field the marks do not touch, set
  -- before, is set after
  chain-alloc-upd : ∀ n f v l s (al : AllocState {FS}) {u} → KeepsMarks u
                  → proj₂ (chainFree n f v l s (u al)) ≡ u (proj₂ (chainFree n f v l s al))
  step-alloc-upd  : ∀ n f v l g b mn s (al : AllocState {FS}) {u} → KeepsMarks u
                  → proj₂ (chainStep n f v l g b mn s (u al)) ≡ u (proj₂ (chainStep n f v l g b mn s al))
  chain-alloc-upd n zero    v l s al k = refl
  chain-alloc-upd n (suc f) v l s al {u} k =
    trans (cong (λ g → proj₂ (chainStep n f v l g (sameBlock (heapRefOf v) (heapRefOf l)) (linkOf v s) s (u al)))
                (baseOk-alloc n v (u al) al (KeepsMarks.km-size k al) (KeepsMarks.km-fr k al)))
          (step-alloc-upd n f v l (baseOk n v al) (sameBlock (heapRefOf v) (heapRefOf l)) (linkOf v s) s al k)
  step-alloc-upd n f v l false b     mn        s al k = refl
  step-alloc-upd n f v l true  true  mn        s al k = km-free k v s al
  step-alloc-upd n f v l true  false (just nx) s al {u} k =
    trans (cong (λ a → proj₂ (chainFree n f nx l (proj₁ (freeBlock v s al)) a)) (km-free k v s al))
          (chain-alloc-upd n f nx l (proj₁ (freeBlock v s al)) (proj₂ (freeBlock v s al)) k)
  step-alloc-upd n f v l true  false nothing   s al k = refl

  -- (plan 0.159) a block the gate admits is a heap pointer, so it is its own block
  self-block : ∀ n v bs fr → baseAt n v bs fr ≡ true → sameBlock (heapRefOf v) (heapRefOf v) ≡ true
  self-block n (SV-Ptr (AtDynamic hl)) bs fr e = ≡ᵇ-refl (HeapRef.ref-id (HeapLocation.heap-ref hl))
  self-block n (SV-Ptr (AtStack _ _)) bs fr ()
  self-block n (SV-Tag _) bs fr ()
  self-block n (SV-Lit _ _) bs fr ()
  self-block n (SV-Code _) bs fr ()

  -- ★ plan 0.159: a chain of one live block, with any fuel left, is the free of that block (the hand's FREE2 is the
  -- chain code at first = last)
  chain-one : ∀ n f v s (al : AllocState {FS}) → baseOk n v al ≡ true → chainFree n (suc f) v v s al ≡ freeBlock v s al
  chain-one n f v s al e =
    trans (cong (λ g → chainStep n f v v g (sameBlock (heapRefOf v) (heapRefOf v)) (linkOf v s) s al) e)
          (cong (λ b → chainStep n f v v true b (linkOf v s) s al) (self-block n v (block-size al) (freed al) e))


  -- D528: what a load reads into register `r`, and what a store writes from it.
  -- Generic in the register; each form is the old fixed-operand form's
  -- semantics with its register a parameter.
  -- plan 0.159 R4 (D530, D531): THE REGISTER CHECK of a move. The target has
  -- `fs-gp` registers: a move faults if it writes a `Gp i` past them, or reads
  -- one past them or not yet written (`reg-ok`, its validity bit). Every fixed
  -- register passes, so on a move that names only those the check is `true`
  -- and the move is the plain one by `refl`.
  reg-in : AbstractReg → Bool
  reg-in r = regIn FS r

  reg-rd : LocState FS → AbstractReg → Bool
  reg-rd s r = regRd s r

  place-rd : Place → LocState FS → Bool
  place-rd (p-at r _) s = reg-rd s r
  place-rd (p-slot _) s = true
  place-rd (p-rec _)  s = true

  src-rd : Src → LocState FS → Bool
  src-rd (s-reg r)       s = reg-rd s r
  src-rd (s-word p)      s = place-rd p s
  src-rd (s-addr-at r _) s = reg-rd s r
  src-rd (s-addr-slot _) s = true
  src-rd (s-tag _)       s = true
  src-rd (s-const _ _)   s = true
  src-rd (s-code _)      s = true

  -- D770 (plan 0.111 S3a): a move between the role registers carries the bit
  -- (`mv-reg`), so it reads unchecked; every other move is D642's
  mv-rd : LocState FS → AbstractReg → AbstractReg → Bool
  mv-rd s Input1 Output = true
  mv-rd s Output Input1 = true
  {-# CATCHALL #-}
  mv-rd s r′ r          = reg-rd s r′

  -- what a load reads, given where it writes
  src-rd-to : Src → AbstractReg → LocState FS → Bool
  src-rd-to (s-reg r′) r s = mv-rd s r′ r
  {-# CATCHALL #-}
  src-rd-to src        r s = src-rd src s

  -- what a load reads and writes, and what a store reads, checked
  load-ok? : Src → AbstractReg → LocState FS → Bool
  load-ok? src r s = src-rd-to src r s ∧ reg-in r

  -- (D770: a record word takes the register's bit, `rec-store`: unchecked)
  st-rd : LocState FS → AbstractReg → Place → Bool
  st-rd s r (p-at _ _) = reg-rd s r
  st-rd s r (p-slot _) = reg-rd s r
  st-rd s r (p-rec _)  = reg-in r

  store-ok? : AbstractReg → Place → LocState FS → Bool
  store-ok? r p s = st-rd s r p ∧ place-rd p s

  reg-guard : Bool → LocState FS → LocState FS → LocState FS
  reg-guard true  s x = x
  reg-guard false s x = record s { halted = true ; faulted = true }

  load-src : Src → AbstractReg → LocState FS → AllocState {FS} → LocState FS
  load-src (s-reg r′)           r s al = record s { regs = mv-reg (regs s) r′ r }
  load-src (s-word (p-slot k))  r s al = exec-load-with-value r (readLoc s (AtStack (current-frame al) k)) s
  load-src (s-word (p-at r′ k)) r s al = exec-load-at-resolved k r (frame-gate al k (sv-as-loc (readReg (regs s) r′))) s
  load-src (s-word (p-rec k))   r s al = rec-load r k (rec-gate al k) s
  load-src (s-addr-slot k)      r s al = record s { regs = writeReg (regs s) r (SV-Ptr (AtStack (current-frame al) k)) }
  load-src (s-addr-at r′ k)     r s al = exec-addr-at-resolved r (block-size al) k (heap-gate (sv-as-loc (readReg (regs s) r′))) s
  load-src (s-tag n)            r s al = record s { regs = writeReg (regs s) r (SV-Tag n) }
  load-src (s-const p v)        r s al = record s { regs = writeReg (regs s) r (SV-Lit p (lit-value p v)) }
  load-src (s-code ℓ)           r s al = record s { regs = writeReg (regs s) r (SV-Code ℓ) }

  store-place : AbstractReg → Place → LocState FS → AllocState {FS} → LocState FS
  store-place r (p-slot k)  s al = writeLoc s (AtStack (current-frame al) k) (readReg (regs s) r)
  store-place r (p-at r′ k) s al =
    exec-store-at-resolved (live-size al) k (frame-gate al k (sv-as-loc (readReg (regs s) r′))) (readReg (regs s) r) s
  store-place r (p-rec k)   s al = rec-store k (rec-gate al k) (reg-ok (regs s) r) (readReg (regs s) r) s

  -- D814 (PROTOTYPE): `l-link r h`, the record's word `h` into the word `free-link` of `r`'s heap block (gated as a
  -- store there); a head holding no word, or `r` not readable, faults
  -- (`bs`: the blocks' live sizes, `live-size`, all it reads of the allocator)
  linkVal : AbstractReg → Maybe (StoredValue FS) → LocState FS → (ℕ → ℕ) → LocState FS
  linkVal r (just v) s bs = reg-guard (reg-rd s r) s
    (exec-store-at-resolved bs free-link (heap-gate (sv-as-loc (readReg (regs s) r))) v s)
  linkVal r nothing  s bs = record s { halted = true ; faulted = true }

  linkRec : AbstractReg → ℕ → Maybe (ValueLocation FS) → LocState FS → (ℕ → ℕ) → LocState FS
  linkRec r h (just loc) s bs = linkVal r (readLoc s loc) s bs
  linkRec r h nothing    s bs = record s { halted = true ; faulted = true }

  -- (plan 0.159, the hand-gap sweep S3) `l-next r h`: the word `free-link` of `r`'s heap block into the record's word
  -- at `g`; `r` not readable or no heap pointer, or a link holding no word, faults
  nextVal : Maybe (ValueLocation FS) → Maybe (StoredValue FS) → LocState FS → LocState FS
  nextVal g (just v) s = exec-store-via-resolved g v s
  nextVal g nothing  s = record s { halted = true ; faulted = true }

  nextAt : Maybe (ValueLocation FS) → Maybe (ValueLocation FS) → LocState FS → LocState FS
  nextAt g (just loc) s = nextVal g (readLoc s (offsetLoc loc free-link)) s
  nextAt g nothing    s = record s { halted = true ; faulted = true }

  nextRec : AbstractReg → Maybe (ValueLocation FS) → LocState FS → LocState FS
  nextRec r g s = reg-guard (reg-rd s r) s (nextAt g (heap-gate (sv-as-loc (readReg (regs s) r))) s)

  -- | Execute one abstract instruction, and a trace. (Plan 0.13.1 made
  -- them mutually recursive for the nested case-on-tag/loop; plan 0.135
  -- retired both, so `exec-abstract` no longer calls `exec-trace`.)
  exec-abstract : AbstractInstr → LocState FS → AllocState {FS} →
                  LocState FS × AllocState {FS}
  exec-trace : AbstractTrace → LocState FS → AllocState {FS} →
               LocState FS × AllocState {FS}

  -- D528: the moves; neither changes the allocator.
  exec-abstract (instr-load src r) s alloc = reg-guard (load-ok? src r s) s (load-src src r s alloc) , alloc
  exec-abstract (instr-store r p)  s alloc = reg-guard (store-ok? r p s) s (store-place r p s alloc) , alloc

  -- instr-free-heap (D470): the block `Input1` points at is freed — its cells
  -- hold nothing and it is marked freed, so its address can serve a later block (the
  -- run's ids stay fresh, D430). What it frees is read off the run by the no-leak
  -- claim (`Once.Implementation.NoLeak`). (The flat machine's gate faults a free
  -- of anything but a live block's base: `Flat.free-ok`.)
  exec-abstract (instr-free-heap n) s alloc = freeBlock (readReg (regs s) Input1) s alloc

  -- D634: the chain free, its walk's fuel the blocks so far and one: every block it frees is one handed out (below the
  -- counter), so the counter bounds the walk; the one more is the last block's, reached with no link left to follow,
  -- so a chain of one block is the free of that block whatever the counter (plan 0.159: a free is a chain of one)
  exec-abstract (instr-free-chain n f l) s alloc =
    chainFree n (suc (AllocState.next-heap-ref alloc)) (readReg (regs s) f) (readReg (regs s) l) s alloc

  -- plan 0.159 C3: this machine reuses no block, so its free lists are empty: the head taken is null, the one
  -- given back is dropped; the bump is the allocation
  exec-abstract (instr-list (l-take d n)) s alloc = record s { regs = writeReg (regs s) d (SV-Tag 0) } , alloc
  exec-abstract (instr-list (l-give r n)) s alloc = s , alloc
  exec-abstract (instr-list l-fits) s alloc = s , alloc
  exec-abstract (instr-list (l-room n)) s alloc = s , alloc
  exec-abstract (instr-list (l-link r h)) s alloc = linkRec r h (rec-gate alloc h) s (live-size alloc) , alloc
  exec-abstract (instr-list (l-next r h)) s alloc = nextRec r (rec-gate alloc h) s , alloc
  exec-abstract (instr-list (l-bumpt r n)) s alloc = exec-abstract (instr-list (l-bump r n)) s alloc
  exec-abstract (instr-list (l-bump r n)) s alloc =
    record s { regs = writeReg (dropScratch r (regs s)) r (SV-Ptr (AtDynamic (proj₁ (AI.alloc-impl n (next-heap-ref alloc))))) } ,
    record alloc { next-heap-ref = proj₁ (proj₂ (AI.alloc-impl n (next-heap-ref alloc)))
                 ; block-size = size-with n (next-heap-ref alloc) (block-size alloc) }

  -- instr-room: a no-op on the unbounded abstract memory (plan 0.123 A.4).
  exec-abstract (instr-room k) s alloc = s , alloc

  -- instr-call-closure: transfer control to closure code
  -- This is a no-op at abstract level - the call happens via BodyCorrect.execute
  exec-abstract instr-call-closure s alloc =
    s , alloc

  -- Plan 0.10 Phase B / 0.11 Task A: SigOp dispatch.
  --
  -- The abstract semantics of `instr-sigop si` is **structured**: it
  -- may write a new value-location to Output and may halt the
  -- machine, but it leaves everything else (frame, alloc, memory,
  -- Input1 register) unchanged. The two postulates below
  -- (`exec-sigop-output` and `exec-sigop-halts`) are the trusted-
  -- base axioms describing what a SigOp does at the abstract level.
  -- Per-name discharge of these axioms (e.g. the exit syscall halts;
  -- `lit.int.<N>` doesn't halt and produces a constant) is downstream
  -- work — see Plan 0.11 task A and Plan 0.10 Phase E.
  --
  -- This shape encodes the relaxed CCC contract structurally:
  --   - frame-eq, slot-stable, mem-preserved, heap-monotone hold
  --     by definitional reduction (alloc and memory unchanged);
  --   - regs-only-output and Input-preservation hold via
  --     writeReg-preserves;
  --   - halted may flip false → true (halting SigOps) or stay false
  --     (pure SigOps) — `exec-sigop-halts` is the per-(arch, name)
  --     discharge target.
  --
  -- Replacing the older identity body `exec-abstract (instr-sigop si)
  -- s alloc = s , alloc` is the Plan-0.11 task-A move that surfaces
  -- the silent wildcard-payload leak as named, audit-visible
  -- postulates.
  -- D451: a structured answer's words are stored (`sigop-store`: the memory
  -- only; every other field is the state's own).
  -- D770 (plan 0.111 S3a): an external one leaves `Input1` unread, and `Output`
  -- too when the answer has no word (`sigop-regs`)
  exec-abstract (instr-sigop si) s alloc =
    record s { regs     = sigop-regs si (out-ok (regs s)) (writeReg (regs s) Output (exec-sigop-output si s))
             ; stackMem = stackMem (sigop-store si s)
             ; heapMem  = heapMem (sigop-store si s)
             ; halted   = exec-sigop-halts si s ∨ not (sigop-gate alloc si s)
             ; faulted  = exec-sigop-faults si s ∨ (not (sigop-gate alloc si s) ∨ faulted s)
             ; ev-log   = ev-log s ++ sigop-events si s }
    , alloc

  -- Plan 0.2.4.2 Phase D follow-up: save Input1 to closure register.
  -- Identity at the abstract level — the closure register is purely
  -- a per-arch concern.
  exec-abstract instr-save-closure-reg s alloc = s , alloc

  -- Plan 0.14: heap allocation routed through the abstract-allocator
  -- interface (Once.Allocator.AbstractInstance). The `next-heap-ref`
  -- field of AllocState is the State of the abstract bump allocator;
  -- the allocation call returns a fresh HeapLocation and an updated
  -- counter. Disjointness is then a consequence of the interface's
  -- `blocks-disjoint`, not a parallel inline derivation.
  exec-abstract (instr-alloc-heap r n) s alloc =
    let result = AI.alloc-impl n (next-heap-ref alloc)
        addr = proj₁ result
        new-state = proj₁ (proj₂ result)
    in record s { regs = writeReg (dropScratch r (regs s)) r (SV-Ptr (AtDynamic addr)) } ,
       record alloc { next-heap-ref = new-state
                    -- the fresh block gets `n` slots; older refs keep theirs
                    ; block-size = size-with n (next-heap-ref alloc) (block-size alloc) }

  -- Plan 0.29 (M5): register pokes (no heap, no slot, frame-preserving).
  -- alloc is returned unchanged (uniform proj₂).
  exec-abstract (instr-reg-op op) s alloc = exec-reg-op op s , alloc

  -- Plan 0.32 (M3): flat control flow is NEVER in a structured trace
  -- (it has no pc) — only the flat pc/fuel exec interprets it. Its
  -- structured semantics is therefore irrelevant; IDENTITY is the
  -- cascade-friendliest placeholder (preserves frame/heap/slot/halted/
  -- alloc, so every per-instruction invariant clause is trivial).
  exec-abstract (instr-ctrl _) s alloc = s , alloc

  -- | Execute a trace (sequence of abstract instructions)
  -- Signature declared above with exec-abstract for mutual recursion.
  exec-trace [] s alloc = s , alloc
  exec-trace (i ∷ is) s alloc with halted s
  ... | true  = s , alloc
  ... | false = let (s' , alloc') = exec-abstract i s alloc
                in exec-trace is s' alloc'

  -- plan 0.159 R4 (D531): a move whose check passed is the plain move; one that
  -- did not fault passed it
  load-pass : ∀ src r s alloc → load-ok? src r s ≡ true
            → proj₁ (exec-abstract (instr-load src r) s alloc) ≡ load-src src r s alloc
  load-pass src r s alloc e = cong (λ b → reg-guard b s (load-src src r s alloc)) e

  store-pass : ∀ r p s alloc → store-ok? r p s ≡ true
             → proj₁ (exec-abstract (instr-store r p) s alloc) ≡ store-place r p s alloc
  store-pass r p s alloc e = cong (λ b → reg-guard b s (store-place r p s alloc)) e

  guard-true : ∀ b s x → faulted (reg-guard b s x) ≡ false → b ≡ true
  guard-true true  s x _ = refl
  guard-true false s x ()

  guard-fault : ∀ b s x → faulted (reg-guard b s x) ≡ false → faulted x ≡ false
  guard-fault true  s x e = e
  guard-fault false s x ()

  -- what holds of both the move and the fault holds of the checked move
  guard-keeps : ∀ (P : LocState FS → Set) b s x → P (record s { halted = true ; faulted = true }) → P x → P (reg-guard b s x)
  guard-keeps P true  s x pf px = px
  guard-keeps P false s x pf px = pf


  -- | Reduction lemma: when not halted, exec-trace reduces
  exec-trace-cons : ∀ (i : AbstractInstr) (is : AbstractTrace)
    (s : LocState FS) (alloc : AllocState {FS}) →
    halted s ≡ false →
    exec-trace (i ∷ is) s alloc ≡
      let (s' , alloc') = exec-abstract i s alloc
      in exec-trace is s' alloc'
  exec-trace-cons i is s alloc not-halted with halted s
  ... | false = refl
  ... | true with () ← not-halted

  -- | Single instruction trace
  exec-trace-single : ∀ (i : AbstractInstr) (s : LocState FS) (alloc : AllocState {FS}) →
    halted s ≡ false →
    exec-trace (i ∷ []) s alloc ≡ exec-abstract i s alloc
  exec-trace-single i s alloc not-halted with halted s
  ... | false = refl
  ... | true with () ← not-halted
