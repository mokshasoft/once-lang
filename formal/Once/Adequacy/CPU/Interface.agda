-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.CPU.Interface — the portable per-arch interface.
--
-- Extracted from `Once.Adequacy.CPU` so per-arch instance modules
-- can import this without cycling through the dispatcher.
------------------------------------------------------------------------

module Once.Adequacy.CPU.Interface where

open import Data.Fin using (Fin)
open import Data.List.Base using (List)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; cong)
open import Data.String.Base using (String)

open import Data.Unit.Base using (⊤)
open import Once.Spec.Trace using (Tr)
open import Once.Adequacy.MachineTrace using (silentTr)
open import Once.IR.Semantics.Trace using (Interp)

-- Bytes
Byte : Set
Byte = Fin 256

-- Supported architectures — the single shared enum (re-exported).

-- The portable per-arch interface.
record ArchSemantics : Set₁ where
  field
    Program      : Set
    State        : Set
    -- Plan 0.111 S2.3 (D769): AN IMPLEMENTATION'S CALLEES on this target, over
    -- its machine (`Spec.ABI.Machine` at `State`) and convention
    -- (`Adequacy.CPU.Callees`): the code half of the implementation the binary
    -- runs against, beside the `Interp` (its meaning).
    Callees      : Set
    -- Plan 0.107: THE ENVIRONMENT CONTRACT — the state in which whatever starts
    -- the program hands it over: an OS loader OR a bare-metal reset handler with
    -- its linker script (Once targets both, so nothing here may assume an OS).
    -- It says exactly two things: pc is at the program's entry point (which is
    -- why it takes the program), and `sp` is in a stack region — the Host's
    -- `enter` (D320). Stated over a program, never over the compiler's output.
    initialState : Program → State
    run          : Program → State → Maybe State
    -- The OBSERVABLE (D320): the TRACE of executing `prog` from `state`
    -- (`Spec.Trace.Tr ⊤`) — its calls, and how the run ends: `returned` at a
    -- call of the Host's `leave` (the Host's contract), `halted` at a call with
    -- no answer or a fault, or never. Read off the step semantics by
    -- corecursion (`MachineTrace`), with no fuel. Plan 0.105: at an
    -- interpretation — the world the binary runs in answers its external calls.
    -- Plan 0.111 S2.3: and at its callees (until S3b the call still reads the
    -- world's answer; the callees are threaded, not read).
    run-trace    : Interp → Callees → Program → State → Tr ⊤
    decode       : List Byte → Maybe Program
    -- Assembler: asm text → bytes. The per-arch GNU `as`.
    assemble     : String → List Byte
    -- Plan 0.107: THE ASSEMBLY FILE — the arch's assembly language as syntax.
    -- `print` is its canonical text (read clause by clause against the GNU
    -- syntax, as `run` is read against the ISA manual); `program` is what the
    -- file's bytes decode to; `AsmWF` is what `as` demands of a file (labels
    -- defined once, every reference defined or external).
    File         : Set
    print        : File → String
    program      : File → Program
    AsmWF        : File → Set
    -- THE TRUST POINT, and the only one about producing bytes (plan 0.107):
    -- `as` does what it should — the canonical text of a well-formed file
    -- assembles to bytes that decode to that file's program. It is stated over
    -- the FILE, never over the compiler's output, so no compiler decision can
    -- hide in it (D261).
    as-faithful  : ∀ (F : File) → AsmWF F → decode (assemble (print F)) ≡ just (program F)

  -- Executing bytes: decode, then run (aux-style, so a rewrite of the decode
  -- reduces it).
  exec-dec : Interp → Callees → Maybe Program → Tr ⊤
  exec-dec ι cs nothing     = silentTr
  exec-dec ι cs (just prog) = run-trace ι cs prog (initialState prog)

  exec-bytes : Interp → Callees → List Byte → Tr ⊤
  exec-bytes ι cs bytes = exec-dec ι cs (decode bytes)

  -- The assembled file runs its program.
  exec-print : ∀ (ι : Interp) (cs : Callees) (F : File) → AsmWF F
             → exec-bytes ι cs (assemble (print F)) ≡ run-trace ι cs (program F) (initialState (program F))
  exec-print ι cs F wf = cong (exec-dec ι cs) (as-faithful F wf)
