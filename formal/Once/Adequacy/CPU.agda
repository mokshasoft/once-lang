-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.CPU — TRUSTED BASE: per-arch CPU semantics
--
-- TWO LAYERS:
--
--   1. The portable interface — `ArchSemantics` record (defined in
--      `Once.Adequacy.CPU.Interface` to avoid module cycles). Each
--      supported arch (RiscV64, X86-64, X86-32) provides one of
--      these by combining its concrete `Program / State / run` with
--      a byte-decoder and a state-to-behavior projection.
--      Downstream proofs work against this record so they're
--      arch-generic.
--
--   2. The bytes-level execution — `exec : (arch : Arch) → Interp →
--      CalleesOf arch → List Byte → Tr ⊤`.
--      Computed by dispatching on Arch, decoding bytes, running the
--      per-arch semantics, and reading off its trace.
--
--   3. Plan 0.111 S2.2–3 (D769): each arch's CPU model as a call sees it
--      (`abi-machine`, `Spec.ABI.Machine`; the instances are
--      `Adequacy.CPU.<arch>.ABIMachine`), and an implementation's callees
--      over it and the arch's convention (`Target.ABI.convention`), as the
--      run takes them (`callees-at`).
--
-- The TRUST point per arch is the body of its `ArchSemantics` instance
-- — specifically the `run` function (the per-arch ISA semantics).
-- Reviewers compare clause-by-clause against the vendor manual.
-- No separate "matches-spec" axiom; same convention as CompCert's
-- `Asm.v`.
------------------------------------------------------------------------

module Once.Adequacy.CPU where

open import Data.List.Base using (List)

open import Data.Unit.Base using (⊤)
open import Once.Spec.Trace using (Tr)
open import Once.IR.Semantics.Trace      using (Interp)
open import Once.Adequacy.CPU.Interface  -- re-export
open import Once.Target.Arch
import Once.Adequacy.CPU.RiscV64 as RiscV64-CPU
import Once.Adequacy.CPU.X86-64  as X86-64-CPU
import Once.Adequacy.CPU.X86-32  as X86-32-CPU
import Once.Adequacy.CPU.RiscV64.ABIMachine as RiscV64-ABI
import Once.Adequacy.CPU.X86-64.ABIMachine  as X86-64-ABI
import Once.Adequacy.CPU.X86-32.ABIMachine  as X86-32-ABI
open import Once.Adequacy.CPU.Callees using (implCallees)
open import Once.Target.ABI using (ABIReg; convention)
open import Once.Spec.ABI using (Machine)
open import Once.Spec.Signature using (Signature)
import Once.Spec.ABI.Conform as Conform

------------------------------------------------------------------------
-- Per-arch instances. All three are now real (not wholesale postulates).
-- Each instance's `Program / State / initialState / run` is concrete
-- in its corresponding `Once.CCC.Target.<arch>.Semantics`. Only the
-- byte-decoder and Behavior-projection are postulated per arch
-- (pending Plan 0.4.2's connector + a concrete decoder).
------------------------------------------------------------------------

arch-semantics : Arch → ArchSemantics
arch-semantics x86-64  = X86-64-CPU.arch-semantics
arch-semantics x86-32  = X86-32-CPU.arch-semantics
arch-semantics riscv64 = RiscV64-CPU.arch-semantics

------------------------------------------------------------------------
-- Top-level bytes-execution: arch-generic via `ArchSemantics`.
------------------------------------------------------------------------

-- Plan 0.111 S2.3 (D769): an implementation's callees on the arch, as its run
-- takes them
CalleesOf : Arch → Set
CalleesOf arch = ArchSemantics.Callees (arch-semantics arch)

-- Plan 0.105: at an interpretation — the world that answers the binary's
-- external calls; plan 0.111 S2.3: and at the implementation's callees.
exec : (arch : Arch) → Interp → CalleesOf arch → List Byte → Tr ⊤
exec arch ι cs bytes = ArchSemantics.exec-bytes (arch-semantics arch) ι cs bytes

------------------------------------------------------------------------
-- Plan 0.111 S2.2 (D769): the arch's CPU model as a call sees it
------------------------------------------------------------------------

abi-machine : (arch : Arch) → Machine (ABIReg arch)
abi-machine x86-64  = X86-64-ABI.machine
abi-machine x86-32  = X86-32-ABI.machine
abi-machine riscv64 = RiscV64-ABI.machine

-- The callees of an implementation of Σ (`Spec.ABI.Conform.Callees`, over the
-- arch's machine and convention), as the arch's run takes them.
callees-at : (arch : Arch) (Σ : Signature)
           → Conform.Callees Σ (abi-machine arch) (convention arch) (arch-numerics arch) → CalleesOf arch
callees-at x86-64  Σ cs = implCallees Σ cs
callees-at x86-32  Σ cs = implCallees Σ cs
callees-at riscv64 Σ cs = implCallees Σ cs
