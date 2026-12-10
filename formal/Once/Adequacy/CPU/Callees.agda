-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.CPU.Callees — an implementation's callees, as a binary's
-- run takes them (plan 0.111 S2.3, D769).
--
-- An implementation of a signature Σ is its meaning (`Spec.Observation.Interp`)
-- and, per target, its code: one callee per declaration
-- (`Spec.ABI.Conform.Callees`, over the target's machine and convention). The
-- compiler's run of a binary is stated over the compiler's `Interp` (keys, not
-- Σ), so the callees travel with the signature they are callees of: this
-- record. `Adequacy.SpecApex` builds it from an `Implementation` (whose
-- `interp` is read as the compiler's `Interp` of the same Σ); the run
-- (`ArchSemantics.run-trace`) takes it beside the `Interp`.
--
-- S2 threads it down to each arch's `ret-call` (`Arith.Backend.<arch>.RunTrace`)
-- and reads nothing from it; S3b makes an external call the callee's outcome.
------------------------------------------------------------------------

module Once.Adequacy.CPU.Callees where

open import Once.Spec.Signature using (Signature)
open import Once.Spec.Numerics using (TargetNum)
open import Once.Spec.ABI using (Machine; Convention)
import Once.Spec.ABI.Conform as Conform

record ImplCallees {Reg : Set} (M : Machine Reg) (κ : Convention Reg) (tn : TargetNum) : Set where
  constructor implCallees
  field
    signature : Signature
    callees   : Conform.Callees signature M κ tn
