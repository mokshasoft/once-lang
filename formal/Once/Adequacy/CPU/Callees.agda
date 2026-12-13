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
-- and reads nothing from it; S3b makes an external call the callee's outcome:
-- `callee-at`, the callee a call's symbol names — the declaration of the
-- signature whose symbol it is, found by looking (no postulate).
------------------------------------------------------------------------

module Once.Adequacy.CPU.Callees where

open import Data.List.Base using (List; []; _∷_; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.String.Base using (String)
open import Data.String using (_≟_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Relation.Nullary using (Dec; yes; no)
open import Once.Spec.Signature using (Signature; Event; Decl; _∶_; constant; value; operation; module Decl)
open import Once.Target.Symbol using (once-symbol-path)
open import Once.Spec.Numerics using (TargetNum)
open import Once.Spec.ABI using (Machine; Convention)
open import Once.IR.Semantics.Event using (SigOpEvent; toEvent)
open import Once.Spec.Numerics using (module TargetNum)
import Once.Spec.ABI
import Once.Spec.Signature
import Once.Spec.ABI.Conform as Conform

record ImplCallees {Reg : Set} (M : Machine Reg) (κ : Convention Reg) (tn : TargetNum) : Set where
  constructor implCallees
  field
    signature : Signature
    callees   : Conform.Callees signature M κ tn

-- a call site's callee: an operation's depends on the calls made so far (the
-- world answers from the history), a function's and a constant's do not
module _ {Reg : Set} {M : Machine Reg} {κ : Convention Reg} {tn : TargetNum} where
  open Once.Spec.ABI.Call M κ tn using (Callee)

  module _ {Σ : Signature} (cs : Conform.Callees Σ M κ tn) (h : List Event) where

    callee-of : (d : Decl) → d ∈ Σ → Callee
    callee-of (c ∶ constant b)      p = Conform.Callees.const cs p
    callee-of (c ∶ value a q b)     p = Conform.Callees.fun cs p
    callee-of (c ∶ operation a q b) p = Conform.Callees.op cs h (Once.Spec.Signature.op p)

    find  : (ds : List Decl) → (∀ {d} → d ∈ ds → d ∈ Σ) → String → Maybe Callee
    found : (d : Decl) (ds : List Decl) → (∀ {d′} → d′ ∈ (d ∷ ds) → d′ ∈ Σ) → (sym : String)
          → Dec (once-symbol-path (Decl.name d) ≡ sym) → Maybe Callee
    find []       inΣ sym = nothing
    find (d ∷ ds) inΣ sym = found d ds inΣ sym (once-symbol-path (Decl.name d) ≟ sym)
    found d ds inΣ sym (yes _) = just (callee-of d (inΣ (here refl)))
    found d ds inΣ sym (no _)  = find ds (λ p → inΣ (there p)) sym

  -- the callee a symbol names, at the calls so far (`nothing`: no declaration's)
  callee-at : ImplCallees M κ tn → List Event → String → Maybe Callee
  callee-at (implCallees Σ cs) h = find cs h Σ (λ p → p)

  -- WHERE AN EXTERNAL CALL LEAVES THE RUN, for the trace loop (`RunTraceCore`'s
  -- `ret-call`): the callee returned (its state), or halted (the state at the
  -- call, halted by the arch's `halt`), or ran out of memory (`nothing`). A symbol
  -- no declaration has cannot be linked; it halts.
  module _ (halt : Machine.State M → Machine.State M) where

    left : Machine.State M → Once.Spec.ABI.Call.Outcome M κ tn → Maybe (Machine.State M)
    left s (Once.Spec.ABI.Call.returns s′) = just s′
    left s Once.Spec.ABI.Call.halts        = just (halt s)
    left s Once.Spec.ABI.Call.exhausts     = nothing

    called : Maybe Callee → Machine.State M → Maybe (Machine.State M)
    called (just c) s = left s (Once.Spec.ABI.Call.Callee.run c s)
    called nothing  s = just (halt s)

    call-by : ImplCallees M κ tn → List SigOpEvent → String → Machine.State M → Maybe (Machine.State M)
    call-by cs h sym = called (callee-at cs (map (toEvent (TargetNum.float-format tn)) h) sym)
