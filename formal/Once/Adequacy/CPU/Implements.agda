-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.CPU.Implements — the callees IMPLEMENT the world a binary
-- runs in (plan 0.111 S3c, D769).
--
-- The compiler's run of a binary is at a world `ι` (the compiler's `Interp`)
-- and at callees `cs` (`CPU.Callees.ImplCallees`). They belong together when
-- `ι` is a Spec Interpretation of the callees' signature, and the callees
-- conform to it (`Spec.ABI.Conform.Conforms`): what an implementation of the
-- signature provides (`SpecApex.Implementation`). An external call is the
-- callee's, so every claim about a run with external calls has this premise.
------------------------------------------------------------------------

module Once.Adequacy.CPU.Implements where

open import Data.List.Base using (map)
open import Data.List.Relation.Unary.All using (All)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
open import Once.Spec.ABI using (Machine; Convention; module Convention)
open import Data.Nat.Base using (_∸_)
open import Once.CCC.Codegen.StackDepth using (callee-window-words)
open import Once.Spec.Numerics using (TargetNum)
open import Once.Spec.Signature using (Signature; module Decl)
open import Once.Name using (showCanonical; WordName)
open import Once.Spec.Signature using (WellFormed)
open import Once.IR.Semantics.Trace using (Interp)
open import Once.Adequacy.SpecInterp using (toInterp)
open import Once.Adequacy.CPU.Callees using (ImplCallees; module ImplCallees)
import Once.Spec.ABI.Conform
import Once.Spec.Observation

record Implements {Reg : Set} {M : Machine Reg} {κ : Convention Reg} {tn : TargetNum}
                  (ι : Interp) (cs : ImplCallees M κ tn) : Set where
  field
    well-formed : WellFormed (ImplCallees.signature cs)
    distinct    : Unique (map (λ d → showCanonical (Decl.name d)) (ImplCallees.signature cs))
    words       : All (λ d → WordName (Decl.name d)) (ImplCallees.signature cs)
    meaning     : Once.Spec.Observation.Interp (ImplCallees.signature cs)
    at-meaning  : ι ≡ toInterp tn (ImplCallees.signature cs) well-formed meaning
    conforms    : Once.Spec.ABI.Conform.Conforms (ImplCallees.signature cs) M κ tn meaning (ImplCallees.callees cs)
    -- each callee keeps within the room the code keeps below what the call writes (D776; one
    -- need for every name until the stub files declare theirs, plan 0.111 W3)
    within      : Once.Spec.ABI.Conform.Within (ImplCallees.signature cs) M κ tn (ImplCallees.callees cs) (λ _ → callee-window-words ∸ Convention.call-words κ)
