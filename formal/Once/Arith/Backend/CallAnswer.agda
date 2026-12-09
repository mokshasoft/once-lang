-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Arith.Backend.CallAnswer — plan 0.105 Phase 4 (decision (a)): WHAT
-- AN EXTERNAL CALL LEAVES IN THE RETURN REGISTER.
--
-- The concrete machine's external-call step (`RunTraceCore.ret-call`) writes
-- the world's answer where the calling convention says a callee leaves its
-- result: the arch's return register, which is the `Output` role on every
-- target (a0 / rax / eax). This module is the arch-neutral half: the word an
-- answer occupies, and the answer itself, read off the interpretation at the
-- binary's log.
--
-- The word is the flat machine's: a register-fitting codomain (`Int`,
-- `Float`) is its literal (`call-sigop-val … (just fit)`, and `lit-word` is
-- the identity); any other codomain gets the unit sentinel `0`
-- (`unit-storedvalue`), as the flat machine writes it.
--
-- A pure FFI call is answered from the interpretation's PURE half, which is
-- what the flat machine computes for it (`semM (fs-ffi FS)`); the two halves
-- of a world need not agree, so the resolver must say which half a label is.
--
-- WHICH call a label is, and its argument, is the per-arch label→SigOp
-- resolution boundary (`CallResolver`), the same trust class as each arch's
-- event extractor and arith environment: the symbol table and argument
-- decoding of the loaded binary.
------------------------------------------------------------------------

module Once.Arith.Backend.CallAnswer where

open import Data.Nat.Base using (ℕ)
open import Data.List.Base using (List)
open import Data.Maybe.Base using (Maybe; just; nothing; maybe′)
open import Once.Spec.Name using (CanonicalName)
open import Once.Name using (showCanonical)
open import Data.String.Base using (String)

open import Once.Spec.Type using (Type; Int; Float)
open import Once.Spec.Word using (Carrier)
import Once.IR.Semantics.Value Carrier Carrier as M
open import Once.IR.Semantics.Event using (SigOpEvent)
open import Once.IR.Semantics.Trace using (Interp; CallOp; callKey; calls; pures; answer; pure)
open Once.IR.Semantics.Trace.CallOp using (ccod; cdom)
open import Once.Contract using (Key; key; _∈K?_; module Key)
open Key using (kdom; kcod)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Boundary using (atTarget)
open import Relation.Nullary using (Dec; yes; no)
open import Data.List.Membership.Propositional using (_∈_)

-- The register word of a value of `B`, as the flat machine places it.
-- D397: the answer is read at the target — the register is the target's word
answer-word : TargetNum → (B : Type) → M.⟦ B ⟧ → ℕ
answer-word tn Int   v = atTarget tn {0} Int v
answer-word tn Float v = atTarget tn {0} Float v
{-# CATCHALL #-}
answer-word _ _     _ = 0

-- What an external call a label is at a state resolves to, with its argument:
-- an ANSWERING call (the world answers it, given the calls before it), or a
-- PURE FFI call (plan 0.105: the interpretation's pure half, a fixed function —
-- no history, no event), or a HALTING call (its answer type is empty: it never
-- returns — an `exit`, or the Host's `leave`, D320). An emitting call resolves
-- to `nothing`.
data ResolvedCall : Set where
  answering : (o : CallOp) → M.⟦ cdom o ⟧ → ResolvedCall
  pure-ffi  : (nm : CanonicalName) (A B : Type) → M.⟦ A ⟧ → ResolvedCall
  halting   : ResolvedCall

CallResolver : Set → Set
CallResolver State = String → State → Maybe ResolvedCall

-- The word a resolved call leaves in the return register: the implementation's
-- answer for a SigOp the interpretation declares; the sentinel for one it does
-- not (unreachable for a program linked against its signatures).
answering-word : TargetNum → (ι : Interp) → List SigOpEvent → (o : CallOp) → M.⟦ cdom o ⟧
               → Dec (callKey o ∈ calls ι) → ℕ
answering-word tn ι h o a (yes p) = answer-word tn (ccod o) (answer ι h o p a)
answering-word tn ι h o a (no _)  = 0

value-word : TargetNum → (ι : Interp) (k : Key) → M.⟦ kdom k ⟧ → Dec (k ∈ pures ι) → ℕ
value-word tn ι k a (yes p) = answer-word tn (kcod k) (pure ι k p a)
value-word tn ι k a (no _)  = 0

-- A halting call has no answer: the call does not return (D320).
resolved-word : TargetNum → Interp → List SigOpEvent → ResolvedCall → Maybe ℕ
resolved-word tn ι h (answering o a)     = just (answering-word tn ι h o a (callKey o ∈K? calls ι))
resolved-word tn ι h (pure-ffi nm A B a) = just (value-word tn ι (key (showCanonical nm) A B) a (key (showCanonical nm) A B ∈K? pures ι))
resolved-word tn ι h halting             = nothing

-- What the world answers there, as the word the callee leaves behind; a label
-- that resolves to no value-returning call (an emitting one) leaves the
-- sentinel, and a halting call has no answer at all.
answer-at : ∀ {State : Set} → TargetNum → Interp → CallResolver State
          → List SigOpEvent → String → State → Maybe ℕ
answer-at tn ι res h lbl s = maybe′ (resolved-word tn ι h) (just 0) (res lbl s)
