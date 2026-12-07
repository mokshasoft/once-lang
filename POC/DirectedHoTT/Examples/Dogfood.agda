-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- OCP-0009 — EXAMPLES, WF-AXIS STAGE E: ★★ DOGFOODING.
--
-- How simply can the Spec state and prove parts of itself?
--
-- This POC's own metatheory hand-rolls measure recursion everywhere:
--
--     prog    : (n : ℕ) {t : RTm ε} → ◇ ⊢ t ∷ T → sz t ≤ n → Prog t
--     usplit  : (n : ℕ) {c : RTm ε} → ◇ ⊢ c ∷ U → sz c ≤ n → UProg c
--
-- Each threads an explicit `ℕ` bound and a `≤` premise and peels it by
-- hand.  The object language states that recursion ONCE:
--
--     amrec : ((x : A) → ((y : A) → μ y < μ x → P y) → P x)
--           → (x : A) → P x            for  A : U,  P : A → U,  μ : A → Nat
--
-- ★ Here ALL FOUR hypotheses are OBJECT-LANGUAGE VARIABLES (`cA`, `cP`, `μ`,
--   `stp`), so the derivation below is the combinator itself, not one of its
--   instances.  It is `Lib/Amrec`'s `AmTΠ` at the context of those four
--   variables: the Spec's measure recursor, derived from `natrec` and
--   `ordtr` with no new former, no `Acc`, no fuel, no `TERMINATING`.
--
-- ★ Unlike the hand-written derivation this module held until 2026-12-07,
--   the result is CALLABLE: `⊢amrecΠ` is a Π-typed term, applied to any
--   `x : El cA` by one `⊢app` (`⊢amrecPt`).  The old `⊢amrec` was stated at
--   the context itself and its premise `Γ₄ ⊢ x ∷ El cA` was unsatisfiable.
--   It also duplicated, line for line, the proof `Lib/Amrec` ships (twice:
--   once at carrier `Nat`, once at `cA`).
--
-- ⬜ THE REAL DOGFOODING TARGET is replacing `prog`/`usplit`/`trS`/`ordtrS`.
--   The carrier is there (`Examples/AmrecIMu*`: `amrec` over `Tm 0`, the
--   measure derived from the description).
------------------------------------------------------------------------

{-# OPTIONS --safe #-}
open import DirectedHoTT.Spec.Base using ( Ctx; _▹_; here; there; ⌊_⌋; ◇ )
module DirectedHoTT.Examples.Dogfood where
import DirectedHoTT.Examples.Lib0 as Lib0
open import DirectedHoTT.Spec.Scope using ( Cx; ε; _∙; vz; vs )
open import DirectedHoTT.Spec.Syntax using ( RTy; U; El; Nat; RTm; var; app; Π )
open Lib0.Spec-Typing using ( _⊢_∷_; _⊢ty_; ⊢var; ⊢app; ty-U; ty-El; ty-Nat; ty-Π )
open Lib0.Lib-Rec using ( aIHT )
open Lib0.Lib-Amrec using ( aStepT; module AmT; module AmTΠ )

------------------------------------------------------------------------
-- THE FOUR HYPOTHESES, AS CONTEXT VARIABLES:
--   cA : U,   cP : El cA → U,   μ : El cA → Nat,   stp : aStepT
------------------------------------------------------------------------

Γ₃ : Ctx
Γ₃ = ((◇ ▹ U) ▹ Π (El (var vz)) U) ▹ Π (El (var (vs vz))) Nat

-- at the carrier's binder (vz = x): the motive `P x` as a code, and `μ x`.
cM₃ m₃ : RTm (⌊ Γ₃ ⌋ ∙)
cM₃ = app (var (vs (vs vz))) (var vz)
m₃  = app (var (vs vz)) (var vz)

A₃ : RTy ⌊ Γ₃ ⌋
A₃ = El (var (vs (vs vz)))

-- `(x : A) → ((y : A) → μ y < μ x → P y) → P x`
AStepT : RTy ⌊ Γ₃ ⌋
AStepT = aStepT A₃ cM₃ m₃

AIHT : RTy (⌊ Γ₃ ⌋ ∙)
AIHT = aIHT A₃ cM₃ m₃

Γ₄ : Ctx
Γ₄ = Γ₃ ▹ AStepT

-- the same data one binder down (stp = vz).
A : RTy ⌊ Γ₄ ⌋
A = El (var (vs (vs (vs vz))))

cM m : RTm (⌊ Γ₄ ⌋ ∙)
cM = app (var (vs (vs (vs vz)))) (var vz)
m  = app (var (vs (vs vz))) (var vz)

------------------------------------------------------------------------
-- THE FOUR PREMISES of the library combinator: each a variable lookup.
------------------------------------------------------------------------

⊢A : Γ₄ ⊢ty A
⊢A = ty-El (⊢var (there (there (there here))))

⊢cM : (Γ₄ ▹ A) ⊢ cM ∷ U
⊢cM = ⊢app (⊢var (there (there (there here)))) (⊢var here)

⊢m : (Γ₄ ▹ A) ⊢ m ∷ Nat
⊢m = ⊢app (⊢var (there (there here))) (⊢var here)

⊢stp : Γ₄ ⊢ var vz ∷ aStepT A cM m
⊢stp = ⊢var here

------------------------------------------------------------------------
-- ★★★ MEASURE RECURSION, ALL FOUR SLOTS VARIABLES.
--
--   ⊢amrecΠ  : Γ₄ ⊢ amrecTm ∷ Π A (El cM)          (x : A) → P x
--   ⊢amrecPt : Γ₄ ⊢ x ∷ A → Γ₄ ⊢ app amrecTm x ∷ …   at a given x
--
-- and the computation rules (`amrec-β`, `amrec-unfold-z`/`-s`).
------------------------------------------------------------------------

open AmTΠ Γ₄ A cM m (var vz) ⊢A ⊢cM ⊢m ⊢stp public

-- ★ the BOUNDED auxiliary at Γ₄ itself (`aAuxTm n : (x : A) → μ x ≤ n → P x`),
--   whose premise `Γ₄ ⊢ n ∷ Nat` is satisfiable: `Examples/AmrecInst`
--   instantiates it by a substitution.
module Bounded = AmT Γ₄ A cM m (var vz) ⊢A ⊢cM ⊢m ⊢stp
