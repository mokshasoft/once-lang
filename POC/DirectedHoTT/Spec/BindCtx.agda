-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- OCP-0009 · dHoTT — TYPED CONTEXTS over ANY signature (`Spec/Bind`).
--
-- A context is a telescope of types (terms of the sort `tyS`), defined
-- together with its underlying scope (induction-recursion), so the scope
-- of `Γ ▹ A` IS `⌊ Γ ⌋ ∙`, definitionally.  Variable typing weakens the
-- looked-up type into the deeper context.
--
-- One definition for every signature: the kernel's contexts (`Spec/Base`,
-- at `KBSig`) and the generic rule judgment's (SPIKE-GENERIC-SYNTAX S10)
-- are the SAME type, so a rule read from data types its premises at
-- exactly the contexts the hand-written rules use.
--
-- `--safe`, ZERO axioms.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}
open import DirectedHoTT.Spec.Bind
module DirectedHoTT.Spec.BindCtx (𝔖 : BSig) (tyS : Sort 𝔖) where
open import DirectedHoTT.Spec.Scope using ( Cx; ε; _∙; Var; vz; vs )
open Trav 𝔖 using ( ren )

data Ctx : Set
⌊_⌋ : Ctx → Cx

data Ctx where
  ◇   : Ctx
  _▹_ : (Γ : Ctx) → Tm 𝔖 tyS ⌊ Γ ⌋ → Ctx

⌊ ◇ ⌋     = ε
⌊ Γ ▹ A ⌋ = ⌊ Γ ⌋ ∙

infix 3 _∋_∷_
data _∋_∷_ : (Γ : Ctx) → Var ⌊ Γ ⌋ → Tm 𝔖 tyS ⌊ Γ ⌋ → Set where
  here  : ∀ {Γ} {A : Tm 𝔖 tyS ⌊ Γ ⌋} → (Γ ▹ A) ∋ vz ∷ ren vs A
  there : ∀ {Γ} {A B : Tm 𝔖 tyS ⌊ Γ ⌋} {x} →
          Γ ∋ x ∷ A → (Γ ▹ B) ∋ vs x ∷ ren vs A

-- extending a substitution by one term; single substitution is `consS var u`.
-- The kernel's substitutions (`single`, `nrs`, `pairS`, …) are stated
-- through it, so a rule read from data substitutes in EXACTLY their form.
open Trav 𝔖 using ( T )
consS : ∀ {Δ Θ} → (Var Δ → T Θ) → T Θ → Var (Δ ∙) → T Θ
consS σ u vz     = u
consS σ u (vs x) = σ x
