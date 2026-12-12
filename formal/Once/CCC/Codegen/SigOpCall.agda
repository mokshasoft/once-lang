-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Codegen.SigOpCall — plan 0.111 S2.1/S2.4 (D769): HOW A SIGOP'S
-- CALL IS LOWERED, the same on every target.
--
-- An INTERNAL SigOp (an arith block or primitive: Once's own code over Once's
-- registers) is the one call. An EXTERNAL one is called under the target's
-- convention (`Once.Spec.ABI`, D767): first the target's MOVES into the
-- convention's registers, then the call. The moves depend on one fact about
-- the SigOp, whether its answer is a BLOCK (a product or a sum, the lowering's
-- `kind`), because a block answer is written at the destination the caller
-- passes in `dst` (D767 D4), which the lowering has in `Output` (D451).
--
-- The target supplies its call instruction and its moves (`Lower`); the
-- equations `sigop-code-int`/`sigop-code-ext` read the lowering off the owner's
-- proof, so the proofs over a target never case on the SigOp's semantics.
------------------------------------------------------------------------

module Once.CCC.Codegen.SigOpCall where

open import Data.Bool using (Bool; true; false)
open import Data.List using (List; []; _∷_; _++_)
open import Data.String using (String)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Once.SigOp.Info
  using (SigOpSem; Internal; External; sigop-owner; int-block; int-prim; ext-ffi; ext-calls; ext-emits; ext-halts)
open import Once.Spec.Type using (Base; ∅ₖ; b-var; b-Unit; b-Void; b-Int; b-Float; b-*; b-+)

-- an answer of block kind (a product or a sum) is written at `dst`
block-answer : ∀ {B} → Base ∅ₖ B → Bool
block-answer (b-var {i = ()} _)
block-answer b-Unit    = false
block-answer b-Void    = false
block-answer b-Int     = false
block-answer b-Float   = false
block-answer (b-* _ _) = true
block-answer (b-+ _ _) = true

module Lower {Instr : Set} (call : String → Instr) (moves : Bool → List Instr) where

  -- a SigOp's call: an internal block's alone, an external one after the moves
  sigop-code : ∀ {A B} {σ : SigOpSem A B} → Internal σ ⊎ External σ → Bool → String → List Instr
  sigop-code (inj₁ _) d sym = call sym ∷ []
  sigop-code (inj₂ _) d sym = moves d ++ call sym ∷ []

  -- …read off the owner's proof
  sigop-code-int : ∀ {A B} {σ : SigOpSem A B} → Internal σ → ∀ d sym
                 → sigop-code (sigop-owner σ) d sym ≡ call sym ∷ []
  sigop-code-int int-block d sym = refl
  sigop-code-int int-prim  d sym = refl

  sigop-code-ext : ∀ {A B} {σ : SigOpSem A B} → External σ → ∀ d sym
                 → sigop-code (sigop-owner σ) d sym ≡ moves d ++ call sym ∷ []
  sigop-code-ext ext-ffi   d sym = refl
  sigop-code-ext ext-calls d sym = refl
  sigop-code-ext ext-emits d sym = refl
  sigop-code-ext ext-halts d sym = refl
