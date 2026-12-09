-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.VCodeCorrect.BackendSpelling — plan 0.159 (D753): an
-- arch's first-cata theorem (`VCodeCorrect.Glue.ArchTrK`/`ArchWfK`) at its
-- simulation as the arch spells its backend (`Target.<Arch>.Backend.backend`,
-- `CCC.Target.<arch>.VCode.Top.At`'s spelling) is the theorem at the same simulation
-- typed at the compiler's spelling (`Backends.backend <arch>`, the one
-- `VCodeCorrect.vcode-tr` states it at), given the equation of the two
-- (backend, simulation) pairs with both ends explicit.
--
-- Over variables, so that the two spellings meet only in the arch's `refl`
-- (its backends, by one reduction) and never by unfolding an image (D700;
-- measured: `subst` along a backend equation in the theorem's type is over
-- the 60 s cap even here, at a variable simulation). Back end only.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

module Once.Adequacy.VCodeCorrect.BackendSpelling where

open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (Σ; _,_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Once.Target.Backend using (Backend)
open import Once.Compile.Emit using (entry-owner)
open import Once.Adequacy.ArchCorrectness.Interface using (ArchSim)
open import Once.Adequacy.VCodeCorrect.Glue using (ArchTrK; ArchWfK)

-- ★ the theorem at a simulation, at another spelling of it and its backend, given both ends
-- (an equation of the pairs: matched at variables, so the two spellings are never unfolded)
tr-at : ∀ {B B′ : Backend} (A : ArchSim entry-owner B) (A′ : ArchSim entry-owner B′)
      → _≡_ {A = Σ Backend (ArchSim entry-owner)} (B , A) (B′ , A′)
      → (k : ℕ) → ArchTrK A k → ArchTrK A′ k
tr-at A A′ refl k t = t

-- …and its assembler's check
wf-at : ∀ {B B′ : Backend} (A : ArchSim entry-owner B) (A′ : ArchSim entry-owner B′)
      → _≡_ {A = Σ Backend (ArchSim entry-owner)} (B , A) (B′ , A′)
      → (k : ℕ) → ArchWfK A k → ArchWfK A′ k
wf-at A A′ refl k w = w
