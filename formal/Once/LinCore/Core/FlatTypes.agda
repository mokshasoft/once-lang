-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.Core.FlatTypes (was `Flat`, T4b) — plan 0.146 A12: the FLAT types a SigOp takes and answers.
--
-- The Spec's `Spec.Signature.BTy` (`unit void int float * +`), over a set of
-- base words: what crosses the boundary to an Interpretation is a flat value,
-- with the layout `Spec.ABI` gives it. A SigOp answering `void` halts.
--
-- It has no parameters, so the core's modules can take a signature over it.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

module Once.LinCore.Core.FlatTypes where

open import Data.Empty using (⊥)
open import Data.Unit using (⊤)
open import Data.Product using (_×_)
open import Data.Sum using (_⊎_)
open import Once.Spec.Word using (Carrier)
open import Data.Integer using (ℤ)
open import Once.Spec.Float.Decimal using (Decimal)

infixr 40 _f+_
infixr 50 _f*_

data FTy (B : Set) : Set where
  funit fvoid : FTy B
  fw          : B → FTy B          -- a base word (`int`, `float`)
  _f*_ _f+_   : FTy B → FTy B → FTy B

-- its values, given what a base word is
⟦_⟧F : ∀ {B} → (B → Set) → FTy B → Set
⟦ m ⟧F funit    = ⊤
⟦ m ⟧F fvoid    = ⊥
⟦ m ⟧F (fw b)   = m b
⟦ m ⟧F (a f* b) = ⟦ m ⟧F a × ⟦ m ⟧F b
⟦ m ⟧F (a f+ b) = ⟦ m ⟧F a ⊎ ⟦ m ⟧F b

-- ★ B1.2: the core's base words, master's `Int` and `Float`
data Base : Set where
  int float : Base

⟦_⟧b : Base → Set
⟦ int ⟧b   = Carrier
⟦ float ⟧b = Carrier

-- ★ D452: a literal's PAYLOAD, source syntax (D113, master's `LitPayload`): it becomes bits only at a format
Lit : Base → Set
Lit int   = ℤ
Lit float = Decimal
