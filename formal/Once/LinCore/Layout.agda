-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.Layout — plan 0.146 B1.4b, part 2: the image's words (D435).
--
-- * A value is words: a flat value its `Spec.ABI` words (`wsz`: `Unit` none,
--   a scalar one, a pair its two in order, a sum its tag and its payload
--   padded to the larger side); a tagged closure its environment's; a μ
--   node, a closure, a ν one word, the address of its cell.
-- * A shape's words: its environment's (`envW`), its operand stack's (`opW`).
--   (The slot lowering's frame, `peak`/`Frame`/`frameOf`, went with it, plan 0.159 T5.)
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _∸_; _⊔_)
open import Data.List using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
import Data.List.Relation.Unary.Any as Any
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Once.Spec.Numerics using (TargetNum)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.Layout
  (fmt : TargetNum)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.Core.FlatTypes using (Base)
open import Once.LinCore.Image.Configurations fmt bw using (Sh; _∣_)
open import Once.LinCore.Core.Values fmt bw using (wsz)

------------------------------------------------------------------------
-- 1. WORDS.
------------------------------------------------------------------------

-- a value's words (D435; `Spec.ABI.words` on the flat types): `Core.Values.wsz` (D471)

-- a stack's words
ws : List LTy → ℕ
ws []       = 0
ws (A ∷ As) = wsz A + ws As

-- ★ D520: an environment entry's offset (the entries below it, in words)
eoff : ∀ {T Es} → T ∈ Es → ℕ
eoff (Any.here {xs = Es} _) = ws Es
eoff (Any.there q)          = eoff q

-- a shape's: its environment's, its operand stack's
envW : Sh → ℕ
envW (Es ∣ S) = ws Es

opW : Sh → ℕ
opW (Es ∣ S) = ws S

-- a shape's words, both regions
at : Sh → ℕ × ℕ
at sh = envW sh , opW sh
