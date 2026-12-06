-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Arith.Machine.Chain — D628 (plan 0.159): an `Int` arith body as a CHAIN, its first operand then
-- `+`/`−` of one operand each (`((a + b) − c) + 1`). An operand is an input word (the leaf's word
-- index, `flat-off`) or a small non-negative literal (one a 32-bit immediate holds). A chain is what a
-- two-address machine computes in place, one instruction per operand, so an arch lowers a register-
-- operand SigOp (`SMCore.r-sigop`) whose body is one inline; any other body it lowers as the block's call.
-- Arch-generic: each arch reads the same chain.
------------------------------------------------------------------------

module Once.Arith.Machine.Chain where

open import Data.Nat using (ℕ; _<ᵇ_)
open import Data.Integer using (ℤ; +_)
open import Data.Bool using (if_then_else_)
open import Data.List using (List; []; _∷_; _++_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (_×_; _,_)
open import Once.Arith.Type using (NInt)
open import Once.Arith.Machine.Shape using (flat-off)
open import Once.Arith.Machine.IR using (MArithIR; alit; ainput; aadd; asub)
open import Once.SigOp.Info using (SigOpSem; blockV)

data COp : Set where
  cadd csub : COp

-- an operand: input word `i`, or the literal `n`
data Leaf : Set where
  lword : ℕ → Leaf
  limm  : ℕ → Leaf

record Chain : Set where
  constructor chain
  field
    first : Leaf
    rest  : List (COp × Leaf)

-- the literals a 32-bit sign-extended immediate holds, non-negative
immMax : ℕ
immMax = 2147483648

leafOf : ∀ {sh} → MArithIR sh NInt → Maybe Leaf
leafOf (ainput p)    = just (lword (flat-off p))
leafOf (alit (+_ n)) = if n <ᵇ immMax then just (limm n) else nothing
{-# CATCHALL #-}
leafOf _             = nothing

snoc : COp → Maybe Chain → Maybe Leaf → Maybe Chain
snoc o (just (chain f r)) (just l) = just (chain f (r ++ (o , l) ∷ []))
{-# CATCHALL #-}
snoc o _                  _        = nothing

leafChain : Maybe Leaf → Maybe Chain
leafChain (just l) = just (chain l [])
leafChain nothing  = nothing

chainOf : ∀ {sh} → MArithIR sh NInt → Maybe Chain
chainOf (aadd x y) = snoc cadd (chainOf x) (leafOf y)
chainOf (asub x y) = snoc csub (chainOf x) (leafOf y)
{-# CATCHALL #-}
chainOf e          = leafChain (leafOf e)

-- ★ a SigOp's chain: an `Int` block's body that is one
chainSem : ∀ {A B} → SigOpSem A B → Maybe Chain
chainSem (blockV {n = NInt} e _ _) = chainOf e
{-# CATCHALL #-}
chainSem _ = nothing
