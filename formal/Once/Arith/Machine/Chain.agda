-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Arith.Machine.Chain — D628 (plan 0.159): an `Int` arith body as a CHAIN, its first operand then
-- `+`/`−` of one operand each (`((a + b) − c) + 1`). An operand is an input word (the leaf's word
-- index, `flat-off`) or a small non-negative literal (one the arch's instructions hold as an operand). A chain is what a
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
open import Once.Arith.Machine.IR using (MArithIR; alit; ainput; aadd; asub; amul)
open import Once.SigOp.Info using (SigOpSem; blockV)

-- D762: `*` (the low word of the product, wrapping as `Once.Spec.Word`'s `⊗`)
data COp : Set where
  cadd csub cmul : COp

-- an operand: input word `i`, or the literal `n` (below the arch's immediate bound `lim`: what one of
-- its instructions holds as an operand; x86-64 `RegSigop.imm32-bound`)
data Leaf : Set where
  lword : ℕ → Leaf
  limm  : ℕ → Leaf

record Chain : Set where
  constructor chain
  field
    first : Leaf
    rest  : List (COp × Leaf)

leafOf : ∀ {sh} → ℕ → MArithIR sh NInt → Maybe Leaf
leafOf lim (ainput p)    = just (lword (flat-off p))
leafOf lim (alit (+_ n)) = if n <ᵇ lim then just (limm n) else nothing
{-# CATCHALL #-}
leafOf lim _             = nothing

snoc : COp → Maybe Chain → Maybe Leaf → Maybe Chain
snoc o (just (chain f r)) (just l) = just (chain f (r ++ (o , l) ∷ []))
{-# CATCHALL #-}
snoc o _                  _        = nothing

leafChain : Maybe Leaf → Maybe Chain
leafChain (just l) = just (chain l [])
leafChain nothing  = nothing

chainOf : ∀ {sh} → ℕ → MArithIR sh NInt → Maybe Chain
chainOf lim (aadd x y) = snoc cadd (chainOf lim x) (leafOf lim y)
chainOf lim (asub x y) = snoc csub (chainOf lim x) (leafOf lim y)
chainOf lim (amul x y) = snoc cmul (chainOf lim x) (leafOf lim y)
{-# CATCHALL #-}
chainOf lim e          = leafChain (leafOf lim e)

-- ★ a SigOp's chain (at the arch's immediate bound `lim`): an `Int` block's body that is one
chainSem : ∀ {A B} → ℕ → SigOpSem A B → Maybe Chain
chainSem lim (blockV {n = NInt} e _ _) = chainOf lim e
{-# CATCHALL #-}
chainSem lim _ = nothing
