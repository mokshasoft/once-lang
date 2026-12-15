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

open import Data.Nat using (zero; suc; ℕ; _<ᵇ_)
open import Data.Bool using (Bool; true; false; if_then_else_; _∧_)
open import Data.Integer using (ℤ; +_)
open import Data.List using (List; []; _∷_; _++_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (_×_; _,_)
open import Once.Arith.Type using (NInt)
open import Once.Arith.Machine.Shape using (flat-off)
open import Once.Arith.Machine.IR using (MArithIR; alit; ainput; aadd; asub; amul; adiv; amod; acmp)
open import Once.Arith.CmpOp using (CmpOp)
open import Once.SigOp.Info using (SigOpSem; blockV)

-- D762: `*` (the low word of the product, wrapping as `Once.Spec.Word`'s `⊗`)
data COp : Set where
  cadd csub cmul : COp
  -- PROTOTYPE (cata roadmap step 4, plan 0.165 step 3): `/`, `%` by a literal divisor ≥ 1 (D055's guard cases,
  -- 0 and −1, cannot arise: the arch's sequence is a bare divide)
  cdiv crem : COp
  -- PROTOTYPE (cata roadmap step 4, plan 0.165 step 1): the compare's 0/1 word (`acmp`), in registers (x86
  -- `cmp; setcc; movzx`, riscv `slt`/`sltiu`/`xori`)
  ccmp : CmpOp → COp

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

-- (prototype: `ls` the operands known to be literals, by input word; a literal operand is a literal leaf)
leafOf : ∀ {sh} → ℕ → (ℕ → Maybe ℕ) → MArithIR sh NInt → Maybe Leaf
leafIn : ℕ → ℕ → Maybe ℕ → Maybe Leaf
leafOf lim ls (ainput p)    = leafIn lim (flat-off p) (ls (flat-off p))
leafOf lim ls (alit (+_ n)) = if n <ᵇ lim then just (limm n) else nothing
{-# CATCHALL #-}
leafOf lim ls _             = nothing
leafIn lim i (just n) = if n <ᵇ lim then just (limm n) else just (lword i)
leafIn lim i nothing  = just (lword i)

snoc : COp → Maybe Chain → Maybe Leaf → Maybe Chain
snoc o (just (chain f r)) (just l) = just (chain f (r ++ (o , l) ∷ []))
{-# CATCHALL #-}
snoc o _                  _        = nothing

-- a chain whose every divisor is a literal ≥ 1 (D055's guard cases cannot arise: a bare divide is exact)
safeLf : Leaf → Bool
safeLf (limm (suc _)) = true
safeLf (limm zero)    = false
safeLf (lword _)      = false

safeL : List (COp × Leaf) → Bool
safeL []                = true
safeL ((cdiv , l) ∷ os) = safeLf l ∧ safeL os
safeL ((crem , l) ∷ os) = safeLf l ∧ safeL os
safeL ((cadd , _) ∷ os) = safeL os
safeL ((csub , _) ∷ os) = safeL os
safeL ((cmul , _) ∷ os) = safeL os
safeL ((ccmp _ , _) ∷ os) = safeL os

safeDiv : Maybe Chain → Bool
safeDiv (just (chain f os)) = safeL os
safeDiv nothing             = false

leafChain : Maybe Leaf → Maybe Chain
leafChain (just l) = just (chain l [])
leafChain nothing  = nothing

chainOf : ∀ {sh} → ℕ → (ℕ → Maybe ℕ) → MArithIR sh NInt → Maybe Chain
chainOf lim ls (aadd x y) = snoc cadd (chainOf lim ls x) (leafOf lim ls y)
chainOf lim ls (asub x y) = snoc csub (chainOf lim ls x) (leafOf lim ls y)
chainOf lim ls (amul x y) = snoc cmul (chainOf lim ls x) (leafOf lim ls y)
chainOf lim ls (adiv x y) = snoc cdiv (chainOf lim ls x) (leafOf lim ls y)
chainOf lim ls (amod x y) = snoc crem (chainOf lim ls x) (leafOf lim ls y)
chainOf lim ls (acmp o x y) = snoc (ccmp o) (chainOf lim ls x) (leafOf lim ls y)
{-# CATCHALL #-}
chainOf lim ls e          = leafChain (leafOf lim ls e)

-- ★ a SigOp's chain (at the arch's immediate bound `lim`, the literal operands `ls`): an `Int` block's body that is one
chainSemL : ∀ {A B} → ℕ → (ℕ → Maybe ℕ) → SigOpSem A B → Maybe Chain
chainSemL lim ls (blockV {n = NInt} e _ _) = chainOf lim ls e
{-# CATCHALL #-}
chainSemL lim ls _ = nothing

chainSem : ∀ {A B} → ℕ → SigOpSem A B → Maybe Chain
chainSem lim = chainSemL lim (λ _ → nothing)

-- (plan 0.159 build-proto, decision b) a chain that divides: on a two-address machine whose divide has fixed
-- registers (x86's `idiv`), its code uses them, so the target's register SigOp kills them (`RegOps.rkill`)
divL : List (COp × Leaf) → Bool
divL []                 = false
divL ((cdiv , _) ∷ os)   = true
divL ((crem , _) ∷ os)   = true
divL ((cadd , _) ∷ os)   = divL os
divL ((csub , _) ∷ os)   = divL os
divL ((cmul , _) ∷ os)   = divL os
divL ((ccmp _ , _) ∷ os) = divL os

divides : Maybe Chain → Bool
divides (just (chain f os)) = divL os
divides nothing             = false
