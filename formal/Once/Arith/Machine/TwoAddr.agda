-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Arith.Machine.TwoAddr — D636 (plan 0.159): a CHAIN (`Arith.Machine.Chain`) on a TWO-ADDRESS
-- machine, generic over the arch (`TwoAddrArch`: its registers, operands, `mov`/`add`/`sub`, its
-- spare register, its immediate bound). A register SigOp (`SMCore.r-sigop si as d`) whose body is a
-- chain: `mov first, T; add/sub operand, T …`, `T` the answer's register `d`, or the spare when a later
-- operand reads `d` (then `mov spare, d`). A two-operand `+` whose second operand is in `d` is swapped
-- (`y + x`: one instruction). Each x86 instantiates it (`Target/X86-64/RegSigop`, `X86-32/RegSigop`).
-- OUTSIDE THE PROOF until T3.
------------------------------------------------------------------------

module Once.Arith.Machine.TwoAddr where

open import Data.Nat using (ℕ; zero; suc)
open import Data.Bool using (Bool; true; false; if_then_else_; _∨_; _∧_; not)
open import Data.List using (List; []; _∷_; _++_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (_×_; _,_)
open import Once.SigOp.Info using (SigOpInfo; module SigOpInfo)
open import Once.Arith.Machine.Chain using (Chain; chain; COp; cadd; csub; Leaf; lword; limm; chainSem)

record TwoAddrArch : Set₁ where
  field
    Reg Opnd Ins : Set
    eqR       : Reg → Reg → Bool
    regO      : Reg → Opnd
    immO      : ℕ → Opnd
    -- an operand's register, if it is one; does it read register `d` (a word in memory: its base)
    regOf     : Opnd → Maybe Reg
    readsO    : Opnd → Reg → Bool
    -- `ins dst src`
    movI addI subI : Opnd → Opnd → Ins
    -- no code: the emitter gives no other body (`inline?`)
    trapI     : Ins
    -- the register a chain is formed in when its answer's register is read by a later operand (no
    -- role's: none of the operands names it)
    spare     : Reg
    -- the literals one of its instructions holds as an operand
    imm-bound : ℕ

module TwoAddr (A : TwoAddrArch) where
  open TwoAddrArch A

  -- operand `i` (`spare` past them: no chain names one, `chainSem` reads the block's own leaves)
  nth : List Opnd → ℕ → Opnd
  nth []       i       = regO spare
  nth (o ∷ os) zero    = o
  nth (o ∷ os) (suc i) = nth os i

  opnd : List Opnd → Leaf → Opnd
  opnd rs (lword i) = nth rs i
  opnd rs (limm n)  = immO n

  readsL : List Opnd → Reg → Leaf → Bool
  readsL rs d (lword i) = readsO (nth rs i) d
  readsL rs d (limm n)  = false

  readsR : List Opnd → Reg → List (COp × Leaf) → Bool
  readsR rs d []             = false
  readsR rs d ((_ , l) ∷ os) = readsL rs d l ∨ readsR rs d os

  -- `x + y` with `y` in `d` (and `x` not): `y + x`, so the sum is formed in place
  swap : List Opnd → Reg → Chain → Chain
  swap rs d (chain f ((cadd , l) ∷ [])) =
    if readsL rs d l ∧ not (readsL rs d f) then chain l ((cadd , f) ∷ []) else chain f ((cadd , l) ∷ [])
  {-# CATCHALL #-}
  swap rs d c = c

  movReg : Reg → Maybe Reg → Opnd → List Ins
  movReg t (just r) o = if eqR r t then [] else movI (regO t) o ∷ []
  movReg t nothing  o = movI (regO t) o ∷ []

  movIn : Reg → Opnd → List Ins
  movIn t o = movReg t (regOf o) o

  opsCode : List Opnd → Reg → List (COp × Leaf) → List Ins
  opsCode rs t []                = []
  opsCode rs t ((cadd , l) ∷ os) = addI (regO t) (opnd rs l) ∷ opsCode rs t os
  opsCode rs t ((csub , l) ∷ os) = subI (regO t) (opnd rs l) ∷ opsCode rs t os

  -- the chain into `t`, then `t` into `d`
  chainInto : List Opnd → Reg → Reg → Chain → List Ins
  chainInto rs d t (chain f os) = movIn t (opnd rs f) ++ opsCode rs t os ++ movIn d (regO t)

  chainSwapped : List Opnd → Reg → Chain → List Ins
  chainSwapped rs d (chain f os) = chainInto rs d (if readsR rs d os then spare else d) (chain f os)

  chainCode : List Opnd → Reg → Chain → List Ins
  chainCode rs d c = chainSwapped rs d (swap rs d c)

  -- ★ the SigOps the arch computes inline: a chain body
  isChain : Maybe Chain → Bool
  isChain (just _) = true
  isChain nothing  = false

  inline? : ∀ {A B} → SigOpInfo A B → Bool
  inline? si = isChain (chainSem imm-bound (SigOpInfo.sem si))

  codeOr : List Opnd → Reg → Maybe Chain → List Ins
  codeOr rs d (just c) = chainCode rs d c
  codeOr rs d nothing  = trapI ∷ []

  -- ★ the lowering
  rsigop : ∀ {A B} → SigOpInfo A B → List Opnd → Reg → List Ins
  rsigop si rs d = codeOr rs d (chainSem imm-bound (SigOpInfo.sem si))
