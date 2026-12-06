-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Arith.Machine.ThreeAddr — D637 (plan 0.159 T4): a CHAIN (`Arith.Machine.Chain`) on a
-- THREE-ADDRESS load/store machine, generic over the arch (`ThreeAddrArch`: its registers, `add`/`sub`
-- of registers and of an immediate, `li`, `mv`, its spare register, its immediate bound). The operands
-- are registers (no word in memory: `RegOps.mem-opnd` is false on such an arch). The chain is formed in
-- `T`: its first instruction combines the first two leaves (`add T, a, b`: a two-leaf chain is one
-- instruction), each further leaf one more. `T` is the answer's register `d`, or the spare when an
-- instruction after the first reads `d` (then `mv d, spare`). riscv64 instantiates it
-- (`Target/RiscV64/RegSigop`). OUTSIDE THE PROOF until T3.
------------------------------------------------------------------------

module Once.Arith.Machine.ThreeAddr where

open import Data.Nat using (ℕ; zero; suc)
open import Data.Bool using (Bool; true; false; if_then_else_; _∨_)
open import Data.List using (List; []; _∷_; _++_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (_×_; _,_)
open import Once.SigOp.Info using (SigOpInfo; module SigOpInfo)
open import Once.Arith.Machine.Chain using (Chain; chain; COp; cadd; csub; Leaf; lword; limm; chainSem)

record ThreeAddrArch : Set₁ where
  field
    Reg Ins   : Set
    eqR       : Reg → Reg → Bool
    -- `ins d a b`: `d := a ∘ b`; `ins d a n`: `d := a ∘ n` (`n` below `imm-bound`)
    addR subR : Reg → Reg → Reg → Ins
    addN subN : Reg → Reg → ℕ → Ins
    liN       : Reg → ℕ → Ins
    mvR       : Reg → Reg → Ins
    -- no code: the emitter gives no other body (`inline?`)
    trapI     : Ins
    -- the register a chain is formed in when a later instruction reads the answer's register (no
    -- role's: none of the operands names it)
    spare     : Reg
    -- the literals one of its instructions holds as an operand
    imm-bound : ℕ

module ThreeAddr (A : ThreeAddrArch) where
  open ThreeAddrArch A

  -- operand `i` (`spare` past them: no chain names one, `chainSem` reads the block's own leaves)
  nth : List Reg → ℕ → Reg
  nth []       i       = spare
  nth (r ∷ rs) zero    = r
  nth (r ∷ rs) (suc i) = nth rs i

  readsL : List Reg → Reg → Leaf → Bool
  readsL rs d (lword i) = eqR (nth rs i) d
  readsL rs d (limm n)  = false

  readsR : List Reg → Reg → List (COp × Leaf) → Bool
  readsR rs d []             = false
  readsR rs d ((_ , l) ∷ os) = readsL rs d l ∨ readsR rs d os

  -- `t := a ∘ l`
  opOn : List Reg → Reg → Reg → COp × Leaf → Ins
  opOn rs t a (cadd , lword i) = addR t a (nth rs i)
  opOn rs t a (cadd , limm n)  = addN t a n
  opOn rs t a (csub , lword i) = subR t a (nth rs i)
  opOn rs t a (csub , limm n)  = subN t a n

  opsOn : List Reg → Reg → List (COp × Leaf) → List Ins
  opsOn rs t []       = []
  opsOn rs t (o ∷ os) = opOn rs t t o ∷ opsOn rs t os

  mvIn : Reg → Reg → List Ins
  mvIn t a = if eqR a t then [] else mvR t a ∷ []

  -- the chain into `t` (the first leaf a register: it and the next leaf in one instruction)
  firstC : List Reg → Reg → Leaf → List (COp × Leaf) → List Ins
  firstC rs t (lword i) []       = mvIn t (nth rs i)
  firstC rs t (lword i) (o ∷ os) = opOn rs t (nth rs i) o ∷ opsOn rs t os
  firstC rs t (limm n)  os       = liN t n ∷ opsOn rs t os

  -- what the instructions after the first read
  laterR : List Reg → Reg → Leaf → List (COp × Leaf) → Bool
  laterR rs d (lword i) []       = false
  laterR rs d (lword i) (o ∷ os) = readsR rs d os
  laterR rs d (limm n)  os       = readsR rs d os

  chainInto : List Reg → Reg → Reg → Chain → List Ins
  chainInto rs d t (chain f os) = firstC rs t f os ++ mvIn d t

  chainCode : List Reg → Reg → Chain → List Ins
  chainCode rs d (chain f os) = chainInto rs d (if laterR rs d f os then spare else d) (chain f os)

  -- ★ the SigOps the arch computes inline: a chain body
  isChain : Maybe Chain → Bool
  isChain (just _) = true
  isChain nothing  = false

  inline? : ∀ {A B} → SigOpInfo A B → Bool
  inline? si = isChain (chainSem imm-bound (SigOpInfo.sem si))

  codeOr : List Reg → Reg → Maybe Chain → List Ins
  codeOr rs d (just c) = chainCode rs d c
  codeOr rs d nothing  = trapI ∷ []

  -- ★ the lowering
  rsigop : ∀ {A B} → SigOpInfo A B → List Reg → Reg → List Ins
  rsigop si rs d = codeOr rs d (chainSem imm-bound (SigOpInfo.sem si))
