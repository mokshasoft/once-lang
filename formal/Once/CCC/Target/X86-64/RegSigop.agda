-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Target.X86-64.RegSigop — D628 (plan 0.159): a register-operand SigOp (`SMCore.r-sigop si
-- as d`) on x86-64. Its argument's words are the operands `as` (D635: a register, or a word in memory,
-- `k(r)`: an ALU instruction's source), its answer goes to `d`; every other register keeps its word.
-- OUTSIDE THE PROOF until T3 (`--vcode` alone emits it).
--
--   * a CHAIN body (`Arith.Machine.Chain`) inline: `mov first, T; add/sub operand, T …`, `T` the
--     answer's register, or `r8` (the arith blocks' own, no role's) when a later operand reads it
--     (then `mov r8, d`). A two-operand `+` whose second operand is in `d` is swapped: `fst p + snd p`
--     with the sum where `snd p` was is `addq first, d`, one instruction.
--   * no other body: the backend admits only chains (`rsigop-inline?`, `Backend.inline-op`); the
--     emitter passes any other SigOp through the buffer to the block's call, as before.
------------------------------------------------------------------------

module Once.CCC.Target.X86-64.RegSigop where

open import Data.Nat using (ℕ; zero; suc)
open import Data.Bool using (Bool; true; false; if_then_else_; _∨_; _∧_; not)
open import Data.List using (List; []; _∷_; _++_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (_×_; _,_)
import Data.String
open import Once.SigOp.Info using (SigOpInfo; module SigOpInfo)
open import Once.CCC.Machine.SMCore using (RegOps)
open import Once.Arith.Machine.Chain using (Chain; chain; COp; cadd; csub; Leaf; lword; limm; chainSem)
open import Once.CCC.Target.X86-64.Syntax
open import Once.Target.X86-64.PhysReg using (Reg; r8; showReg)

-- the literals an x86-64 ALU instruction holds as its operand: a 32-bit immediate, sign-extended, so
-- the non-negative ones below 2^31
imm32-bound : ℕ
imm32-bound = 2147483648

eqR : Reg → Reg → Bool
eqR a b = Data.String._==_ (showReg a) (showReg b)

-- operand `i` (`r8` past them: no chain names one, `chainSem` reads the block's own leaves)
nth : List Operand → ℕ → Operand
nth []       i       = reg r8
nth (o ∷ os) zero    = o
nth (o ∷ os) (suc i) = nth os i

opnd : List Operand → Leaf → Operand
opnd rs (lword i) = nth rs i
opnd rs (limm n)  = imm n

-- does an operand read register `d` (D635: a word in memory, through its base)
readsM : Mem → Reg → Bool
readsM (base r)       d = eqR r d
readsM (base+disp r _) d = eqR r d
{-# CATCHALL #-}
readsM m              d = false

readsO : Operand → Reg → Bool
readsO (reg r) d = eqR r d
readsO (mem m) d = readsM m d
readsO (imm _) d = false

readsL : List Operand → Reg → Leaf → Bool
readsL rs d (lword i) = readsO (nth rs i) d
readsL rs d (limm n)  = false

readsR : List Operand → Reg → List (COp × Leaf) → Bool
readsR rs d []             = false
readsR rs d ((_ , l) ∷ os) = readsL rs d l ∨ readsR rs d os

-- `x + y` with `y` in `d` (and `x` not): `y + x`, so the sum is formed in place
swap : List Operand → Reg → Chain → Chain
swap rs d (chain f ((cadd , l) ∷ [])) =
  if readsL rs d l ∧ not (readsL rs d f) then chain l ((cadd , f) ∷ []) else chain f ((cadd , l) ∷ [])
{-# CATCHALL #-}
swap rs d c = c

movIn : Reg → Operand → Program
movIn t (reg r) = if eqR r t then [] else mov (reg t) (reg r) ∷ []
{-# CATCHALL #-}
movIn t o       = mov (reg t) o ∷ []

opsCode : List Operand → Reg → List (COp × Leaf) → Program
opsCode rs t []                = []
opsCode rs t ((cadd , l) ∷ os) = add (reg t) (opnd rs l) ∷ opsCode rs t os
opsCode rs t ((csub , l) ∷ os) = sub (reg t) (opnd rs l) ∷ opsCode rs t os

-- the chain into `t`, then `t` into `d`
chainInto : List Operand → Reg → Reg → Chain → Program
chainInto rs d t (chain f os) = movIn t (opnd rs f) ++ opsCode rs t os ++ movIn d (reg t)

chainCode : List Operand → Reg → Chain → Program
chainCode rs d c = chainSwapped rs d (swap rs d c)
  where
    chainSwapped : List Operand → Reg → Chain → Program
    chainSwapped rs d (chain f os) = chainInto rs d (if readsR rs d os then r8 else d) (chain f os)

-- ★ the SigOps x86-64 computes inline (`Backend.inline-op`): a chain body
isChain : Maybe Chain → Bool
isChain (just _) = true
isChain nothing  = false

rsigop-inline? : ∀ {A B} → SigOpInfo A B → Bool
rsigop-inline? si = isChain (chainSem imm32-bound (SigOpInfo.sem si))

-- ★ D635: x86-64's register SigOps: the chains, an operand in a register or in memory
reg-ops : RegOps
reg-ops = record { inline = rsigop-inline? ; mem-opnd = true }

codeOr : List Operand → Reg → Maybe Chain → Program
codeOr rs d (just c) = chainCode rs d c
-- (none: `VEmit` emits `r-sigop` only for what `rsigop-inline?` admits)
codeOr rs d nothing  = ud2 ∷ []

-- ★ the lowering
rsigop-x86 : ∀ {A B} → SigOpInfo A B → List Operand → Reg → Program
rsigop-x86 si rs d = codeOr rs d (chainSem imm32-bound (SigOpInfo.sem si))
