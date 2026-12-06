-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Target.X86-64.RegSigop — D628 (plan 0.159): a register-operand SigOp (`SMCore.r-sigop si
-- as d`) on x86-64. Its argument's words are the registers `as`, its answer goes to `d`; every other
-- register keeps its word. OUTSIDE THE PROOF until T3 (`--vcode` alone emits it).
--
--   * a CHAIN body (`Arith.Machine.Chain`) inline: `mov first, T; add/sub operand, T …`, `T` the
--     answer's register, or `r8` (the arith blocks' own, no role's) when a later operand reads it
--     (then `mov r8, d`). A two-operand `+` whose second operand is in `d` is swapped: `fst p + snd p`
--     with the sum where `snd p` was is `addq first, d`, one instruction.
--   * any other body: the block's call, its argument as a block expects it (a scalar in `rdi`, a
--     compound pushed, `rdi` at it), `rdi` and `rax` kept around it (an arith block keeps the Gp
--     registers: `ArithFrame.block-ccc`).
------------------------------------------------------------------------

module Once.CCC.Target.X86-64.RegSigop where

open import Data.Nat using (ℕ; zero; suc; _*_)
open import Data.Bool using (Bool; true; false; if_then_else_; _∨_; _∧_; not)
open import Data.List using (List; []; _∷_; _++_; length; reverse; map)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (_×_; _,_)
open import Data.String using (String) renaming (_==_ to _==ˢ_)
open import Once.Spec.Type using (Base; b-Int; b-Float; b-Unit; b-*; ∅ₖ)
open import Once.SigOp.Info using (SigOpInfo; module SigOpInfo)
open import Once.Target.Symbol using (once-symbol-path)
open import Once.Arith.Machine.Chain using (Chain; chain; COp; cadd; csub; Leaf; lword; limm; chainSem)
open import Once.CCC.Target.X86-64.Syntax
open import Once.Target.X86-64.PhysReg using (Reg; rax; rdi; rsp; r8; showReg)

eqR : Reg → Reg → Bool
eqR a b = showReg a ==ˢ showReg b

-- operand `i`'s register (`r8` past them: no chain names one, `chainSem` reads the block's own leaves)
nth : List Reg → ℕ → Reg
nth []       i       = r8
nth (r ∷ rs) zero    = r
nth (r ∷ rs) (suc i) = nth rs i

opnd : List Reg → Leaf → Operand
opnd rs (lword i) = reg (nth rs i)
opnd rs (limm n)  = imm n

-- does an operand read register `d`
readsL : List Reg → Reg → Leaf → Bool
readsL rs d (lword i) = eqR (nth rs i) d
readsL rs d (limm n)  = false

readsR : List Reg → Reg → List (COp × Leaf) → Bool
readsR rs d []             = false
readsR rs d ((_ , l) ∷ os) = readsL rs d l ∨ readsR rs d os

-- `x + y` with `y` in `d` (and `x` not): `y + x`, so the sum is formed in place
swap : List Reg → Reg → Chain → Chain
swap rs d (chain f ((cadd , l) ∷ [])) =
  if readsL rs d l ∧ not (readsL rs d f) then chain l ((cadd , f) ∷ []) else chain f ((cadd , l) ∷ [])
{-# CATCHALL #-}
swap rs d c = c

movIn : Reg → Operand → Program
movIn t (reg r) = if eqR r t then [] else mov (reg t) (reg r) ∷ []
{-# CATCHALL #-}
movIn t o       = mov (reg t) o ∷ []

opsCode : List Reg → Reg → List (COp × Leaf) → Program
opsCode rs t []                = []
opsCode rs t ((cadd , l) ∷ os) = add (reg t) (opnd rs l) ∷ opsCode rs t os
opsCode rs t ((csub , l) ∷ os) = sub (reg t) (opnd rs l) ∷ opsCode rs t os

-- the chain into `t`, then `t` into `d`
chainInto : List Reg → Reg → Reg → Chain → Program
chainInto rs d t (chain f os) = movIn t (opnd rs f) ++ opsCode rs t os ++ movIn d (reg t)

chainCode : List Reg → Reg → Chain → Program
chainCode rs d c = chainSwapped rs d (swap rs d c)
  where
    chainSwapped : List Reg → Reg → Chain → Program
    chainSwapped rs d (chain f os) = chainInto rs d (if readsR rs d os then r8 else d) (chain f os)

-- the block's call: is its argument a scalar (in `rdi` itself) or a compound (behind it)
scalar : ∀ {A} → Base ∅ₖ A → Bool
scalar b-Int   = true
scalar b-Float = true
scalar b-Unit  = true
{-# CATCHALL #-}
scalar _       = false

pushes : List Reg → Program
pushes rs = map (λ r → push (reg r)) (reverse rs)

argIn : Bool → List Reg → Program
argIn true  []       = []
argIn true  (r ∷ _)  = movIn rdi (reg r)
argIn false rs       = pushes rs ++ mov (reg rdi) (reg rsp) ∷ []

argOut : Bool → List Reg → Program
argOut true  rs = []
argOut false rs = add (reg rsp) (imm (8 * length rs)) ∷ []

-- (`rax` kept unless it is the answer's register; `rdi` always)
callCode : String → Bool → List Reg → Reg → Program
callCode sym sc rs d =
  (if eqR d rax then [] else push (reg rax) ∷ []) ++ push (reg rdi) ∷ argIn sc rs ++ call-sym sym ∷ argOut sc rs
  ++ pop rdi ∷ (if eqR d rax then [] else mov (reg d) (reg rax) ∷ pop rax ∷ [])

codeOr : String → Bool → List Reg → Reg → Maybe Chain → Program
codeOr sym sc rs d (just c) = chainCode rs d c
codeOr sym sc rs d nothing  = callCode sym sc rs d

-- ★ the lowering
rsigop-x86 : ∀ {A B} → SigOpInfo A B → List Reg → Reg → Program
rsigop-x86 si rs d =
  codeOr (once-symbol-path (SigOpInfo.name si)) (scalar (SigOpInfo.baseA si)) rs d (chainSem (SigOpInfo.sem si))
