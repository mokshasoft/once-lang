-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Target.X86-64.Peephole — PROTOTYPE (plan 0.159, the build loop): a `cmp $0, r` after an
-- `add`/`sub` into `r`, before a jump on ZF alone (`je`/`jne`, `jcc` e/ne), is dropped — the arithmetic
-- set ZF from the same result (`Semantics.updateFlags`), the loop's `dec; jnz`.
------------------------------------------------------------------------

module Once.CCC.Target.X86-64.Peephole where

open import Data.Bool using (Bool; true; false; _∧_; _∨_; if_then_else_)
open import Data.List using (List; []; _∷_)
open import Data.String using (_==_)
open import Once.CCC.Target.X86-64.Syntax
open import Once.Target.X86-64.PhysReg using (Reg; showReg)

sameR : Reg → Reg → Bool
sameR r s = showReg r == showReg s

-- an instruction whose ZF is its register `r`'s new word being 0
setsZ : Reg → Instr → Bool
setsZ r (add (reg d) _) = sameR r d
setsZ r (sub (reg d) _) = sameR r d
{-# CATCHALL #-}
setsZ r i = false

zOnly : Instr → Bool
zOnly (je _)        = true
zOnly (jne _)       = true
zOnly (jcc cc-e _)  = true
zOnly (jcc cc-ne _) = true
{-# CATCHALL #-}
zOnly i = false

isZero : Operand → Bool
isZero (imm 0) = true
{-# CATCHALL #-}
isZero o = false

-- (the walk holds the instruction before: a `cmp` is kept or dropped by it and the one after)
peepW : Instr → Program → Program
peepW p (cmp (reg r) z ∷ j ∷ rest) =
  if setsZ r p ∧ isZero z ∧ zOnly j then p ∷ peepW j rest else p ∷ peepW (cmp (reg r) z) (j ∷ rest)
{-# CATCHALL #-}
peepW p (i ∷ rest) = p ∷ peepW i rest
peepW p []         = p ∷ []

peep : Program → Program
peep (i ∷ rest) = peepW i rest
peep []         = []
