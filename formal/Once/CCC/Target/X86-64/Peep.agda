-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Target.X86-64.Peep — x86-64's facts for `Peephole` (plan 0.159): `add`/`sub` set ZF from the word they
-- write (`Semantics.updateFlags`), `mov` and `lea` leave the flags.
------------------------------------------------------------------------

module Once.CCC.Target.X86-64.Peep where

open import Data.Bool using (Bool; true; false; _∧_; not; if_then_else_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; _+_; _<ᵇ_)
open import Once.CCC.Target.X86-64.Syntax
open import Once.CCC.Target.X86-64.RegSigop using (eqR; imm32-bound)
open import Once.CCC.Target.Peephole using (PeepArch; module Peep)
open import Once.Target.X86-64.PhysReg using (Reg)

sets : Instr → Maybe Reg
sets (add (reg d) _) = just d
sets (sub (reg d) _) = just d
{-# CATCHALL #-}
sets i               = nothing

tests : Instr → Maybe Reg
tests (cmp (reg r) (imm 0))  = just r
tests (test (reg r) (reg q)) = if eqR r q then just r else nothing
{-# CATCHALL #-}
tests i                      = nothing

zOnly : Instr → Bool
zOnly (je _)        = true
zOnly (jne _)       = true
zOnly (jcc cc-e _)  = true
zOnly (jcc cc-ne _) = true
{-# CATCHALL #-}
zOnly i             = false

keeps : Reg → Instr → Bool
keeps r (mov (reg d) _)     = not (eqR d r)
keeps r (mov (mem _) _)     = true
keeps r (lea d _)           = not (eqR d r)
keeps r (leax d _ _ _ _)    = not (eqR d r)
keeps r (leai d _ _)        = not (eqR d r)
{-# CATCHALL #-}
keeps r i                   = false

fuse : Instr → Instr → Maybe Instr
fuse (leax d b i s k) (add (reg q) (imm n)) =
  if eqR d q ∧ (k + n <ᵇ imm32-bound) then just (leax d b i s (k + n)) else nothing
{-# CATCHALL #-}
fuse i j = nothing

arch : PeepArch
arch = record { Reg = Reg ; Ins = Instr ; sameR = eqR ; sets = sets ; tests = tests ; zOnly = zOnly ; keeps = keeps ; fuse = fuse }

peep : Program → Program
peep = Peep.peep arch
