-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Target.X86-64.PhysReg
--
-- The SINGLE x86-64 physical-register declaration, shared by the CCC
-- backend and the arith backend (Plan 0.55). Both machines "acquire"
-- their registers from this one type, and the `owner` partition makes
-- CCC/arith register disjointness DEFINITIONAL (a `refl`) rather than an
-- informal comment papered over by `x86-flat-from-obs`.
--
-- Partition (the 0.55 audit, corrected by plan 0.111 S0/S2.5, 2026-12-10,
-- against the emitted corpus of both paths):
--   * io   — rdi (Input1 / arith block input / an external call's
--            argument, `Once.Target.X86-64.ABI`), rax (Output / arith
--            result / an external call's answer). rdi is caller-saved: it
--            does not survive an external call (plan 0.111 S3a).
--   * ccc  — rbx rbp rsp r12 (closure ptr) r15 (frontier), all preserved
--            by the convention: the only registers whose values live
--            across an external call. rcx and rsi are owned here by
--            history but NEITHER path emits them (S0), so nothing of CCC's
--            sits in a caller-saved register at a call.
--   * arith— the arith block's working registers (r8 r9 r10 r11),
--            caller-saved, so the frameless block owes no callee-save. CCC
--            ALSO emits r11 (the room checks' scratch, `heap-code`/
--            `stack-code` in `CCC/Target/X86-64/AbstractToX86`) and r8 (the
--            r-sigop spare, `RegSigop`); the disjointness with `ccc` is of
--            roles (neither use is live across a block or a call), not of
--            emitted registers.
--   * free — rdx r13 r14 by role. Emitted nonetheless: r13 r14 are the
--            VCode lowering's general registers (`reg-for` in
--            `AbstractToX86`), rdx the arith division's scratch.
------------------------------------------------------------------------

module Once.Target.X86-64.PhysReg where

open import Data.String.Base using (String)

------------------------------------------------------------------------
-- The 16 general-purpose registers
------------------------------------------------------------------------

data Reg : Set where
  rax : Reg    -- Return value / accumulator
  rbx : Reg    -- Callee-saved (base)
  rcx : Reg    -- Fourth argument (Windows) / counter
  rdx : Reg    -- Third argument
  rsi : Reg    -- Second argument (source index)
  rdi : Reg    -- First argument (destination index)
  rbp : Reg    -- Frame pointer (callee-saved)
  rsp : Reg    -- Stack pointer
  r8  : Reg    -- Fifth argument
  r9  : Reg    -- Sixth argument
  r10 : Reg    -- Temporary
  r11 : Reg    -- Temporary
  r12 : Reg    -- Callee-saved (environment pointer for closures)
  r13 : Reg    -- Callee-saved
  r14 : Reg    -- Callee-saved
  r15 : Reg    -- Callee-saved

showReg : Reg → String
showReg rax = "%rax"
showReg rbx = "%rbx"
showReg rcx = "%rcx"
showReg rdx = "%rdx"
showReg rsi = "%rsi"
showReg rdi = "%rdi"
showReg rbp = "%rbp"
showReg rsp = "%rsp"
showReg r8  = "%r8"
showReg r9  = "%r9"
showReg r10 = "%r10"
showReg r11 = "%r11"
showReg r12 = "%r12"
showReg r13 = "%r13"
showReg r14 = "%r14"
showReg r15 = "%r15"

-- (plan 0.165 step 1 PROTOTYPE) a register's low byte (`setcc`'s destination)
showReg8 : Reg → String
showReg8 rax = "%al"
showReg8 rbx = "%bl"
showReg8 rcx = "%cl"
showReg8 rdx = "%dl"
showReg8 rsi = "%sil"
showReg8 rdi = "%dil"
showReg8 rbp = "%bpl"
showReg8 rsp = "%spl"
showReg8 r8  = "%r8b"
showReg8 r9  = "%r9b"
showReg8 r10 = "%r10b"
showReg8 r11 = "%r11b"
showReg8 r12 = "%r12b"
showReg8 r13 = "%r13b"
showReg8 r14 = "%r14b"
showReg8 r15 = "%r15b"

-- (D812) a register's low double word (`clr`'s `xorl`, which zeroes the whole register)
showReg32 : Reg → String
showReg32 rax = "%eax"
showReg32 rbx = "%ebx"
showReg32 rcx = "%ecx"
showReg32 rdx = "%edx"
showReg32 rsi = "%esi"
showReg32 rdi = "%edi"
showReg32 rbp = "%ebp"
showReg32 rsp = "%esp"
showReg32 r8  = "%r8d"
showReg32 r9  = "%r9d"
showReg32 r10 = "%r10d"
showReg32 r11 = "%r11d"
showReg32 r12 = "%r12d"
showReg32 r13 = "%r13d"
showReg32 r14 = "%r14d"
showReg32 r15 = "%r15d"

------------------------------------------------------------------------
-- Ownership partition — makes CCC/arith disjointness definitional
------------------------------------------------------------------------

open import Once.Target.RegConvention
  using (RegClass; io; ccc; arith; free; RegConvention)

owner : Reg → RegClass
owner rdi = io
owner rax = io
owner rcx = ccc
owner rbx = ccc
owner rbp = ccc
owner rsi = ccc
owner rsp = ccc
owner r12 = ccc
owner r15 = ccc
owner r8  = arith
owner r9  = arith
owner r10 = arith
owner r11 = arith
owner rdx = free
owner r13 = free
owner r14 = free

------------------------------------------------------------------------
-- Arith register budget (Plan 0.56): the arith-owned registers in
-- priority order. `k = length arith-budget` scales the arith compiler.
------------------------------------------------------------------------

open import Data.List.Base using (List; []; _∷_)
open import Once.Target.GpOrder using (GpOrder)
import Data.List.Relation.Unary.All as All
open import Relation.Binary.PropositionalEquality.Core using (refl)

arith-budget : List Reg
arith-budget = r8 ∷ r9 ∷ r10 ∷ r11 ∷ []

-- This arch's register convention (Plan 0.55/0.56). `budget-owned` proves
-- every budget register is arith-owned, so an invalid budget won't typecheck.
convention : RegConvention
convention = record
  { Reg = Reg ; showReg = showReg ; owner = owner ; arith-budget = arith-budget
  ; budget-owned = refl All.∷ refl All.∷ refl All.∷ refl All.∷ All.[] }

------------------------------------------------------------------------
-- The register lowering's allocatable registers, in allocation order (plan 0.166 step 5, D791;
-- `Once.Target.GpOrder`): the caller-saved block a buffer SigOp may write, then the kept ones.
-- The block: `r8 r9 r10` (the arith blocks write them) and `rcx rsi` (an external call's), spike 2b
-- (D785). Kept: `rbx rbp r13 r14`, callee-saved for C. Within each part the registers an instruction
-- names without a REX prefix come first (`rcx rsi`, `rbx rbp`): the low colours are the most used
-- (the freeze: `rbx` -> `r10` cost `monoid-or` 1.3 KB). `rdx` (the inline SigOps' spare: the multiply and the divide write it, plan 0.159 C11) and `r11`
-- (the room checks') are not allocatable. D813 (PROTOTYPE): nor `r14`, the first free list's head for the whole
-- program (`AbstractToX86.place-of`, the hand's register), so design B's frame register `Gp (k ∸ 1)` is `r13`.
gp-order : GpOrder Reg
gp-order = record { block = rcx ∷ rsi ∷ r8 ∷ r9 ∷ r10 ∷ [] ; kept₀ = rbx ; kept = rbp ∷ r13 ∷ [] }
