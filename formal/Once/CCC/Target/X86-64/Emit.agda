-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Target.X86-64.Emit
--
-- Emit x86-64 assembly text from instruction representation.
-- This module converts the abstract instruction syntax to
-- GNU assembler (GAS) text format.
------------------------------------------------------------------------

module Once.CCC.Target.X86-64.Emit where

open import Data.Nat.Show using () renaming (show to showNat)
open import Data.String.Base using (String; _++_)
open import Data.List.Base using (foldr)

-- Import X86-64 syntax
open import Once.CCC.Target.X86-64.Syntax
open import Once.CCC.Label using (thunkSym; labelSym)

------------------------------------------------------------------------
-- Register names
------------------------------------------------------------------------

-- Register rendering is shared with the arith backend (Plan 0.55).
open import Once.Target.X86-64.PhysReg using (showReg; showReg8; showReg32)

------------------------------------------------------------------------
-- Memory operands (AT&T syntax)
------------------------------------------------------------------------

showMem : Mem → String
showMem (base r) = "(" ++ showReg r ++ ")"
showMem (base+disp r n) = showNat n ++ "(" ++ showReg r ++ ")"
showMem (rip+disp n) = showNat n ++ "(%rip)"
showMem (rip+label n) = thunkSym n ++ "(%rip)"
showMem (rip+sym s d) = s ++ "+" ++ showNat d ++ "(%rip)"

------------------------------------------------------------------------
-- Operands (AT&T syntax: $ for immediates)
------------------------------------------------------------------------

showOperand : Operand → String
showOperand (reg r) = showReg r
showOperand (mem m) = showMem m
showOperand (imm n) = "$" ++ showNat n

------------------------------------------------------------------------
-- Instructions (AT&T syntax: src, dst order)
------------------------------------------------------------------------

-- Plan 0.33: render provenance into the assembly symbol so compiler
-- (`once`) and SigOp (`sigop`) labels never collide in the object file.

showCc : Cc → String
showCc cc-e  = "e"
showCc cc-ne = "ne"
showCc cc-l  = "l"
showCc cc-ge = "ge"
showCc cc-g  = "g"
showCc cc-le = "le"

showInstr : Instr → String
showInstr (mov dst src) =
  "    movq " ++ showOperand src ++ ", " ++ showOperand dst
showInstr (lea r m) =
  "    leaq " ++ showMem m ++ ", " ++ showReg r
showInstr (add dst src) =
  "    addq " ++ showOperand src ++ ", " ++ showOperand dst
showInstr (sub dst src) =
  "    subq " ++ showOperand src ++ ", " ++ showOperand dst
showInstr (sbb dst src) =
  "    sbbq " ++ showOperand src ++ ", " ++ showOperand dst
-- D762: `imulq src, dst` (an immediate source: GNU as's `imul $n, r` = `imul $n, r, r`)
showInstr cqto = "    cqto"
showInstr (setcc c r) = "    set" ++ showCc c ++ " " ++ showReg8 r
showInstr (movzb d s) = "    movzbq " ++ showReg8 s ++ ", " ++ showReg d
showInstr (idiv src) = "    idivq " ++ showOperand src
showInstr (imul r src) =
  "    imulq " ++ showOperand src ++ ", " ++ showReg r
showInstr (imul3 d a n) = "    imulq $" ++ showNat n ++ ", " ++ showReg a ++ ", " ++ showReg d
showInstr (imul1 r) = "    imulq " ++ showReg r
showInstr (sar r n) = "    sarq $" ++ showNat n ++ ", " ++ showReg r
showInstr (leai d a k) = "    leaq " ++ showMem (base+disp a k) ++ ", " ++ showReg d
showInstr (clr r) = "    xorl " ++ showReg32 r ++ ", " ++ showReg32 r
showInstr (leax d b i s k) =
  "    leaq " ++ showNat k ++ "(" ++ showReg b ++ "," ++ showReg i ++ "," ++ showNat s ++ "), " ++ showReg d
showInstr (cmp op1 op2) =
  "    cmpq " ++ showOperand op2 ++ ", " ++ showOperand op1
showInstr (test op1 op2) =
  "    testq " ++ showOperand op2 ++ ", " ++ showOperand op1
showInstr (jmp n) =
  "    jmp " ++ labelSym n
showInstr (je n) =
  "    je " ++ labelSym n
showInstr (jne n) =
  "    jne " ++ labelSym n
showInstr (jcc c n) =
  "    j" ++ showCc c ++ " " ++ labelSym n
showInstr (call (reg r)) =
  "    call *" ++ showReg r
showInstr (call (mem m)) =
  "    call *" ++ showMem m
showInstr (call (imm n)) =
  "    call " ++ showNat n
showInstr (call-sym name) =
  "    call " ++ name
showInstr (call-l l) = "    call " ++ labelSym l
showInstr ret =
  "    ret"
showInstr (push (reg r)) =
  "    pushq " ++ showReg r
showInstr (push (mem m)) =
  "    pushq " ++ showMem m
showInstr (push (imm n)) =
  "    pushq $" ++ showNat n
showInstr (pop r) =
  "    popq " ++ showReg r
showInstr nop =
  "    nop"
showInstr ud2 =
  "    ud2"
showInstr syscall =
  "    syscall"
showInstr jbe-fwd =
  "    jbe 1f"
showInstr local-1 =
  "1:"
showInstr jbe-fwd2 =
  "    jbe 2f"
showInstr jb-fwd2 =
  "    jb 2f"
showInstr je-fwd3 =
  "    je 3f"
showInstr local-3 =
  "3:"
showInstr local-2 =
  "2:"
showInstr (ja-sym name) =
  "    ja " ++ name
showInstr (jae-sym name) =
  "    jae " ++ name
showInstr (label n) =
  labelSym n ++ ":"

------------------------------------------------------------------------
-- Program emission
------------------------------------------------------------------------

-- | Convert a single instruction to a line of assembly
instrToLine : Instr → String
instrToLine i = showInstr i ++ "\n"

-- | Convert a program (list of instructions) to assembly text
programToText : Program → String
programToText = foldr (λ i acc → instrToLine i ++ acc) ""
