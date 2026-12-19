-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Target.X86-32.Emit
--
-- Emit x86-32 assembly text from instruction representation.
-- Mirror of Once.CCC.Target.X86-64.Emit, adapted for x86-32 register
-- names and the GAS `l` (long, 32-bit) suffix.
------------------------------------------------------------------------

module Once.CCC.Target.X86-32.Emit where

open import Data.Nat.Show using () renaming (show to showNat)
open import Data.String.Base using (String; _++_)
open import Data.List.Base using (foldr)

open import Once.CCC.Label using (thunkSym; labelSym)
open import Once.CCC.Target.X86-32.Syntax

------------------------------------------------------------------------
-- Register names
------------------------------------------------------------------------

-- Register rendering is shared with the arith backend (Plan 0.55).
open import Once.Target.X86-32.PhysReg using (showReg; showReg8)

------------------------------------------------------------------------
-- Memory operands (AT&T syntax)
------------------------------------------------------------------------

showMem : Mem → String
showMem (base r)        = "(" ++ showReg r ++ ")"
showMem (base+disp r n) = showNat n ++ "(" ++ showReg r ++ ")"
showMem (label-rel n)   = ".L" ++ showNat n
showMem (abs-sym s d)   = s ++ "+" ++ showNat d

------------------------------------------------------------------------
-- Operands
------------------------------------------------------------------------

showOperand : Operand → String
showOperand (reg r) = showReg r
showOperand (mem m) = showMem m
showOperand (imm n) = "$" ++ showNat n

------------------------------------------------------------------------
-- Labels (Plan 0.63) — BYTE-IDENTICAL to Once.CCC.Target.X86-64.Emit's
-- `showLabel`. Provenance is what keeps a compiler jump, a SigOp symbol and
-- a closure-body entry in separate namespaces (D033, D082); rendering them
-- the same way on both targets is what lets the naming be reasoned about
-- once rather than per arch.
------------------------------------------------------------------------


------------------------------------------------------------------------
-- Instructions (AT&T syntax: src, dst order; `l` = 32-bit operand size)
------------------------------------------------------------------------

showCc : Cc → String
showCc cc-e  = "e"
showCc cc-ne = "ne"
showCc cc-l  = "l"
showCc cc-ge = "ge"
showCc cc-g  = "g"
showCc cc-le = "le"

showInstr : Instr → String
showInstr (mov dst src)  = "    movl " ++ showOperand src ++ ", " ++ showOperand dst
showInstr (lea r m)      = "    leal " ++ showMem m ++ ", " ++ showReg r
showInstr (add dst src)  = "    addl " ++ showOperand src ++ ", " ++ showOperand dst
showInstr (sub dst src)  = "    subl " ++ showOperand src ++ ", " ++ showOperand dst
showInstr (sbb dst src)  = "    sbbl " ++ showOperand src ++ ", " ++ showOperand dst
-- D762: `imull src, dst` (an immediate source: GNU as's `imul $n, r` = `imul $n, r, r`)
showInstr cltd           = "    cltd"
showInstr (setcc c r)    = "    set" ++ showCc c ++ " " ++ showReg8 r
showInstr (movzb d s)    = "    movzbl " ++ showReg8 s ++ ", " ++ showReg d
showInstr (idiv src)     = "    idivl " ++ showOperand src
showInstr (imul r src)   = "    imull " ++ showOperand src ++ ", " ++ showReg r
showInstr (imul3 d a n) = "    imull $" ++ showNat n ++ ", " ++ showReg a ++ ", " ++ showReg d
showInstr (imul1 r) = "    imull " ++ showReg r
showInstr (sar r n) = "    sarl $" ++ showNat n ++ ", " ++ showReg r
showInstr (leai d a k) = "    leal " ++ showMem (base+disp a k) ++ ", " ++ showReg d
showInstr (leax d b i s k) =
  "    leal " ++ showNat k ++ "(" ++ showReg b ++ "," ++ showReg i ++ "," ++ showNat s ++ "), " ++ showReg d
showInstr (cmp op1 op2)  = "    cmpl " ++ showOperand op2 ++ ", " ++ showOperand op1
showInstr (test op1 op2) = "    testl " ++ showOperand op2 ++ ", " ++ showOperand op1
showInstr (jmp (reg r))  = "    jmp *" ++ showReg r
showInstr (jmp (mem m))  = "    jmp *" ++ showMem m
showInstr (jmp (imm n))  = "    jmp " ++ showNat n
showInstr (jne n)        = "    jne " ++ labelSym n
showInstr (jcc c n)      = "    j" ++ showCc c ++ " " ++ labelSym n
showInstr (je n)         = "    je "  ++ labelSym n
showInstr (call (reg r)) = "    call *" ++ showReg r
showInstr (call (mem m)) = "    call *" ++ showMem m
showInstr (call (imm n)) = "    call "  ++ showNat n
showInstr (call-sym name) = "    call " ++ name
showInstr (call-l l) = "    call " ++ labelSym l
showInstr ret            = "    ret"
showInstr (push (reg r)) = "    pushl " ++ showReg r
showInstr (push (mem m)) = "    pushl " ++ showMem m
showInstr (push (imm n)) = "    pushl $" ++ showNat n
showInstr (pop r)        = "    popl "  ++ showReg r
showInstr nop            = "    nop"
showInstr ud2            = "    ud2"
showInstr jbe-fwd        = "    jbe 1f"
showInstr local-1        = "1:"
showInstr jbe-fwd2       = "    jbe 2f"
showInstr jb-fwd2        = "    jb 2f"
showInstr je-fwd3        = "    je 3f"
showInstr local-3        = "3:"
showInstr local-2        = "2:"
showInstr (label n)      = labelSym n ++ ":"
showInstr (mov-code r n) = "    movl $" ++ thunkSym n ++ ", " ++ showReg r
showInstr (jmp-l n)      = "    jmp " ++ labelSym n

------------------------------------------------------------------------
-- Program emission
------------------------------------------------------------------------

instrToLine : Instr → String
instrToLine i = showInstr i ++ "\n"

programToText : Program → String
programToText = foldr (λ i acc → instrToLine i ++ acc) ""
