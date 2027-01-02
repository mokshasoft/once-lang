-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Target.RiscV64.Emit
--
-- Emit RISC-V 64 assembly text from instruction representation.
-- Mirror of Once.CCC.Target.X86-64.Emit, adapted for RV64 mnemonics.
-- Output is GAS-compatible RV64 assembly.
------------------------------------------------------------------------

module Once.CCC.Target.RiscV64.Emit where

open import Data.Nat.Show using () renaming (show to showNat)
open import Data.Integer.Show using () renaming (show to showInt)
open import Data.String using (String; _++_)
open import Data.List using (foldr)

open import Once.CCC.Label using (thunkSym; labelSym)
open import Once.CCC.Target.RiscV64.Syntax

------------------------------------------------------------------------
-- Register names (RV64 standard ABI)
------------------------------------------------------------------------

-- Register rendering is shared with the arith backend (Plan 0.55).
open import Once.Target.RiscV64.PhysReg using (showReg; ra; Reg)

------------------------------------------------------------------------
-- Labels (Plan 0.63) — BYTE-IDENTICAL to the x86-64 / x86-32 `showLabel`.
-- Provenance keeps compiler jumps, SigOp symbols and closure-body entries in
-- separate namespaces (D033, D082); rendering them identically on every target
-- is what lets the naming be reasoned about once rather than per arch.
------------------------------------------------------------------------


------------------------------------------------------------------------
-- Instructions
------------------------------------------------------------------------

showJal : Reg → _ → String
showJal ra o = "    call "  ++ labelSym o
{-# CATCHALL #-}
showJal rd o = "    jal "   ++ showReg rd ++ ", " ++ labelSym o

showInstr : Instr → String
showInstr (ld   rd rs o)      = "    ld "    ++ showReg rd ++ ", " ++ showNat o ++ "(" ++ showReg rs ++ ")"
showInstr (sd   rs rd o)      = "    sd "    ++ showReg rs ++ ", " ++ showNat o ++ "(" ++ showReg rd ++ ")"
showInstr (add  rd rs1 rs2)   = "    add "   ++ showReg rd ++ ", " ++ showReg rs1 ++ ", " ++ showReg rs2
showInstr (sub  rd rs1 rs2)   = "    sub "   ++ showReg rd ++ ", " ++ showReg rs1 ++ ", " ++ showReg rs2
showInstr (divr rd rs1 rs2)   = "    div " ++ showReg rd ++ ", " ++ showReg rs1 ++ ", " ++ showReg rs2
showInstr (remr rd rs1 rs2)   = "    rem " ++ showReg rd ++ ", " ++ showReg rs1 ++ ", " ++ showReg rs2
showInstr (mul  rd rs1 rs2)   = "    mul "   ++ showReg rd ++ ", " ++ showReg rs1 ++ ", " ++ showReg rs2
showInstr (sltu rd rs1 rs2)   = "    sltu "  ++ showReg rd ++ ", " ++ showReg rs1 ++ ", " ++ showReg rs2
showInstr (slt rd rs1 rs2)    = "    slt "  ++ showReg rd ++ ", " ++ showReg rs1 ++ ", " ++ showReg rs2
showInstr (seqz rd rs)        = "    sltiu "  ++ showReg rd ++ ", " ++ showReg rs ++ ", 1"
showInstr (xori1 rd rs)       = "    xori "  ++ showReg rd ++ ", " ++ showReg rs ++ ", 1"
showInstr (slli rd rs k)      = "    slli "  ++ showReg rd ++ ", " ++ showReg rs  ++ ", " ++ showNat k
showInstr (addi rd rs i)      = "    addi "  ++ showReg rd ++ ", " ++ showReg rs  ++ ", " ++ showInt i
showInstr (li   rd i)         = "    li "    ++ showReg rd ++ ", " ++ showInt i
showInstr (auipc rd i)        = "    auipc " ++ showReg rd ++ ", " ++ showNat i
showInstr (lla  rd n)         = "    lla "   ++ showReg rd ++ ", " ++ thunkSym n
showInstr (lla-sym rd s)      = "    lla "   ++ showReg rd ++ ", " ++ s
showInstr (mv   rd rs)        = "    mv "    ++ showReg rd ++ ", " ++ showReg rs
showInstr (beq  rs1 rs2 o)    = "    beq "   ++ showReg rs1 ++ ", " ++ showReg rs2 ++ ", " ++ labelSym o
showInstr (bne  rs1 rs2 o)    = "    bne "   ++ showReg rs1 ++ ", " ++ showReg rs2 ++ ", " ++ labelSym o
showInstr (blt  rs1 rs2 o)    = "    blt "   ++ showReg rs1 ++ ", " ++ showReg rs2 ++ ", " ++ labelSym o
showInstr (bge  rs1 rs2 o)    = "    bge "   ++ showReg rs1 ++ ", " ++ showReg rs2 ++ ", " ++ labelSym o
showInstr (bgeu-fwd rs1 rs2)  = "    bgeu "  ++ showReg rs1 ++ ", " ++ showReg rs2 ++ ", 1f"
showInstr local-1             = "1:"
showInstr (bgeu-fwd2 rs1 rs2) = "    bgeu "  ++ showReg rs1 ++ ", " ++ showReg rs2 ++ ", 2f"
showInstr local-2             = "2:"
showInstr (bltu-fwd2 rs1 rs2) = "    bltu "  ++ showReg rs1 ++ ", " ++ showReg rs2 ++ ", 2f"
showInstr (beqz-fwd3 rs)      = "    beqz "  ++ showReg rs ++ ", 3f"
showInstr local-3             = "3:"
-- (a call through `ra` is printed `call`: `auipc ra` + `jalr ra`, which reaches any
-- label (`jal`'s 20-bit offset reaches ±1 MiB, and an image's code can be larger, D479);
-- linked `--no-relax`, it stays those two instructions)
showInstr (jal  rd o)       = showJal rd o
showInstr (jalr rd rs o)      = "    jalr "  ++ showReg rd ++ ", " ++ showReg rs ++ ", " ++ showNat o
showInstr (j    o)            = "    j "   ++ labelSym o
showInstr ret                 = "    ret"
showInstr (call o)            = "    call "  ++ showNat o
showInstr (call-sym name)     = "    call "  ++ name
showInstr nop                 = "    nop"
showInstr unimp               = "    unimp"
showInstr (label n)           = labelSym n ++ ":"

------------------------------------------------------------------------
-- Program emission
------------------------------------------------------------------------

instrToLine : Instr → String
instrToLine i = showInstr i ++ "\n"

programToText : Program → String
programToText = foldr (λ i acc → instrToLine i ++ acc) ""
