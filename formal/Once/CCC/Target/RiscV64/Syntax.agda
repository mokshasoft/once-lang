-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Target.RiscV64.Syntax
--
-- RISC-V 64-bit (RV64I) instruction subset used by Once.
-- This is a minimal subset sufficient for the 12 categorical generators.
--
-- RISC-V is a load-store architecture with:
--   - 32 general-purpose registers (x0-x31)
--   - Fixed 32-bit instruction encoding (RV64I base)
--   - Simple addressing: base + 12-bit signed offset
------------------------------------------------------------------------

module Once.CCC.Target.RiscV64.Syntax where

open import Data.Nat using (ℕ)
import Data.Nat as ℕ
open import Data.Integer using (ℤ)
open import Data.List using (List; foldr)
open import Data.String using (String)
-- Plan 0.63: label PROVENANCE, shared with x86-64 (D082). `Once.CCC.Label` is
-- arch-agnostic; naming code addresses the same way on every target is what
-- lets the correspondence proofs (today x86-64-only) be generalised over it.
open import Once.CCC.Label using (LabelId; Label)

------------------------------------------------------------------------
-- Registers
------------------------------------------------------------------------

-- | RISC-V general-purpose registers
--
-- RISC-V has 32 registers x0-x31 with ABI names:
--   x0  (zero): hardwired zero
--   x1  (ra):   return address
--   x2  (sp):   stack pointer
--   x3  (gp):   global pointer
--   x4  (tp):   thread pointer
--   x5-x7 (t0-t2): temporaries
--   x8  (s0/fp): saved register / frame pointer
--   x9  (s1):   saved register
--   x10-x11 (a0-a1): function arguments / return values
--   x12-x17 (a2-a7): function arguments
--   x18-x27 (s2-s11): saved registers
--   x28-x31 (t3-t6): temporaries
--
-- The physical register file is now the single shared declaration
-- `Once.Target.RiscV64.PhysReg` (Plan 0.55), re-exported here so every CCC
-- importer of this module keeps seeing `Reg` unchanged.
open import Once.Target.RiscV64.PhysReg using
  (Reg)

------------------------------------------------------------------------
-- Instructions
------------------------------------------------------------------------

-- | RISC-V 64-bit instruction subset for Once
--
-- RISC-V is a load-store architecture:
--   - Arithmetic operates on registers only
--   - Memory access via load/store instructions
--
-- | Generator | Instructions Used |
-- |-----------|-------------------|
-- | id        | (none/nop)        |
-- | compose   | sequencing        |
-- | fst       | ld rd, 0(rs)      |
-- | snd       | ld rd, 8(rs)      |
-- | pair      | sd rs, 0(rd); sd rs, 8(rd) |
-- | inl       | sd zero, 0(rd); sd rs, 8(rd) |
-- | inr       | li t0, 1; sd t0, 0(rd); sd rs, 8(rd) |
-- | case      | ld t0, 0(rs); beq/bne |
-- | terminal  | (none/nop)        |
-- | initial   | unimp (trap)      |
-- | curry     | auipc + addi (address computation) |
-- | apply     | jalr (indirect call) |
--
data Instr : Set where
  -- Load/Store (RV64I)
  ld     : Reg → Reg → ℕ → Instr      -- ld rd, offset(rs) : load 64-bit
  sd     : Reg → Reg → ℕ → Instr      -- sd rs, offset(rd) : store 64-bit

  -- Arithmetic (register-register)
  add    : Reg → Reg → Reg → Instr    -- add rd, rs1, rs2
  sub    : Reg → Reg → Reg → Instr    -- sub rd, rs1, rs2
  -- D762: RV64M `mul`, the low 64 bits of the product
  mul    : Reg → Reg → Reg → Instr    -- mul rd, rs1, rs2
  -- PROTOTYPE (plan 0.165 step 3): RV64M `div`, `rem` (signed; total: D055's results)
  divr   : Reg → Reg → Reg → Instr    -- div rd, rs1, rs2
  remr   : Reg → Reg → Reg → Instr    -- rem rd, rs1, rs2
  -- plan 0.108: set-less-than-unsigned; `sltu rd, zero, rs` is `snez rd, rs`.
  sltu   : Reg → Reg → Reg → Instr    -- sltu rd, rs1, rs2
  -- PROTOTYPE (plan 0.165 step 1): signed set-less-than, `sltiu rd, rs, 1` (`seqz`), `xori rd, rs, 1`
  slt    : Reg → Reg → Reg → Instr    -- slt rd, rs1, rs2
  seqz   : Reg → Reg → Instr          -- sltiu rd, rs, 1
  xori1  : Reg → Reg → Instr          -- xori rd, rs, 1

  -- Arithmetic (register-immediate)
  addi   : Reg → Reg → ℤ → Instr      -- addi rd, rs, imm

  -- (plan 0.159 C11) shift left by a literal
  slli   : Reg → Reg → ℕ → Instr      -- slli rd, rs, k

  -- Load immediate (pseudo-instruction)
  li     : Reg → ℤ → Instr            -- li rd, imm (load immediate)

  -- Address computation
  auipc  : Reg → ℕ → Instr            -- auipc rd, imm : rd = PC + (imm << 12)
  lla    : Reg → LabelId → Instr      -- lla rd, .L_thunk_n : load local (code label) address (Plan 0.53)
  -- Plan 0.107: the address of a DATA symbol (the runtime's `.bss` heap), so
  -- the `_start` stub is an instruction in the file, not text beside it.
  lla-sym : Reg → String → Instr      -- lla rd, sym

  -- Move (pseudo-instruction: addi rd, rs, 0)
  mv     : Reg → Reg → Instr          -- mv rd, rs

  -- Branches (Plan 0.63: the operand is a LABEL, resolved by `find-label`,
  -- not a relative offset — mirrors x86-64's `je`/`jne`)
  beq    : Reg → Reg → Label → Instr  -- beq rs1, rs2, label
  bne    : Reg → Reg → Label → Instr  -- bne rs1, rs2, label
  -- (plan 0.165 C1) the signed compare-and-branches
  blt    : Reg → Reg → Label → Instr  -- blt rs1, rs2, label (rs1 < rs2, signed)
  bge    : Reg → Reg → Label → Instr  -- bge rs1, rs2, label (rs1 ≥ rs2, signed)

  -- Plan 0.123 A.4 (D374): the room check's skip over its call of the Host's
  -- `exhausted`, by GNU `as`'s local numeric label: `bgeu rs1, rs2, 1f` jumps
  -- to the next `1:` when rs1 ≥ rs2 (unsigned), and `1:` marks it. No symbol
  -- is defined or referenced.
  bgeu-fwd : Reg → Reg → Instr        -- bgeu rs1, rs2, 1f
  local-1  : Instr                    -- 1:
  bgeu-fwd2 : Reg → Reg → Instr       -- bgeu rs1, rs2, 2f (D491: a second forward label)
  local-2  : Instr                    -- 2:
  bltu-fwd2 : Reg → Reg → Instr       -- bltu rs1, rs2, 2f (plan 0.159 shape 1: a push's one word of room)
  beqz-fwd3 : Reg → Instr             -- beqz rs, 3f (…a null word not pushed)
  local-3  : Instr                    -- 3:

  -- Jumps
  jal    : Reg → Label → Instr        -- jal rd, label (rd = PC+4, jump)
  jalr   : Reg → Reg → ℕ → Instr      -- jalr rd, rs, offset (indirect)

  -- Pseudo-instructions
  j      : Label → Instr              -- j label (jal zero, label)
  ret    : Instr                      -- ret (jalr zero, ra, 0)
  call   : ℕ → Instr                  -- call offset (auipc + jalr)
  -- Plan 0.11: SigOp call by symbolic name. Linker resolves the name.
  call-sym : String → Instr

  -- Special
  nop    : Instr                      -- nop (addi zero, zero, 0)
  unimp  : Instr                      -- unimp (trap for unreachable)

  -- Label (pseudo-instruction for assembly). Plan 0.63: PROVENANCE-typed,
  -- shared with x86-64 (D082) — `once` for compiler jumps, `thunk` for a
  -- closure-body entry, `sigop` for a SigOp symbol. Rendering and resolution
  -- are then the same development on both targets.
  label  : Label → Instr

------------------------------------------------------------------------
-- Programs
------------------------------------------------------------------------

-- | A program is a list of instructions
Program : Set
Program = List Instr

-- | A function consists of a name and its body
record Function : Set where
  constructor mkfun
  field
    name : ℕ        -- Function identifier
    body : Program  -- Function body

------------------------------------------------------------------------
-- Once-specific conventions (RISC-V LP64 ABI)
------------------------------------------------------------------------

-- | Calling convention for Once on RISC-V
--
-- Arguments:
--   a0: first argument (input value)
--   a1: second argument (if needed)
--   a2-a7: additional arguments
--
-- Return:
--   a0: return value
--   a1: second return value (if needed)
--
-- Callee-saved (preserved across calls):
--   s0-s11 (x8-x9, x18-x27), sp
--
-- For closures:
--   s2 (x18): environment pointer
--   The closure structure is: [env_ptr (8 bytes), code_ptr (8 bytes)]
--
-- For products (pairs):
--   Memory layout: [fst (8 bytes), snd (8 bytes)]
--   Access: fst at offset 0, snd at offset 8
--
-- For sums (tagged unions):
--   Memory layout: [tag (8 bytes), value (8 bytes)]
--   tag = 0 for inl, tag = 1 for inr

-- | Word/slot size for RV64 (8 bytes)
slot-size : ℕ
slot-size = 8

-- | Convert slots to bytes: n slots = n * 8 bytes
slots : ℕ → ℕ
slots n = n ℕ.* slot-size

------------------------------------------------------------------------
-- Stack consumption analysis
------------------------------------------------------------------------

-- | Stack slots consumed by a single instruction.
-- Catch-all-free per Plan 0.9: adding a new Instr constructor that
-- allocates stack would force this function to be updated (compile
-- error). All RV64 instructions in the current model are pure-bookkeeping
-- with respect to the abstract stack slot count — the addi sp sp ±N
-- form that adjusts %sp is tracked elsewhere via AbstractInstr.
instr-consumed-slots : Instr → ℕ
instr-consumed-slots (ld _ _ _)      = 0
instr-consumed-slots (sd _ _ _)      = 0
instr-consumed-slots (add _ _ _)     = 0
instr-consumed-slots (sub _ _ _)     = 0
instr-consumed-slots (mul _ _ _)     = 0
instr-consumed-slots (divr _ _ _)    = 0
instr-consumed-slots (remr _ _ _)    = 0
instr-consumed-slots (sltu _ _ _)     = 0
instr-consumed-slots (slt _ _ _)      = 0
instr-consumed-slots (seqz _ _)       = 0
instr-consumed-slots (xori1 _ _)      = 0
instr-consumed-slots (slli _ _ _)    = 0
instr-consumed-slots (addi _ _ _)    = 0   -- sp adjustment handled separately
instr-consumed-slots (li _ _)        = 0
instr-consumed-slots (auipc _ _)     = 0
instr-consumed-slots (lla _ _)       = 0
instr-consumed-slots (lla-sym _ _)   = 0
instr-consumed-slots (mv _ _)        = 0
instr-consumed-slots (beq _ _ _)     = 0
instr-consumed-slots (bne _ _ _)     = 0
instr-consumed-slots (blt _ _ _)     = 0
instr-consumed-slots (bge _ _ _)     = 0
instr-consumed-slots (bgeu-fwd _ _)  = 0
instr-consumed-slots local-1         = 0
instr-consumed-slots (bgeu-fwd2 _ _) = 0
instr-consumed-slots local-2         = 0
instr-consumed-slots (bltu-fwd2 _ _) = 0
instr-consumed-slots (beqz-fwd3 _)   = 0
instr-consumed-slots local-3         = 0
instr-consumed-slots (jal _ _)       = 0   -- call: return addr saved by callee
instr-consumed-slots (jalr _ _ _)    = 0
instr-consumed-slots (j _)           = 0
instr-consumed-slots ret             = 0
instr-consumed-slots (call _)        = 0
instr-consumed-slots (call-sym _)    = 0   -- same as call
instr-consumed-slots nop             = 0
instr-consumed-slots unimp           = 0
instr-consumed-slots (label _)       = 0

-- | Total stack slots consumed by a program
program-consumed-slots : Program → ℕ
program-consumed-slots prog = foldr ℕ._+_ 0 (Data.List.map instr-consumed-slots prog)
  where open import Data.List using ()