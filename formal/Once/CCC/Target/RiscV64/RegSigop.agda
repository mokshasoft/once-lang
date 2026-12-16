-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Target.RiscV64.RegSigop — D637 (plan 0.159 T4): a register-operand SigOp (`SMCore.r-sigop
-- si as d`) on riscv64: the three-address machine's chain (`Arith.Machine.ThreeAddr`) at riscv64's
-- registers, `addi`'s 12-bit immediate, and its spare `t2` (the lowering's scratch: no operand names
-- it). D762: `*` is `mul`; a literal no instruction takes is formed in `t3` (no operand's or role's, not the spare). No operand in memory (a load/store machine). OUTSIDE THE PROOF until T3 (`--vcode` alone emits
-- it).
------------------------------------------------------------------------

module Once.CCC.Target.RiscV64.RegSigop where

import Once.Target.RiscV64.PhysReg
import Once.Target.GpOrder
open import Data.Nat.Base using (pred)
open import Once.Spec.ABI using (module Convention)
open import Once.Target.RiscV64.ABI using (lp64-riscv64)
open import Data.Nat using (ℕ)
open import Data.Bool using (Bool; true; false)
open import Data.Integer using (+_; -_)
open import Data.List using (List; []; _∷_)
open import Once.Arith.CmpOp using (CmpOp; c-lt; c-le; c-gt; c-ge; c-eq; c-ne)
import Data.String
open import Once.SigOp.Info using (SigOpInfo)
open import Once.CCC.Machine.SMCore using (RegOps)
open import Once.Arith.Machine.ThreeAddr using (ThreeAddrArch; module ThreeAddr)
open import Once.CCC.Target.RiscV64.Syntax
open import Once.Target.RiscV64.PhysReg using (Reg; t2; t3; zero; showReg)

-- the literals `addi` holds: a signed 12-bit immediate, so (`n` added or subtracted) those below 2^11
imm12-bound : ℕ
imm12-bound = 2048

eqR : Reg → Reg → Bool
eqR a b = Data.String._==_ (showReg a) (showReg b)

-- PROTOTYPE (plan 0.165 step 1): `t := (a o b)` as a 0/1 word
cmpR : CmpOp → Reg → Reg → Reg → List Instr
cmpR c-lt t a b = slt t a b ∷ []
cmpR c-gt t a b = slt t b a ∷ []
cmpR c-ge t a b = slt t a b ∷ xori1 t t ∷ []
cmpR c-le t a b = slt t b a ∷ xori1 t t ∷ []
cmpR c-eq t a b = sub t a b ∷ seqz t t ∷ []
cmpR c-ne t a b = sub t a b ∷ sltu t zero t ∷ []

arch : ThreeAddrArch
arch = record
  { Reg = Reg ; Ins = Instr ; eqR = eqR
  ; addR = add ; subR = sub ; mulR = mul ; divR = divr ; remR = remr
  ; addN = λ d a n → addi d a (+ n) ; subN = λ d a n → addi d a (- (+ n))
  ; shlN = slli ; liN = λ d n → li d (+ n) ; mvR = mv ; cmpR = cmpR ; trapI = unimp
  ; spare = t2 ; spareL = t3 ; imm-bound = imm12-bound }

-- ★ riscv64's register SigOps: the chains, an operand in a register or a literal
reg-ops : RegOps
reg-ops = record { inline = ThreeAddr.inline? arch ; inlineL = ThreeAddr.inlineL arch ; mem-opnd = false ; imm-opnd = true ; alloc-any = false ; one-list = false ; align-1 = pred (Convention.sp-align-words lp64-riscv64) ; sig-clob = Once.Target.GpOrder.sclob Once.Target.RiscV64.PhysReg.gp-order ; rkill = λ si ls → false }

-- ★ the lowering
rsigop-riscv : ∀ {A B} → SigOpInfo A B → List (ThreeAddr.Opnd arch) → Reg → Program
rsigop-riscv si rs d = ThreeAddr.rsigop arch si rs d
