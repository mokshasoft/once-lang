-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Target.X86-64.RegSigop — D628 (plan 0.159): a register-operand SigOp (`SMCore.r-sigop si
-- as d`) on x86-64. Its argument's words are the operands `as` (D635: a register, or a word in memory,
-- `k(r)`: an ALU instruction's source), its answer goes to `d`; every other register keeps its word.
-- D636: the two-address machine's chain (`Arith.Machine.TwoAddr`) at x86-64's registers, its
-- immediates and its spare (`r8`, the arith blocks' own, no role's). OUTSIDE THE PROOF until T3
-- (`--vcode` alone emits it).
------------------------------------------------------------------------

module Once.CCC.Target.X86-64.RegSigop where

import Once.Target.X86-64.PhysReg
import Once.Target.GpOrder
open import Data.Nat.Base using (pred)
open import Once.Spec.ABI using (module Convention)
open import Once.Target.X86-64.ABI using (sysv-x86-64)
open import Data.Nat.Base using (ℕ)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Maybe.Base using (Maybe; just; nothing)
import Data.String
open import Once.SigOp.Info using (SigOpInfo)
open import Once.CCC.Machine.SMCore using (RegOps)
open import Once.Arith.Machine.TwoAddr using (TwoAddrArch; module TwoAddr)
open import Once.CCC.Target.X86-64.Syntax
open import Once.Target.X86-64.PhysReg using (Reg; r8; rax; rdx; rdi; r11; showReg)
open import Once.Arith.CmpOp using (CmpOp; c-lt; c-le; c-gt; c-ge; c-eq; c-ne)

-- the literals an x86-64 ALU instruction holds as its operand: a 32-bit immediate, sign-extended, so
-- the non-negative ones below 2^31
imm32-bound : ℕ
imm32-bound = 2147483648

eqR : Reg → Reg → Bool
eqR a b = Data.String._==_ (showReg a) (showReg b)

regOf : Operand → Maybe Reg
regOf (reg r) = just r
regOf (mem _) = nothing
regOf (imm _) = nothing

immOf : Operand → Maybe ℕ
immOf (imm n) = just n
{-# CATCHALL #-}
immOf o       = nothing

-- does an operand read register `d` (a word in memory, through its base)
readsM : Mem → Reg → Bool
readsM (base r)        d = eqR r d
readsM (base+disp r _) d = eqR r d
{-# CATCHALL #-}
readsM m               d = false

readsO : Operand → Reg → Bool
readsO (reg r) d = eqR r d
readsO (mem m) d = readsM m d
readsO (imm _) d = false

-- PROTOTYPE (plan 0.165 step 3): `t := t / n` or `t % n` (`n ≥ 1`): the dividend in rax, sign-extended into rdx
-- (an allocated register: saved in rdi, Input1's, free inside an op, unless `t` is it), the divisor in r11
mvR : Reg → Reg → Program
mvR d s = if eqR d s then [] else mov (reg d) (reg s) ∷ []

divI : Reg → ℕ → Bool → Program
divI t n rem =
  if eqR t rdx
  then mvR rax rdx ++ cqto ∷ mov (reg r11) (imm n) ∷ idiv (reg r11) ∷ mvR rdx (if rem then rdx else rax)
  else mvR rax t ++ mov (reg rdi) (reg rdx) ∷ cqto ∷ mov (reg r11) (imm n) ∷ idiv (reg r11)
       ∷ mvR t (if rem then rdx else rax) ++ mov (reg rdx) (reg rdi) ∷ []

-- (plan 0.165 C1) a comparison's condition code, or its negation's (`true`: the jump when it is false)
ccOf : CmpOp → Bool → Cc
ccOf c-eq false = cc-e
ccOf c-ne false = cc-ne
ccOf c-lt false = cc-l
ccOf c-ge false = cc-ge
ccOf c-gt false = cc-g
ccOf c-le false = cc-le
ccOf c-eq true  = cc-ne
ccOf c-ne true  = cc-e
ccOf c-lt true  = cc-ge
ccOf c-ge true  = cc-l
ccOf c-gt true  = cc-le
ccOf c-le true  = cc-g

-- PROTOTYPE (plan 0.165 step 1): `t := (t o src)` as a 0/1 word, the condition set in the spare's low byte
cmpI : CmpOp → Reg → Operand → Program
cmpI o t src = cmp (reg t) src ∷ setcc (ccOf o false) r8 ∷ movzb t r8 ∷ []

arch : TwoAddrArch
arch = record
  { Reg = Reg ; Opnd = Operand ; Ins = Instr
  ; eqR = eqR ; regO = reg ; immO = imm ; regOf = regOf ; immOf = immOf ; readsO = readsO
  ; movI = mov ; addI = add ; subI = sub ; mulI = imul ; divI = divI ; cmpI = cmpI ; trapI = ud2
  ; spare = r8 ; imm-bound = imm32-bound }

-- ★ D635: x86-64's register SigOps: the chains, an operand in a register or in memory
reg-ops : RegOps
reg-ops = record { inline = TwoAddr.inline? arch ; inlineL = TwoAddr.inlineL arch ; mem-opnd = true ; imm-opnd = true ; alloc-any = false ; one-list = false ; align-1 = pred (Convention.sp-align-words sysv-x86-64) ; sig-clob = Once.Target.GpOrder.sclob Once.Target.X86-64.PhysReg.gp-order ; rkill = TwoAddr.killsL arch }

-- ★ the lowering
rsigop-x86 : ∀ {A B} → SigOpInfo A B → List Operand → Reg → Program
rsigop-x86 si rs d = TwoAddr.rsigop arch si rs d
