-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Arith.Backend.RiscV64.ExecArith  (Plan 0.54 Phase B / Option 2)
--
-- riscv64 instance of the generic block fold + memory effect. Unlike x86-64,
-- riscv64 lowers `sp` in the prologue and addresses scratch as `sp + 8·slot`, so
-- it USES the shared in-frame witness: `InFrame (Xmov-r-m sc _) = 8·slot < N`
-- (`N = 8·required-scratch` = the reserved frame). The frontier is `sp + N`
-- (= the entry sp), and `scratch-below` discharges `sp + 8·slot < sp + N` from
-- the slot bound (`+-monoʳ-<`). SAME obligation as x86-64, different witness.
------------------------------------------------------------------------

module Once.Arith.Backend.RiscV64.ExecArith where

open import Data.Unit.Base using (⊤)
open import Data.Nat.Base using (ℕ; suc; _*_; _+_; _<_)
open import Data.Nat.Properties using (+-monoʳ-<)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; sym; trans; cong)

open import Once.Arith.Backend.XInstr.Syntax
open import Once.Arith.Backend.RiscV64.Emit using (arith-reg)
open import Once.CCC.Target.RiscV64.Semantics
  using (State; mkstate; RegFile; Memory; readReg; writeMem; Word)
open import Once.Target.RiscV64.PhysReg using (Reg; sp)
open State
open import Once.Arith.Backend.RiscV64.Preserve using (module PreserveCore)
open PreserveCore using (step-of; step-of-preserves)
open Once.Arith.Backend.RiscV64.Preserve.AgreeCCC using (a-sp)
open import Once.Arith.Backend.RiscV64.MemPreserve using (module MemPreserveCore)
open MemPreserveCore using (AgreeMemFrom; AgreeMemFrom-refl; writeMem-below-preserves)
open import Once.Arith.Backend.RiscV64.StatePreserve
  using (module StatePreserveCore)
open StatePreserveCore using (PreservesCCCState; mkPresState; preserves-state-refl; preserves-state-trans)

-- The block's per-instruction in-frame witness: a spill's slot fits the reserved
-- frame `N`; other instructions carry no obligation.
InFrame : ℕ → XInstr → Set
InFrame N (Xmov-r-m sc _) = 8 * XScratch.slot sc < N
{-# CATCHALL #-}
InFrame N _               = ⊤

module _ (val : XInstr → State → Reg → Word) (N : ℕ) where

  scratch-addr : State → XScratch → Word
  scratch-addr s sc = readReg (regs s) sp + (8 * XScratch.slot sc)

  frontier : State → ℕ
  frontier s = readReg (regs s) sp + N

  scratch-below : ∀ s sc (src : XReg) fr → frontier s ≡ fr → 0 < fr → InFrame N (Xmov-r-m sc src) →
                  scratch-addr s sc < fr
  scratch-below s sc src fr f≡ _ inf rewrite sym f≡ = +-monoʳ-< (readReg (regs s) sp) inf

  open import Once.Arith.Backend.MemEffectCore
    {State} {Memory} {RegFile} {Reg}
    memory regs readReg writeMem AgreeMemFrom AgreeMemFrom-refl writeMem-below-preserves
    arith-reg scratch-addr frontier (InFrame N) scratch-below

  exec1 : XInstr → State → State
  exec1 i s = mkstate (step-of i (val i s) (regs s)) (mem-effect i s) (suc (pc s)) (halted s)

  Valid : State → ℕ → Set
  Valid _ fr = 0 < fr

  exec1-preserves : ∀ i s fr → frontier s ≡ fr → Valid s fr → InFrame N i → PreservesCCCState fr s (exec1 i s)
  exec1-preserves i s fr f≡ 0<fr inf =
    mkPresState (step-of-preserves i (val i s) (regs s)) (mem-preserves i s fr f≡ 0<fr inf)

  frontier-inv : ∀ i s fr → frontier s ≡ fr → Valid s fr → InFrame N i → frontier (exec1 i s) ≡ fr
  frontier-inv i s fr f≡ _ _ =
    trans (cong (_+ N) (sym (a-sp (step-of-preserves i (val i s) (regs s))))) f≡

  valid-inv : ∀ i s fr → frontier s ≡ fr → Valid s fr → InFrame N i → Valid (exec1 i s) fr
  valid-inv i s fr _ 0<fr _ = 0<fr

  import Once.Arith.Backend.ExecArithCore
  module ExecArithCore = Once.Arith.Backend.ExecArithCore
    PreservesCCCState preserves-state-refl preserves-state-trans
    frontier Valid (InFrame N) exec1 exec1-preserves frontier-inv valid-inv
    renaming (exec-block to exec-arith-block; exec-block-preserves to exec-arith-block-preserves)
