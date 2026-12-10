-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.CPU.RiscV64.ABIMachine — the riscv64 CPU model as a call
-- sees it (`Spec.ABI.Machine`, plan 0.111 S2.2, D769).
--
--   * `State` is the model's (`CCC.Target.RiscV64.Semantics.State`).
--   * `reg` reads a register of the convention's file (`Target.RiscV64.ABI.GPR`,
--     all 32) in the model's: a register the model has (`fromPhys`, `fp` = `s0`)
--     is read there; one it lacks (`gp tp t5 t6 s5`–`s11`) reads the fixed word
--     `absent-word`. So `Frame.regs` holds on the model for those trivially; that
--     a real stub keeps them is the S2.6 stub sweep's (design §2.4, S0).
--   * `load` is the model's memory read at the address.
--   * `Resumes s s'`: `s'` is at the instruction after the call `s` is at, and
--     running.
--   * `Owned` is the calling program's own memory: the stack, heap and code
--     regions of the riscv64 runtime contract (`RuntimeParams.rv64-runtime`,
--     the platform's). The Host's mutable state is not the program's (design
--     §2.6); that it lies outside these regions is where the platform contract
--     places the image and region (design §7), not an assumption made here.
------------------------------------------------------------------------

module Once.Adequacy.CPU.RiscV64.ABIMachine where

open import Data.Bool using (false)
open import Data.Maybe using (Maybe; just; nothing; maybe)
open import Data.Nat using (suc)
open import Data.Product using (_×_)
open import Data.Sum using (_⊎_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)
open import Once.Spec.Word using (Carrier)
open import Once.Spec.ABI using (Machine)
open import Once.Target.Arch using (arch-numerics; riscv64)
open import Once.Target.RiscV64.ABI using (GPR; fromPhys; lp64-riscv64)
import Once.Target.RiscV64.ABI as G
import Once.Target.RiscV64.PhysReg as P
open import Once.CCC.Target.RiscV64.Semantics using (State; readReg; readMem)
open import Once.CCC.Target.RiscV64.RuntimeParams using (rv64-runtime)
open import Once.Memory.RuntimeContract using (module RuntimeContract)
open import Once.Memory.MemoryLayoutSemantics using (InRegion)
open import Once.Adequacy.CPU.Callees using (ImplCallees)

-- the model's register for a register of the convention, if it has one
toPhys : GPR → Maybe P.Reg
toPhys G.zero = just P.zero
toPhys G.ra   = just P.ra
toPhys G.sp   = just P.sp
toPhys G.gp   = nothing
toPhys G.tp   = nothing
toPhys G.t0   = just P.t0
toPhys G.t1   = just P.t1
toPhys G.t2   = just P.t2
toPhys G.s0   = just P.fp
toPhys G.s1   = just P.s1
toPhys G.a0   = just P.a0
toPhys G.a1   = just P.a1
toPhys G.a2   = just P.a2
toPhys G.a3   = just P.a3
toPhys G.a4   = just P.a4
toPhys G.a5   = just P.a5
toPhys G.a6   = just P.a6
toPhys G.a7   = just P.a7
toPhys G.s2   = just P.s2
toPhys G.s3   = just P.s3
toPhys G.s4   = just P.s4
toPhys G.s5   = nothing
toPhys G.s6   = nothing
toPhys G.s7   = nothing
toPhys G.s8   = nothing
toPhys G.s9   = nothing
toPhys G.s10  = nothing
toPhys G.s11  = nothing
toPhys G.t3   = just P.t3
toPhys G.t4   = just P.t4
toPhys G.t5   = nothing
toPhys G.t6   = nothing

-- …the inverse of `fromPhys` on the model's registers
toPhys-fromPhys : ∀ r → toPhys (fromPhys r) ≡ just r
toPhys-fromPhys P.zero = refl
toPhys-fromPhys P.ra   = refl
toPhys-fromPhys P.sp   = refl
toPhys-fromPhys P.fp   = refl
toPhys-fromPhys P.a0   = refl
toPhys-fromPhys P.a1   = refl
toPhys-fromPhys P.a2   = refl
toPhys-fromPhys P.a3   = refl
toPhys-fromPhys P.a4   = refl
toPhys-fromPhys P.a5   = refl
toPhys-fromPhys P.a6   = refl
toPhys-fromPhys P.a7   = refl
toPhys-fromPhys P.s1   = refl
toPhys-fromPhys P.s2   = refl
toPhys-fromPhys P.s3   = refl
toPhys-fromPhys P.s4   = refl
toPhys-fromPhys P.t0   = refl
toPhys-fromPhys P.t1   = refl
toPhys-fromPhys P.t2   = refl
toPhys-fromPhys P.t3   = refl
toPhys-fromPhys P.t4   = refl

-- what a register the model lacks reads
absent-word : Carrier
absent-word = 0

reg : State → GPR → Carrier
reg s g = maybe (readReg (State.regs s)) absent-word (toPhys g)

-- a model register, read through the convention, is the model's
reg-fromPhys : ∀ s r → reg s (fromPhys r) ≡ readReg (State.regs s) r
reg-fromPhys s r = cong (maybe (readReg (State.regs s)) absent-word) (toPhys-fromPhys r)

open RuntimeContract rv64-runtime using (stack-bounds; heap-bounds; code-bounds)

Owned : Carrier → Set
Owned x = InRegion stack-bounds x ⊎ InRegion heap-bounds x ⊎ InRegion code-bounds x

machine : Machine GPR
machine = record
  { State   = State
  ; reg     = reg
  ; load    = λ s x → readMem (State.memory s) x
  ; Resumes = λ s s' → (State.pc s' ≡ suc (State.pc s)) × (State.halted s' ≡ false)
  ; Owned   = Owned
  }

-- an implementation's callees on riscv64
Callees : Set
Callees = ImplCallees machine lp64-riscv64 (arch-numerics riscv64)
