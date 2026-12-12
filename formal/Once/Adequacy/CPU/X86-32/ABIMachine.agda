-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.CPU.X86-32.ABIMachine — the x86-32 CPU model as a call
-- sees it (`Spec.ABI.Machine`, plan 0.111 S2.2, D769).
--
--   * `State` is the model's (`CCC.Target.X86-32.Semantics.State`).
--   * `reg` is the model's register read: the convention's register type is the
--     model's, its eight integer registers (`PhysReg.Reg`).
--   * `load` is the model's memory read at the address.
--   * `Resumes s s'`: `s'` is at the instruction after the call `s` is at, and
--     running.
--   * `Owned` is the calling program's own memory: the stack, heap and code
--     regions of the x86-32 runtime contract (`RuntimeParams.x86-32-runtime`, the
--     platform's). The Host's mutable state is not the program's (design
--     §2.6); that it lies outside these regions is where the platform contract
--     places the image and region (design §7), not an assumption made here.
------------------------------------------------------------------------

module Once.Adequacy.CPU.X86-32.ABIMachine where

open import Data.Bool using (false)
open import Data.Nat using (suc)
open import Data.Product using (_×_)
open import Data.Sum using (_⊎_)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Once.Spec.Word using (Carrier)
open import Once.Spec.ABI using (Machine)
open import Once.Target.Arch using (arch-numerics; x86-32)
open import Once.Target.X86-32.ABI using (fastcall-i386)
open import Once.Target.X86-32.PhysReg using (Reg)
open import Once.CCC.Target.X86-32.Semantics using (State; readReg; readMem)
open import Once.CCC.Target.X86-32.RuntimeParams using (x86-32-runtime)
open import Once.Memory.RuntimeContract using (module RuntimeContract)
open import Once.Memory.MemoryLayoutSemantics using (InRegion)
open import Once.Adequacy.CPU.Callees using (ImplCallees)

open RuntimeContract x86-32-runtime using (stack-bounds; heap-bounds; code-bounds)

Owned : Carrier → Set
Owned x = InRegion stack-bounds x ⊎ InRegion heap-bounds x ⊎ InRegion code-bounds x

machine : Machine Reg
machine = record
  { State   = State
  ; reg     = λ s r → readReg (State.regs s) r
  ; load    = λ s x → readMem (State.memory s) x
  ; Resumes = λ s s' → (State.pc s' ≡ suc (State.pc s)) × (State.halted s' ≡ false)
  ; Owned   = Owned
  }

-- an implementation's callees on x86-32
Callees : Set
Callees = ImplCallees machine fastcall-i386 (arch-numerics x86-32)
