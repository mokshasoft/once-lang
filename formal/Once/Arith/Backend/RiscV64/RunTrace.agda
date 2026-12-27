-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Arith.Backend.RiscV64.RunTrace  (Plan 0.54 Phase B / Option 2)
--
-- riscv64 instance of the arch-generic `Arith.Backend.RunTraceCore`. Same
-- machine logic as x86-64; the ONLY arch difference is the arith `Payload`,
-- which threads the frame size `N`: `List XInstr × ℕ`, dispatched by
-- `uncurry (dispatch-arith val)`.
------------------------------------------------------------------------

module Once.Arith.Backend.RiscV64.RunTrace where

open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Bool.Base using (true)
open import Data.String.Base using (String)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Product.Base using (_×_; uncurry)
open import Data.List.Base using (List)

open import Once.Arith.Backend.XInstr.Syntax using (XInstr)
open import Once.Target.RiscV64.PhysReg using (Reg; a0)
open import Once.CCC.Target.RiscV64.Syntax using (Program; Instr; call-sym)
open import Once.CCC.Target.RiscV64.Semantics using (State; fetch; execInstr; Word; writeReg)
open import Once.IR.Semantics.Event using (SigOpEvent)
open State using (halted; pc; regs)
open import Once.Arith.Backend.RiscV64.Dispatch using (dispatch-arith)
import Once.Arith.Backend.RunTraceCore as Core
import Once.Arith.Backend.RunTraceMachine as RTM
open import Once.Adequacy.CPU.RiscV64.ABIMachine using (Callees)
open import Once.Adequacy.CPU.Callees using (call-by)
open import Once.Spec.Float.Dyadic using (binary64)

matchCall : Instr → Maybe String
matchCall (call-sym lbl) = just lbl
{-# CATCHALL #-}
matchCall _              = nothing

-- the core's form, from a state: a call here is one whatever the state (plan 0.159: x86-64's conditional jump to a
-- symbol reads it)
matchCallS : State → Instr → Maybe String
matchCallS _ = matchCall

ret-past : State → State
ret-past s = record s { pc = suc (pc s) }

-- Plan 0.111 S3b: AN EXTERNAL CALL IS THE CALLEE'S (`CPU.Callees.call-by`): the
-- implementation's callee for the symbol, run from the call; it returns where its
-- code leaves the machine, halts it (past the call, where the abstract machine's
-- halting SigOp stands), or runs out of memory.
ret-call-by : Callees → List SigOpEvent → String → State → Maybe State
ret-call-by = call-by (λ s → record (ret-past s) { halted = true })

module _ (val : XInstr → State → Reg → Word) (call : List SigOpEvent → String → State → Maybe State) where
  module RunTrace = Core.RunTrace State Program Instr (List XInstr × ℕ)
    halted pc fetch execInstr matchCallS call (uncurry (dispatch-arith val))
  -- D320: the same machine as a machine whose trace is read off by corecursion.
  module Run = RTM.RunMachine binary64 State Program Instr (List XInstr × ℕ)
    halted pc fetch execInstr matchCallS call (uncurry (dispatch-arith val))
    using (outObs; runN-events; δ)
