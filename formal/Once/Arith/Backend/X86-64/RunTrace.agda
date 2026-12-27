-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Arith.Backend.X86-64.RunTrace  (Plan 0.54 Phase B / Option 2)
--
-- x86-64 instance of the arch-generic `Arith.Backend.RunTraceCore`: the
-- emit-and-continue SigOp-event trace over the concrete x86-64 machine with
-- arith-block dispatch. All machine logic lives in the core; this module only
-- supplies the x86-64 telescope (State/Program/Instr, fetch/execInstr, the
-- `call-sym` classifier, `ret-past`) + the arith payload (`List XInstr`, with
-- `val` baked into `dispatch-arith`).
------------------------------------------------------------------------

module Once.Arith.Backend.X86-64.RunTrace where

open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Bool.Base using (Bool; true; false)
open import Data.String.Base using (String)
open import Data.Nat.Base using (ℕ; suc)
open import Data.List.Base using (List)

open import Data.Product.Base using (_×_; uncurry)

open import Once.Arith.Backend.XInstr.Syntax using (XInstr)
open import Once.Target.X86-64.PhysReg using (Reg; rax)
open import Once.CCC.Target.X86-64.Syntax using (Program; Instr; call-sym; ja-sym; jae-sym)
open import Once.CCC.Target.X86-64.Semantics using (State; fetch; execInstr; Word; writeReg; ja-fires; jae-fires)
open import Once.IR.Semantics.Event using (SigOpEvent)
open State using (halted; pc; regs)
open import Once.Arith.Backend.X86-64.Dispatch using (dispatch-arith)
import Once.Arith.Backend.RunTraceCore as Core
import Once.Arith.Backend.RunTraceMachine as RTM
open import Once.Spec.Float.Dyadic using (binary64)
open import Once.Adequacy.CPU.X86-64.ABIMachine using (Callees)
open import Once.Adequacy.CPU.Callees using (call-by)

-- Classify a call (the generic core's `matchCall`): reduces on the
-- `call-sym` constructor, so the trace loop still reduces definitionally.
-- (plan 0.159) A conditional jump to a symbol is its call where it jumps (the room check's failure,
-- `ja once_exhausted`: the Host ends the run, so no return is read), and no call where it falls through.
fires : Bool → String → Maybe String
fires true  lbl = just lbl
fires false lbl = nothing

matchCall : State → Instr → Maybe String
matchCall s (call-sym lbl) = just lbl
matchCall s (ja-sym lbl)   = fires (ja-fires s) lbl
matchCall s (jae-sym lbl)  = fires (jae-fires s) lbl
{-# CATCHALL #-}
matchCall s _              = nothing

-- Return past a `call` (the SigOp/subroutine returns to the next instruction).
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
    halted pc fetch execInstr matchCall call (uncurry (dispatch-arith val))
    using (ArithEnv; EvExtractor; run-events; run-events-halted; run-events-noncall)
  -- D320: the same machine as a machine whose trace is read off by corecursion.
  module Run = RTM.RunMachine binary64 State Program Instr (List XInstr × ℕ)
    halted pc fetch execInstr matchCall call (uncurry (dispatch-arith val))
    using (outObs; runN-events; δ)
