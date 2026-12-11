-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Arith.Backend.X86-32.RunTrace  (Plan 0.54 Phase B / Option 2)
--
-- x86-32 instance of the arch-generic `Arith.Backend.RunTraceCore`: the
-- emit-and-continue SigOp-event trace over the concrete x86-32 machine with
-- arith-block dispatch. All machine logic lives in the core; this module only
-- supplies the x86-32 telescope (State/Program/Instr, fetch/execInstr, the
-- `call-sym` classifier, `ret-past`) + the arith payload.
--
-- As on x86-64/riscv64 the payload is the block and its scratch words (D394:
-- the dispatch enters the block's frame — pushes, borrowed registers, scratch).
------------------------------------------------------------------------

module Once.Arith.Backend.X86-32.RunTrace where

open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Bool.Base using (true)
open import Data.String.Base using (String)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Product.Base using (_×_; uncurry)
open import Data.List.Base using (List)

open import Once.Arith.Backend.XInstr.Syntax using (XInstr)
open import Once.Target.X86-32.PhysReg using (Reg; eax)
open import Once.CCC.Target.X86-32.Syntax using (Program; Instr; call-sym)
open import Once.CCC.Target.X86-32.Semantics using (State; fetch; execInstr; Word; writeReg)
open import Once.IR.Semantics.Event using (SigOpEvent)
open State using (halted; pc; regs)
open import Once.Arith.Backend.X86-32.Dispatch using (dispatch-arith)
import Once.Arith.Backend.RunTraceCore as Core
import Once.Arith.Backend.RunTraceMachine as RTM
open import Once.Spec.Float.Dyadic using (binary32)
open import Once.Adequacy.CPU.X86-32.ABIMachine using (Callees)

-- Classify a `call-sym` (the generic core's `matchCall`): reduces on the
-- `call-sym` constructor, so the trace loop still reduces definitionally.
matchCall : Instr → Maybe String
matchCall (call-sym lbl) = just lbl
{-# CATCHALL #-}
matchCall _              = nothing

-- Return past a `call` (the SigOp/subroutine returns to the next instruction).
ret-past : State → State
ret-past s = record s { pc = suc (pc s) }

-- Plan 0.105: the ABI's half of an EXTERNAL call. The callee leaves its
-- answer in the return register (`eax`, the `Output` role) and control
-- returns past the `call`. `answer` is what the world answered, as a word
-- (`CallAnswer.answer-at`), at the binary's log `h` before the call.
-- D320: a call with NO answer (its answer type is empty: an `exit`, the Host's
-- `leave`) does not return — the machine halts at it.
ret-with : Maybe Word → State → Maybe State
ret-with (just w) s = just (record (ret-past s) { regs = writeReg (regs s) eax w })
ret-with nothing  s = just (record s { halted = true })

ret-call : (List SigOpEvent → String → State → Maybe Word) → List SigOpEvent → String → State → Maybe State
ret-call answer h lbl s = ret-with (answer h lbl s) s

module _ (val : XInstr → State → Reg → Word) (answer : List SigOpEvent → String → State → Maybe Word) where
  module RunTrace = Core.RunTrace State Program Instr (List XInstr × ℕ)
    halted pc fetch execInstr matchCall (ret-call answer) (uncurry (dispatch-arith val))
    using (ArithEnv; EvExtractor; run-events; run-events-halted; run-events-noncall)
  -- D320: the same machine as a machine whose trace is read off by corecursion.
  module Run = RTM.RunMachine binary32 State Program Instr (List XInstr × ℕ)
    halted pc fetch execInstr matchCall (ret-call answer) (uncurry (dispatch-arith val))
    using (outObs; runN-events; δ)

-- Plan 0.111 S2.3 (D769): THE IMPLEMENTATION'S CALLEES reach the external call
-- here, beside the world's answer. S2 only threads them: the call still returns
-- the answer (`ret-call`); S3b makes it the callee's outcome (`Spec.ABI.Call.Outcome`).
ret-call-by : Callees → (List SigOpEvent → String → State → Maybe Word) → List SigOpEvent → String → State → Maybe State
ret-call-by cs answer = ret-call answer

-- the machine run at an implementation's callees (`Adequacy.CPU.X86-32.run-trace-x86-32`)
module Called (cs : Callees) (val : XInstr → State → Reg → Word) (answer : List SigOpEvent → String → State → Maybe Word) where
  module RunBy = RTM.RunMachine binary32 State Program Instr (List XInstr × ℕ)
    halted pc fetch execInstr matchCall (ret-call-by cs answer) (uncurry (dispatch-arith val))
    using (δ)
