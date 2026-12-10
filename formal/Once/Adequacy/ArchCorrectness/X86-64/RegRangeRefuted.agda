-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.ArchCorrectness.X86-64.RegRangeRefuted — `RegRange` IS REFUTABLE.
--
-- Plan 0.159 (the user, 2026-12-10: "Certified has no unproved parameters"), the
-- first step of proving `ResourceBounds.RegRange`: before proving it, check it can
-- be true. It cannot. `RegRange` claims EVERY register of EVERY machine state `s`
-- related to a run state by `CompiledCorr` holds a word. The correspondence pins
-- only the registers it names (`rdi rax r12 rsp r15`, the realised and written
-- `Gp`s `r13 r14 rbx rbp`); `pc-off` reads the pc, `ret-eq` memory (x86-64's
-- link claim is a memory claim), `code-eq` nothing of `s`; `RunLow` is about the
-- flat state alone. So `rcx` is free: set it to `modulus` and every premise still
-- holds while the conclusion reads `modulus < modulus`.
--
-- The emitted code is not at fault: the real register file is 64 bits wide. The
-- statement is: it quantifies over MODEL states (`X.Word = ℕ`), not over the
-- states a run from the loader reaches. Same lesson as D104, one layer over: a
-- residual whose premises do not mention what its conclusion bounds is asking
-- the wrong layer.
--
-- What it costs: `RegRange o ι` holds only if NO simulated state exists, and the
-- simulation builds one for every program (`Entry.entry-corr`, `RunLow.low-start`).
-- So `Certified`, applied to any argument for this parameter, is proved from an
-- uninhabited type: as it stands the x86-64 part of the apex says nothing until
-- `RegRange` is restated (a range invariant of the reachable machine states).
------------------------------------------------------------------------

open import Once.Spec.Name using (CanonicalName)
open import Once.IR.Semantics.Trace using (Interp)

module Once.Adequacy.ArchCorrectness.X86-64.RegRangeRefuted (o : CanonicalName) (ι : Interp) where

open import Data.Nat.Base using (ℕ; zero; suc; _<_)
open import Data.Nat.Properties using (n≮n)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality.Core using (refl)

open import Once.Adequacy.ArchCorrectness.X86-64.ResourceBounds o ι
  using (x86-64-frame-semantics)
import Once.Adequacy.ArchCorrectness.X86-64.FlatCorrespondence as FCx
import Once.Adequacy.ArchCorrectness.X86-64.FlatSimulation as FSimx
import Once.Adequacy.ArchCorrectness.FlatCore.RunLow as RLx
import Once.CCC.Target.X86-64.Semantics as X
import Once.Spec.Word as W64
module W = W64.Width 64
  using (modulus)
open import Once.CCC.Machine.SMCore using (AbstractTrace)
open import Once.CCC.Target.X86-64.Syntax using (slot-size)
open import Once.Target.X86-64.PhysReg using (rcx; Reg)
open import Once.CCC.Machine.Flat using (module FlatMachine)

private
  FS = x86-64-frame-semantics
  module CC = FSimx.CompiledCorrespondence o FS refl refl
  module FC = FCx.FlatCorrespondence FS refl

-- D765: the statement `RegRange` HAD — every register of every related state.
-- `ResourceBounds.RegRange` now bounds only the word `out-nz` tests, at its site;
-- this module stays as the record of why (checked from `Once.Certified`).
EveryRegRange : Set₁
EveryRegRange =
  ∀ {hv : FC.HeapView} (prog : AbstractTrace) (fs : FlatMachine.FlatState {FS}) (s : X.State) (r : Reg)
  → RLx.RunLow o FS slot-size refl prog fs
  → CC.CompiledCorr hv prog fs s
  → X.readReg (X.State.regs s) r < W.modulus

-- the state with `rcx`, the register no role holds, out of range
bump : X.State → X.State
bump s = record s { regs = X.writeReg (X.State.regs s) rcx W.modulus }

-- …and the correspondence cannot tell: every field reads a register it names,
-- memory, the pc or the halt flag, none of which `bump` changes
corr-bump : ∀ {hv : FC.HeapView}
              (prog : AbstractTrace) (fs : FlatMachine.FlatState {FS}) (s : X.State)
          → CC.CompiledCorr hv prog fs s → CC.CompiledCorr hv prog fs (bump s)
corr-bump prog fs s cc = record
  { dataCorr = record
      { in1-eq      = in1-eq d
      ; out-eq      = out-eq d
      ; gp-eq       = gp
      ; clos-eq     = clos-eq d
      ; halt-eq     = halt-eq d
      ; sp-eq       = sp-eq d
      ; frontier-eq = frontier-eq d
      ; dom-fresh   = dom-fresh d
      ; dom-written = dom-written d
      ; dom-sized   = dom-sized d
      ; heap-eq     = heap-eq d
      ; lo-le       = lo-le d
      ; lim-eq      = lim-eq d
      ; rdead-def   = rdead-def d
      ; stack-eq    = stack-eq d
      }
  ; pc-off  = CC.CompiledCorr.pc-off cc
  ; ret-eq  = CC.CompiledCorr.ret-eq cc
  ; code-eq = CC.CompiledCorr.code-eq cc
  }
  where
    d = CC.CompiledCorr.dataCorr cc
    open FC.FlatCorr
    -- a `Gp`'s register is `r13`, `r14`, `rbx` or `rbp`: never `rcx`
    gp = λ where
      zero                → gp-eq d zero
      (suc zero)          → gp-eq d (suc zero)
      (suc (suc zero))    → gp-eq d (suc (suc zero))
      (suc (suc (suc i))) → gp-eq d (suc (suc (suc i)))

-- THE REFUTATION: the old `RegRange` contradicts every state the simulation relates.
reg-range-refuted : EveryRegRange
                  → ∀ {hv : FC.HeapView}
                      (prog : AbstractTrace) (fs : FlatMachine.FlatState {FS}) (s : X.State)
                  → RLx.RunLow o FS slot-size refl prog fs
                  → CC.CompiledCorr hv prog fs s
                  → ⊥
reg-range-refuted rr prog fs s run cc = n≮n W.modulus (rr prog fs (bump s) rcx run (corr-bump prog fs s cc))
