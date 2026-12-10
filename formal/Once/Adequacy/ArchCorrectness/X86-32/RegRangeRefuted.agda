-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.ArchCorrectness.X86-32.RegRangeRefuted — `RegRange` IS REFUTABLE.
--
-- x86-32's copy of `X86-64.RegRangeRefuted` (read its header): the correspondence
-- pins `ecx eax ebx esp esi` and the realised, written `Gp`s `edi ebp`; the link
-- claim is a memory claim; `RunLow` is about the flat state. `edx` is free, so a
-- related state with `edx = modulus` refutes `RegRange` at every state the
-- simulation relates (and `Entry.entry-corr` / `RunLow.low-start` give one for
-- every program).
------------------------------------------------------------------------

open import Once.Spec.Name using (CanonicalName)
open import Once.IR.Semantics.Trace using (Interp)

module Once.Adequacy.ArchCorrectness.X86-32.RegRangeRefuted (o : CanonicalName) (ι : Interp) where

open import Data.Nat.Base using (zero; suc; _<_)
open import Data.Nat.Properties using (n≮n)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality.Core using (refl)

open import Once.Adequacy.ArchCorrectness.X86-32.ResourceBounds o ι
  using (x86-32-frame-semantics)
import Once.Adequacy.ArchCorrectness.X86-32.FlatCorrespondence as FCx
import Once.Adequacy.ArchCorrectness.X86-32.FlatSimulation as FSimx
import Once.Adequacy.ArchCorrectness.FlatCore.RunLow as RLx
import Once.CCC.Target.X86-32.Semantics as X
import Once.Spec.Word as W32
module W = W32.Width 32
  using (modulus)
open import Once.CCC.Machine.SMCore using (AbstractTrace)
open import Once.CCC.Target.X86-32.Syntax using (slot-size)
open import Once.Target.X86-32.PhysReg using (edx; Reg)
open import Once.CCC.Machine.Flat using (module FlatMachine)

private
  FS = x86-32-frame-semantics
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

-- the state with `edx`, the register no role holds, out of range
bump : X.State → X.State
bump s = record s { regs = X.writeReg (X.State.regs s) edx W.modulus }

-- …and the correspondence cannot tell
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
    -- a `Gp`'s register is `edi` or `ebp`: never `edx`
    gp = λ where
      zero    → gp-eq d zero
      (suc i) → gp-eq d (suc i)

-- THE REFUTATION: the old `RegRange` contradicts every state the simulation relates.
reg-range-refuted : EveryRegRange
                  → ∀ {hv : FC.HeapView}
                      (prog : AbstractTrace) (fs : FlatMachine.FlatState {FS}) (s : X.State)
                  → RLx.RunLow o FS slot-size refl prog fs
                  → CC.CompiledCorr hv prog fs s
                  → ⊥
reg-range-refuted rr prog fs s run cc = n≮n W.modulus (rr prog fs (bump s) edx run (corr-bump prog fs s cc))
