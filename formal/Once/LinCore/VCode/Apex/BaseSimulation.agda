-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Apex.BaseSimulation (was `VApex`, T4b) — plan 0.159 R2b: ★ THE BASE SIMULATION AT THE APEX
-- INSTANCE. `VCode.Sim.Base.Assembly.BB` applied where the accepted apex facts (D739) are
-- proved: a machine `Mach` (the core's format and answers its own), its
-- literal load and words (`Machine.Literals`), the emission's sizing
-- (`VCode.Compile.Emit.Emit.frOf`), the lowering's program (`VCode.Sim.Owed.Function.F.Prog`, the
-- recognised folds found by `find-fold`) and main's start memory after
-- `c-start` (`VCode.Apex.OwedInstance.Start.m₀`).
--
-- `owed` builds `BB.Owed` from the proved pieces; what is still owed is
-- the record `Rest` (the arch's inline add, `rsig`, which `Target.<arch>.VRSig`
-- proves at each arch, and the cell cases of D740). As a case lands, its
-- field leaves `Rest` and `owed` takes the proof.
--
-- ★★ `vlowered`: with `Rest`, the lowering's run as `VCode.Layers` takes it
-- (`VLowered ds f Wι []`) at this instance.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ)
open import Data.Bool.Base using (true)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
open import Once.IR.Semantics.Trace using (Interp)
open import Once.LinCore.Core.FlatTypes using (Base)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)

module Once.LinCore.VCode.Apex.BaseSimulation (Mach : FrameSemantics) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax (fs-numerics Mach) using (One; Defs; LTm; Sig; sdom; scod; ⌜_⌝; toF)
open import Once.LinCore.CoreOpt.Recognise.Table (fs-numerics Mach) using (isOp)
open import Once.LinCore.Core.Meaning (fs-numerics Mach) (fs-ffi Mach) using (opF)
open import Once.LinCore.Image.Machine (fs-numerics Mach) bw using (Codeᴵ)
open import Once.LinCore.Image.Run (fs-numerics Mach) (fs-ffi Mach) bw using (Ret; StepI)
open import Once.LinCore.Image.Configurations (fs-numerics Mach) bw using (_∣_; Sh; Cfg)
open import Once.LinCore.Image.Universe (fs-numerics Mach) bw using (module Univ; module Program)
open import Once.LinCore.Core.Values (fs-numerics Mach) bw using (MV; mvF)
open import Once.LinCore.Events.Semantics (fs-numerics Mach) (fs-ffi Mach) bw using (er; OpPath; halted)
open import Once.LinCore.Events.Total (fs-numerics Mach) (fs-ffi Mach) bw using (WTr)
open import Once.LinCore.Machine.OpStep (fs-numerics Mach) (fs-ffi Mach) bw using (module Agree; evsOf)
open import Once.LinCore.Machine.Literals Mach bw using (ldConst; wordOf)
import Once.LinCore.Events.BudgetSound
import Once.LinCore.VCode.Layers
import Once.LinCore.VCode.Sim.Base.Assembly
import Once.LinCore.VCode.Apex.Instance
import Once.LinCore.VCode.Trace.LoweredWithTrace

module Apex {Γ} (ds : Defs Γ) (f : LTm Γ One One)
            -- the emission's register count and the arch's register SigOps (`VCode.Compile.Emit.Emit`)
            (k : ℕ) (ro : RegOps)
            (ι : Interp)
            -- the world's contracts (`VCode.Sim.Base.Assembly.BB`'s own parameters: the machine's answers to an op)
            (o-op : ∀ {s : Sig} {x : MV ⌜ sdom s ⌝} {y₀ tp L L′}
                  → OpPath (opF s (toF (sdom s) (er x))) tp (inj₁ y₀)
                  → WTr (Once.LinCore.Events.BudgetSound.W.Wι (fs-numerics Mach) (fs-ffi Mach) bw ι) L tp L′
                  → ∀ fs → LocState.ev-log (FlatMachine.FlatState.floc {Mach} fs) ≡ L
                  → Agree.OpVal {Mach} (Program.U ds f) wordOf s x (mvF (scod s) y₀) (evsOf tp) fs)
            (o-opend : ∀ {s : Sig} {x : MV ⌜ sdom s ⌝} {tp L L′} → s ∈ Univ.ops (Program.U ds f)
                  → OpPath (opF s (toF (sdom s) (er x))) tp (inj₂ halted)
                  → WTr (Once.LinCore.Events.BudgetSound.W.Wι (fs-numerics Mach) (fs-ffi Mach) bw ι) L tp L′
                  → ∀ fs → LocState.ev-log (FlatMachine.FlatState.floc {Mach} fs) ≡ L
                  → Agree.OpHalt {Mach} (Program.U ds f) wordOf s x (evsOf tp) fs)
            -- master's start state's frame and registers, and the image the flat machine runs
            (entry-frame : FrameSemantics.Frame Mach) (entry-regs : Registers Mach) (image : AbstractTrace) where

  -- the instance's names are `VCode.Apex.Instance.I`'s (applied in place: no module of the cone is applied here, an
  -- application copies its whole signature, and `VCode.Sim.Base.Assembly.BB`'s inner applications with it)

  T₀ : Sh
  T₀ = One ∷ [] ∣ One ∷ []

  -- `VCode.Sim.Base.Assembly.BB`'s case, at the instance
  Case : ∀ {sh U′ sh′ U″} {c : Codeᴵ sh U′} {r : Ret U′ T₀} {m : Cfg sh} {n : ℕ} {t} {c′ : Codeᴵ sh′ U″} {r′ : Ret U″ T₀}
           {m′ : Cfg sh′} {n′ : ℕ} → StepI c r m n t c′ r′ m′ n′ → Set
  Case st = Once.LinCore.VCode.Sim.Base.Assembly.BB.Case (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst (Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image) wordOf ι
              (λ {s} {x} {y₀} {tp} {L} {L′} → o-op {s} {x} {y₀} {tp} {L} {L′})
              (λ {s} {x} {tp} {L} {L′} → o-opend {s} {x} {tp} {L} {L′})
              (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VCode.Apex.Instance.I.m₀ Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VCode.Apex.Instance.I.fP Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VCode.Apex.Instance.I.fL Mach bw ds f k ro entry-frame entry-regs image) st

  -- ★ what is still owed: the arch's inline add, and the cell cases (D740)
  record Rest : Set₁ where
    field
      -- the arch computes a recognised add on registers (`Target.<arch>.VRSig`)
      rsig : ∀ e (s : Sig) → isOp e s ≡ true → ∀ ls → FrameSemantics.fs-rsig Mach (Sig.info s) ls ≡ true

  -- ★★ `BB.Owed` at the instance: the proved apex facts (`VCode.Apex.Instance`), and `Rest`
  owed : Rest → Once.LinCore.VCode.Sim.Base.Assembly.BB.Owed (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst (Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image) wordOf ι
              (λ {s} {x} {y₀} {tp} {L} {L′} → o-op {s} {x} {y₀} {tp} {L} {L′})
              (λ {s} {x} {tp} {L} {L′} → o-opend {s} {x} {tp} {L} {L′})
              (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VCode.Apex.Instance.I.m₀ Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VCode.Apex.Instance.I.fP Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VCode.Apex.Instance.I.fL Mach bw ds f k ro entry-frame entry-regs image)
  owed R = record
    { arch        = Once.LinCore.VCode.Apex.Instance.I.arch Mach bw ds f k ro entry-frame entry-regs image rsig
    ; o-lit       = Once.LinCore.VCode.Apex.Instance.I.o-lit Mach bw ds f k ro entry-frame entry-regs image
    ; o-run₀      = Once.LinCore.VCode.Apex.Instance.I.o-run₀ Mach bw ds f k ro entry-frame entry-regs image
    ; o-fs₀       = Once.LinCore.VCode.Apex.Instance.I.o-fs₀ Mach bw ds f k ro entry-frame entry-regs image
    ; o-start-log = Once.LinCore.VCode.Apex.Instance.I.o-start-log Mach bw ds f k ro entry-frame entry-regs image
    ; o-fr        = Once.LinCore.VCode.Apex.Instance.I.o-fr Mach bw ds f k ro entry-frame entry-regs image
    ; o-made      = Once.LinCore.VCode.Apex.Instance.I.o-made Mach bw ds f k ro entry-frame entry-regs image
    ; o-fn        = Once.LinCore.VCode.Apex.Instance.I.o-fn Mach bw ds f k ro entry-frame entry-regs image
    ; o-tfn       = Once.LinCore.VCode.Apex.Instance.I.o-tfn Mach bw ds f k ro entry-frame entry-regs image }
    where open Rest R

  -- ★★ the lowering's run as LayerSim takes it, at this instance (`VCode.Sim.Base.Assembly.BB.Sim.vlowered`)
  vlowered : Rest → Once.LinCore.VCode.Layers.VLowered (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ldConst (Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image) ds f
                      (Once.LinCore.Events.BudgetSound.W.Wι (fs-numerics Mach) (fs-ffi Mach) bw ι) []
  vlowered R = Once.LinCore.VCode.Sim.Base.Assembly.BB.Sim.vlowered (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst (Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image) wordOf ι
              (λ {s} {x} {y₀} {tp} {L} {L′} → o-op {s} {x} {y₀} {tp} {L} {L′})
              (λ {s} {x} {tp} {L} {L′} → o-opend {s} {x} {tp} {L} {L′})
              (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VCode.Apex.Instance.I.m₀ Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VCode.Apex.Instance.I.fP Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VCode.Apex.Instance.I.fL Mach bw ds f k ro entry-frame entry-regs image) (owed R)

  -- ★★ (D744) with the residue's traces, as the windowed emission takes it (`VCode.Sim.Base.Assembly.BB.Sim.vloweredT`)
  vloweredT : Rest → Once.LinCore.VCode.Trace.LoweredWithTrace.T.VLoweredT (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ldConst (Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image) ds f
                       (Once.LinCore.Events.BudgetSound.W.Wι (fs-numerics Mach) (fs-ffi Mach) bw ι) []
  vloweredT R = Once.LinCore.VCode.Sim.Base.Assembly.BB.Sim.vloweredT (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst (Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image) wordOf ι
              (λ {s} {x} {y₀} {tp} {L} {L′} → o-op {s} {x} {y₀} {tp} {L} {L′})
              (λ {s} {x} {tp} {L} {L′} → o-opend {s} {x} {tp} {L} {L′})
              (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VCode.Apex.Instance.I.m₀ Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VCode.Apex.Instance.I.fP Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VCode.Apex.Instance.I.fL Mach bw ds f k ro entry-frame entry-regs image) (owed R)
