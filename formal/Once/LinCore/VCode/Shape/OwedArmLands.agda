-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Shape.OwedArmLands — plan 0.159 (P2–P11): ★ WHAT THE LOOPS NOT YET PROVED OWE THE LOWERING'S
-- SIMULATION, as one postulate — for the programs that have such a key (`Shape.NoArm.noArm?`; list-sum has none).
--
-- A call of a key whose block is its own loop (`VCode.Sim.Base.WhichCall.ArmKey`: a store map, a tree's walk) lands
-- (`VCode.Sim.Base.Assembly.BB.ArmLands`), at the apex's instance (`VCode.Apex.Instance`): the lowering's program and
-- sizing, never an arbitrary one. Each shape's proof (one invariant per walk) discharges its keys; the module goes with
-- the last, before the branch lands on master.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Product.Base using (proj₁)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
open import Once.IR.Semantics.Trace using (Interp)
open import Once.LinCore.Core.FlatTypes using (Base)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi)
open import Once.CCC.Machine.SMCore using (LocState; Registers; AbstractTrace; RegOps)
open import Once.CCC.Machine.Flat using (module FlatMachine)

module Once.LinCore.VCode.Shape.OwedArmLands (Mach : FrameSemantics) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax (fs-numerics Mach) using (One; Defs; LTm; Sig; sdom; scod; ⌜_⌝; toF)
open import Once.LinCore.Core.Meaning (fs-numerics Mach) (fs-ffi Mach) using (opF)
open import Once.LinCore.Image.Universe (fs-numerics Mach) bw using (module Univ; module Program)
open import Once.LinCore.Core.Values (fs-numerics Mach) bw using (MV; mvF)
open import Once.LinCore.Events.Semantics (fs-numerics Mach) (fs-ffi Mach) bw using (er; OpPath; halted)
open import Once.LinCore.Events.Total (fs-numerics Mach) (fs-ffi Mach) bw using (WTr)
open import Once.LinCore.Machine.OpStep (fs-numerics Mach) (fs-ffi Mach) bw using (module Agree; evsOf)
open import Once.LinCore.Machine.Literals Mach bw using (ldConst; wordOf)
import Once.LinCore.Events.BudgetSound
import Once.LinCore.VCode.Sim.Base.Assembly
import Once.LinCore.VCode.Apex.Instance
import Once.LinCore.VCode.Shape.NoArm

module Lands {Γ} (ds : Defs Γ) (f : LTm Γ One One) (k : ℕ) (ro : RegOps) (ι : Interp)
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
             (entry-frame : FrameSemantics.Frame Mach) (entry-regs : Registers Mach) (image : AbstractTrace) where
  -- ★★ what the loops not yet proved owe, where a key IS its own loop (`Shape.NoArm` fails)
  postulate
    arm-lands-owed : ¬ Once.LinCore.VCode.Shape.NoArm.NoArm (fs-numerics Mach) (fs-ffi Mach) bw (Program.U ds f) → Once.LinCore.VCode.Sim.Base.Assembly.BB.ArmLands (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst (Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image) wordOf ι (λ {s} {x} {y₀} {tp} {L} {L′} → o-op {s} {x} {y₀} {tp} {L} {L′}) (λ {s} {x} {tp} {L} {L′} → o-opend {s} {x} {tp} {L} {L′}) (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VCode.Apex.Instance.I.m₀ Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VCode.Apex.Instance.I.fP Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VCode.Apex.Instance.I.fL Mach bw ds f k ro entry-frame entry-regs image)

  private
    -- (the narrowing) with no arm key, a call of one is never made: its key is the universe's (`CIn`)
    byArm : Dec (Once.LinCore.VCode.Shape.NoArm.NoArm (fs-numerics Mach) (fs-ffi Mach) bw (Program.U ds f)) → Once.LinCore.VCode.Sim.Base.Assembly.BB.ArmLands (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst (Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image) wordOf ι (λ {s} {x} {y₀} {tp} {L} {L′} → o-op {s} {x} {y₀} {tp} {L} {L′}) (λ {s} {x} {tp} {L} {L′} → o-opend {s} {x} {tp} {L} {L′}) (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VCode.Apex.Instance.I.m₀ Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VCode.Apex.Instance.I.fP Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VCode.Apex.Instance.I.fL Mach bw ds f k ro entry-frame entry-regs image)
    byArm (yes na) a _ c _ = ⊥-elim (Once.LinCore.VCode.Shape.NoArm.no-arm (fs-numerics Mach) (fs-ffi Mach) bw {Program.U ds f} na (proj₁ c) a)
    byArm (no ¬na) = arm-lands-owed ¬na

  -- ★ the calls of arm keys land: proved for a program with none (list-sum), owed for the others
  arm-lands : Once.LinCore.VCode.Sim.Base.Assembly.BB.ArmLands (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst (Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image) wordOf ι (λ {s} {x} {y₀} {tp} {L} {L′} → o-op {s} {x} {y₀} {tp} {L} {L′}) (λ {s} {x} {tp} {L} {L′} → o-opend {s} {x} {tp} {L} {L′}) (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VCode.Apex.Instance.I.m₀ Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VCode.Apex.Instance.I.fP Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VCode.Apex.Instance.I.fL Mach bw ds f k ro entry-frame entry-regs image)
  arm-lands = byArm (Once.LinCore.VCode.Shape.NoArm.noArm? (fs-numerics Mach) (fs-ffi Mach) bw (Program.U ds f))
