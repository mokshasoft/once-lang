-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Apex.Lowered (was `VApexL`, T4b) — plan 0.159 (D743 item 7, D744): ★★ THE REGISTER
-- PATH'S `Lowered` AT THE APEX INSTANCE. The joint, assembled:
--   * the VCode run with its residue traces (`VCode.Apex.MachineWorld.W.vloweredT`: VBase's
--     base simulation at `fs-interp Mach`, the ops dispatched by
--     `Machine.Op.OM.Dispatch` under `decl`);
--   * the windowed emission (`VCode.Emit.StepResidue.Steps.ImageFacts.stepSimG`) over
--     the instance's program `Pv` and sizing `fr` (`VCode.Apex.Instance.I`, opaque), the
--     image `progC mainV Pv` (by definition, `img = refl`), the small facts
--     `lc`, `nu`, `frq` (`VCode.Apex.EmissionFacts`), the arch's `I`, `kg`;
--   * its start (`VCode.Emit.Start`: master's state, `c-start`, main's frame
--     related; the VCode start is the emission's, `VCode.Apex.InstanceUnsealed`);
--   * `VCode.LayersWindowed.lowered-ofG`.
--
-- Open, as module parameters: `decl` (this program's ops declared by the
-- machine's world), the arch's `rsig`, `I`, `kg`, and the checker's results
-- over the instance's program — `pv` (`VCode.Check.FromShape.P.Pv` of every function of
-- `Pv`, as `VCode.Check.FromShape.P.pv-of` gives it) and main's (`MainAt`: `VShMain`'s
-- `MainFacts` at `Pv`, its no-parameters conjunct `refl`).
-- (D700: `Pv` is the instance's own spelling, `VCode.Apex.Instance.I.Pv`; no other
-- spelling of the program is compared with it.)
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _≤_)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All)
open import Data.Bool.Base using (true; false)
open import Data.Maybe.Base using (nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; subst; sym)
open import Once.SigOp.Info using (SigOpInfo)
open import Once.LinCore.Core.FlatTypes using (Base)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
import Data.Nat
open import Once.Denotation.Program using (Declared-at)
import Once.IR.Semantics.Trace

module Once.LinCore.VCode.Apex.Lowered (Mach : FrameSemantics) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax (fs-numerics Mach) using (One; Defs; LTm; Sig)
open import Once.LinCore.CoreOpt.Recognise.Table (fs-numerics Mach) using (isOp)
open import Once.LinCore.Image.Universe (fs-numerics Mach) bw using (univ; module Univ; module Program)
open import Once.LinCore.VCode.Compile.Lower (fs-numerics Mach) bw using (module ProgramV)
open import Once.LinCore.VCode.Syntax (fs-numerics Mach) using (VFun; module VFun; module Machine)
open import Once.LinCore.Machine.Literals Mach bw using (ldConst; wordOf)
open import Once.LinCore.Apex.Lowered (fs-numerics Mach) (fs-ffi Mach) bw using (Lowered; module Lowered)
import Once.LinCore.Events.BudgetSound
import Once.LinCore.VCode.Trace.LoweredWithTrace
import Once.LinCore.VCode.Compile.Emit
import Once.LinCore.VCode.Check.Soundness
import Once.LinCore.VCode.Emit.RegisterResidue
import Once.LinCore.VCode.Emit.StepSimulationWindowed
import Once.LinCore.VCode.Emit.Assemble
import Once.LinCore.VCode.Emit.SuspendedCallers
import Once.LinCore.VCode.Emit.StepImageFacts
import Once.LinCore.VCode.Emit.StepResidue
import Once.LinCore.VCode.LayersWindowed
import Once.LinCore.VCode.Emit.Start
import Once.LinCore.VCode.Check.FromShape
import Once.LinCore.VCode.Check.LivenessConverges
import Once.LinCore.VCode.Apex.Instance
import Once.LinCore.VCode.Apex.MachineWorld
import Once.LinCore.VCode.Apex.EmissionFacts
import Once.LinCore.VCode.Apex.InstanceUnsealed
import Once.LinCore.VCode.Sim.Base.MainEnd

module L {Γ} (ds : Defs Γ) (f : LTm Γ One One)
         -- the emission's register count and the arch's register SigOps (`VCode.Compile.Emit.Emit`)
         (k : ℕ) (ro : RegOps)
         -- master's start state's frame and registers
         (entry-frame : FrameSemantics.Frame Mach) (entry-regs : Registers Mach)
         -- ★ LINKED (D450): this program's ops are declared by the world the machine runs against
         (decl : ∀ {s} → s ∈ Univ.ops (Program.U ds f)
               → Declared-at (Once.IR.Semantics.Trace.Interp.sig (FrameSemantics.fs-interp Mach)) (Sig.info s) (SigOpInfo.sem (Sig.info s)))
         -- the arch's (`Target.<arch>.VRSig`, `Target.<arch>.VInst`)
         (rsig : ∀ e (s : Sig) → isOp e s ≡ true → ∀ ls → FrameSemantics.fs-rsig Mach (Sig.info s) ls ≡ true)
         (I : Once.LinCore.VCode.Emit.RegisterResidue.Inst (fs-numerics Mach) {Mach} ro)
         (kg : k ≤ FrameSemantics.fs-gp Mach) where

  -- the instance's names (`VCode.Apex.Instance.I` at the compiler's image parameter)
  image₀ : AbstractTrace
  image₀ = Once.LinCore.VCode.Apex.EmissionFacts.At.image₀ Mach bw ds f k ro entry-frame entry-regs

  fr : VFun ℕ → ℕ
  fr = Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image₀

  Pv : List (VFun ℕ)
  Pv = Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image₀

  mainV : VFun ℕ
  mainV = ProgramV.mainV ds f (univ ds f) refl

  -- the image the emission makes of main and the program
  image : AbstractTrace
  image = Once.LinCore.VCode.Compile.Emit.Emit.Prog.progC (fs-numerics Mach) ldConst k ro (ProgramV.freeFns ds f (univ ds f) refl) mainV Pv

  -- it is shaped: `c-start` at main's budget first (as the arch's simulation takes it, `Apex.ImageInterface.shaped`)
  image-shaped : Σ ℕ λ b → Σ AbstractTrace λ t → image ≡ instr-ctrl (c-start b start-stack-words) ∷ t
  image-shaped = _ , _ , refl

  -- ★ the checker's results over the instance's program (`VCode.Check.FromShape.P.Pv`, as `pv-of` gives them)
  PvAt : VFun ℕ → Set
  PvAt = Once.LinCore.VCode.Check.FromShape.P.V.Pv (fs-numerics Mach) {Mach} ldConst k ro Pv (Once.LinCore.VCode.Check.LivenessConverges.fix-ok (fs-numerics Mach)) (ProgramV.freeFns ds f (univ ds f) refl)

  -- main's (`VShMain.M.MainFacts` at `Pv`; main has no parameters by definition)
  MainAt : Set
  MainAt = PvAt mainV × Once.LinCore.VCode.Check.Soundness.retF (fs-numerics Mach) nothing mainV ≡ true

  module _ (pv : All PvAt Pv) (mf : MainAt) where
    private
      okM = proj₁ (proj₁ mf)
      cfM = proj₁ (proj₂ (proj₁ mf))
      vfM = proj₁ (proj₂ (proj₂ (proj₁ mf)))
      zfM = proj₂ (proj₂ (proj₂ (proj₁ mf)))
      rtM = proj₂ mf

      frq = Once.LinCore.VCode.Apex.EmissionFacts.At.frq Mach bw ds f k ro entry-frame entry-regs
      nu  = Once.LinCore.VCode.Apex.EmissionFacts.At.nu Mach bw ds f k ro entry-frame entry-regs
      lc  = Once.LinCore.VCode.Apex.EmissionFacts.lc Mach bw

    -- ★ the VCode run with its traces
    VT : Once.LinCore.VCode.Trace.LoweredWithTrace.T.VLoweredT (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ldConst fr ds f
           (Once.LinCore.Events.BudgetSound.W.Wι (fs-numerics Mach) (fs-ffi Mach) bw (FrameSemantics.fs-interp Mach)) []
    VT = Once.LinCore.VCode.Apex.MachineWorld.W.vloweredT Mach bw ds f k ro entry-frame entry-regs decl
           (Once.LinCore.VCode.Apex.MachineWorld.W.rest Mach bw ds f k ro entry-frame entry-regs decl rsig)

    -- main's parameters, every field its own
    PM : Once.LinCore.VCode.Emit.SuspendedCallers.Calls.FunP (fs-numerics Mach) {Mach} ldConst fr Pv k ro image
    PM = Once.LinCore.VCode.Emit.StepImageFacts.Steps.ImageFacts.funP (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ldConst fr Pv k ro (ProgramV.freeFns ds f (univ ds f) refl) image I
           kg lc mainV refl nu frq pv mainV okM (inj₁ refl) cfM vfM zfM

    MM : Once.LinCore.VCode.Emit.Start.Init.MainP (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ldConst fr Pv k ro (ProgramV.freeFns ds f (univ ds f) refl) image entry-frame entry-regs mainV
           refl (frq mainV) okM rtM refl PM
    MM = record { eO = refl ; eB = refl ; efb = refl ; ecol = refl ; eus = refl ; eps = refl ; enb = refl
                ; eLI = refl ; ePm = refl ; eFR = refl ; efn = refl }

    -- ★ the start: master's state, and after `c-start`
    fs₀ fs₁ : FlatMachine.FlatState {Mach}
    fs₀ = Once.LinCore.VCode.Emit.Start.Start.start-fs (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ldConst fr Pv k ro image mainV entry-frame entry-regs
    fs₁ = Once.LinCore.VCode.Emit.Start.Start.fs₁ (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ldConst fr Pv k ro image mainV entry-frame entry-regs

    -- the VCode machine's start (VBase's)
    v₀ : Machine.VState {Mach} {ℕ} Data.Nat._≟_ ldConst fr
    v₀ = Once.LinCore.VCode.Sim.Base.MainEnd.EB.vstart (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst fr wordOf Pv
           (Once.LinCore.VCode.Apex.Instance.I.m₀ Mach bw ds f k ro entry-frame entry-regs image₀)

    -- main's frame related there
    ini : Once.LinCore.VCode.Emit.Assemble.Assemble.Rel (fs-numerics Mach) {Mach} ldConst fr Pv k ro image v₀ fs₁
    ini = subst (λ v → Once.LinCore.VCode.Emit.Assemble.Assemble.Rel (fs-numerics Mach) {Mach} ldConst fr Pv k ro image v fs₁)
                {Once.LinCore.VCode.Emit.Start.Start.v₀ (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ldConst fr Pv k ro image mainV entry-frame entry-regs} {v₀}
                (sym (Once.LinCore.VCode.Apex.InstanceUnsealed.Q.vstart≡ Mach bw ds f k ro entry-frame entry-regs image₀ image mainV refl))
                (Once.LinCore.VCode.Apex.InstanceUnsealed.S.ini Mach bw {Mach} ldConst fr Pv k ro (ProgramV.freeFns ds f (univ ds f) refl) image entry-frame entry-regs mainV
                   refl (frq mainV) okM rtM refl PM MM)

    -- ★ the windowed emission, from the start
    E : Once.LinCore.VCode.Emit.StepSimulationWindowed.EmitSimG (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ldConst fr Pv v₀ image fs₀
    E = Once.LinCore.VCode.Emit.StepSimulationWindowed.emitSimG (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ldConst fr
          (Once.LinCore.VCode.Emit.StepResidue.Steps.ImageFacts.stepSimG (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ldConst fr Pv k ro (ProgramV.freeFns ds f (univ ds f) refl) image I
             kg lc mainV refl nu frq pv
             (Once.LinCore.VCode.Emit.Start.Start.se (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ldConst fr Pv k ro image mainV entry-frame entry-regs)
             (Once.LinCore.VCode.Emit.Start.Start.sl (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ldConst fr Pv k ro image mainV entry-frame entry-regs)
             (Once.LinCore.VCode.Emit.Start.Start.fst (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ldConst fr Pv k ro image mainV entry-frame entry-regs (ProgramV.freeFns ds f (univ ds f) refl) refl (frq mainV))
             ini)

    -- ★★ THE REGISTER PATH'S `Lowered`, at the instance
    lowered : Lowered {Mach} ds f (Once.LinCore.Events.BudgetSound.W.Wι (fs-numerics Mach) (fs-ffi Mach) bw (FrameSemantics.fs-interp Mach)) []
    lowered = Once.LinCore.VCode.LayersWindowed.lowered-ofG (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ldConst fr VT E

    -- its image and start, by definition
    lowered-image : Lowered.image lowered ≡ image
    lowered-image = refl

    lowered-start : Lowered.start-fs lowered ≡ fs₀
    lowered-start = refl
