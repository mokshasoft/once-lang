-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Apex.Lowered — plan 0.159 P1: ★★ THE REGISTER PATH'S `Lowered`, OF ANY PROGRAM WITH `ProgOK`
-- (`VCode.Check.Program`): the windowed emission simulates it from its start, so a VCode run of it that follows the source
-- (`VT`, its program and start given by the two equations) gives the flat machine's.
--
-- The compiler emits the program its passes leave; `VT` at that program is the pass layer's.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _≤_)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.VCode.Apex.Lowered (Mach : FrameSemantics) (bw : Base → ℕ) where

open import Data.Bool.Base using (Bool; true)
open import Data.List.Base using (List; [])
open import Data.List.Relation.Unary.All using (All; [])
open import Data.Product.Base using (_×_; _,_)
open import Data.Sum.Base using (inj₁)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; subst; subst₂; sym)
open import Once.CCC.Label using (EntryId)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Machine.SMCore
open import Once.LinCore.Apex.Lowered (fs-numerics Mach) (fs-ffi Mach) bw using (Lowered; module Lowered)
open import Once.LinCore.Core.Syntax (fs-numerics Mach) using (One; Defs; LTm)
open import Once.LinCore.Events.Total (fs-numerics Mach) (fs-ffi Mach) bw using (World; module World)
open import Once.LinCore.Machine.Literals Mach bw using (ldConst)
open import Once.LinCore.VCode.Emit.Literals Mach bw using (lc; lit-log; nf-lit)
open import Once.LinCore.VCode.Syntax (fs-numerics Mach) using (VFun; module VFun; module Machine)
open import Once.Spec.Name using (CanonicalName)
import Data.List.Relation.Unary.All
import Data.Nat
import Once.LinCore.Events.BudgetSound
import Once.LinCore.VCode.Check.Program
import Once.LinCore.VCode.Check.Soundness
import Once.LinCore.VCode.Compile.Emit
import Once.LinCore.VCode.Compile.High
import Once.LinCore.VCode.Emit.Assemble
import Once.LinCore.VCode.Emit.ImageBounds
import Once.LinCore.VCode.Emit.RegisterResidue
import Once.LinCore.VCode.Emit.Start
import Once.LinCore.VCode.Emit.Placed
import Once.LinCore.VCode.Emit.RegsKept
import Once.LinCore.VCode.Emit.RunningFunction
import Once.LinCore.VCode.Emit.StepImageFacts
import Once.LinCore.VCode.Emit.StepSimulationWindowed
import Once.LinCore.VCode.Emit.SuspendedCallers
import Once.LinCore.VCode.Emit.Vop
import Once.LinCore.VCode.Image.EveryInstruction
import Once.LinCore.VCode.Image.FramedProgram
import Once.LinCore.VCode.Image.FramedSimulation
import Once.LinCore.VCode.Layers
import Once.LinCore.VCode.LayersWindowed
import Once.LinCore.VCode.Trace.LoweredWithTrace

module L (k : ℕ) (ro : RegOps) (H : CanonicalName → ℕ) (free : EntryId → Bool) (N : ℕ) (mainF : VFun ℕ) (VP : List (VFun ℕ))
         (ok : Once.LinCore.VCode.Check.Program.P.ProgOK (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ldConst k ro H free N mainF VP
                (Once.LinCore.VCode.Check.Program.P.cvP (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ldConst k ro H free N mainF VP))
         (entry-frame : FrameSemantics.Frame Mach) (entry-regs : Registers Mach)
         (I : Once.LinCore.VCode.Emit.RegisterResidue.Inst (fs-numerics Mach) {Mach} ro)
         (kg : k ≤ FrameSemantics.fs-gp Mach) where
  open Once.LinCore.VCode.Check.Program.P (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ldConst k ro H free N mainF VP
    using (FunIs; module FunIs; module ProgOK; cvP; covF; checkedF)
  open ProgOK ok

  -- ★ the image emitted
  image : AbstractTrace
  image = Once.LinCore.VCode.Compile.Emit.EmitAt.Prog.progR (fs-numerics Mach) ldConst k ro H free mainF VP

  -- a function's frame in it
  fr : VFun ℕ → ℕ
  fr = Once.LinCore.VCode.Compile.Emit.EmitAt.Prog.frOf (fs-numerics Mach) ldConst k ro H free

  private
    module FP = Once.LinCore.VCode.Image.FramedProgram.FramedProgram (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ldConst (Once.LinCore.VCode.Image.EveryInstruction.ld-loader (fs-numerics Mach) {Mach}) k ro H free
    module FS = Once.LinCore.VCode.Image.FramedSimulation.Simulation (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ldConst (Once.LinCore.VCode.Image.EveryInstruction.ld-loader (fs-numerics Mach) {Mach}) nf-lit k ro H free I kg mainF VP

    -- the plain program, as the map of the two has it (`FramedProgram.code≡`: `progC`)
    plain : AbstractTrace
    plain = FS.C

    module St = Once.LinCore.VCode.Emit.Start.Start (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ldConst fr VP k ro H plain mainF entry-frame entry-regs
    module SW = Once.LinCore.VCode.Emit.StepSimulationWindowed (fs-numerics Mach) (fs-ffi Mach) bw

  -- ★ the two starts: the flat machine's, the VCode machine's at main
  fs₀ : FlatMachine.FlatState {Mach}
  fs₀ = St.start-fs

  v₀ : Machine.VState {Mach} {ℕ} Data.Nat._≟_ ldConst fr
  v₀ = St.v₀

  private
    checked : ∀ {g} → FunIs cvP g
            → Once.LinCore.VCode.Check.Soundness.Valid.validF (fs-numerics Mach) ldConst k ro H g ≡ true
              × Once.LinCore.VCode.Check.Soundness.callsF (fs-numerics Mach) VP g ≡ true
              × Once.LinCore.VCode.Emit.Vop.PushCover.CovF (fs-numerics Mach) {Mach} ldConst k ro H free g
    checked i = FunIs.valid i , FunIs.calls i , covF i

    pv = Data.List.Relation.Unary.All.map checked funs-are

    -- what the bounds' search held, of the plain program
    hp : Once.LinCore.VCode.Compile.High.Search.heldP (fs-numerics Mach) ldConst k ro H mainF VP plain ≡ true
    hp = subst (λ im → Once.LinCore.VCode.Compile.High.Search.heldP (fs-numerics Mach) ldConst k ro H mainF VP im ≡ true) (sym (FP.code≡ mainF VP)) held

    -- main's parameters, every field its own
    PM : Once.LinCore.VCode.Emit.SuspendedCallers.Calls.FunP (fs-numerics Mach) {Mach} ldConst fr VP k ro H plain
    PM = Once.LinCore.VCode.Emit.StepImageFacts.Steps.ImageFacts.funP (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ldConst fr VP k ro H free plain I
           kg lc mainF (FP.code≡ mainF VP) apart (λ _ → refl) pv hp mainF (FunIs.valid main-is) (inj₁ refl) (FunIs.calls main-is) (covF main-is)

    ini : Once.LinCore.VCode.Emit.Assemble.Assemble.Rel (fs-numerics Mach) {Mach} ldConst fr VP k ro H plain v₀ St.fs₁
    ini = Once.LinCore.VCode.Emit.Start.Init.ini (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ldConst fr VP k ro H free plain entry-frame entry-regs mainF
            (FP.code≡ mainF VP) refl (FunIs.valid main-is) main-stays main-params
            (Once.LinCore.VCode.Emit.RegsKept.Bounded.fl-zip {Mach} H k _
               (Once.LinCore.VCode.Emit.ImageBounds.ImageHeld.At.main-held (fs-numerics Mach) {Mach} ldConst
                  (Once.LinCore.VCode.Emit.Assemble.Assemble.lcEx (fs-numerics Mach) {Mach} ldConst fr VP k ro H plain lc)
                  k ro H free fr (Once.LinCore.VCode.Emit.RegisterResidue.Inst.sclob I) mainF VP plain (FP.code≡ mainF VP) hp)
               (Once.LinCore.VCode.Emit.ImageBounds.ImageHeld.body-bare (fs-numerics Mach) {Mach} ldConst
                  (Once.LinCore.VCode.Emit.Assemble.Assemble.lcEx (fs-numerics Mach) {Mach} ldConst fr VP k ro H plain lc)
                  k ro H free fr (Once.LinCore.VCode.Emit.RegisterResidue.Inst.sclob I) mainF)) PM
            (record { eO = refl ; eB = refl ; efb = refl ; ecol = refl ; eus = refl ; eps = refl ; enb = refl
                    ; eLI = refl ; ePm = refl ; eFR = refl ; efn = refl ; eh = refl })

  -- ★ the windowed emission, from the start
  E : SW.EmitSimG {Mach} ldConst fr VP v₀ image fs₀
  E = subst (λ im → SW.EmitSimG {Mach} ldConst fr VP v₀ im fs₀) (FP.emit≡ mainF VP)
        (SW.emitSimG {Mach} ldConst fr
          (FS.stepSim lc apart (FunIs.targets main-is) (Data.List.Relation.Unary.All.map FunIs.targets funs-are)
             (Data.List.Relation.Unary.All.map checkedF funs-are) pv hp entry-frame entry-regs ini
             (Once.LinCore.VCode.Emit.RunningFunction.runs-at (refl , inj₁ Once.LinCore.VCode.Emit.Placed.here) refl [])
             ((inj₁ refl , FunIs.valid main-is , FunIs.calls main-is , covF main-is) , main-plain)))

  -- ★★ `Lowered`, from a VCode run of this program, from this start, that follows the source
  module _ {Γ} {ds : Defs Γ} {f : LTm Γ One One} {W : World} {σ₀ : World.WSt W}
           (VT : Once.LinCore.VCode.Trace.LoweredWithTrace.T.VLoweredT (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ldConst fr ds f W σ₀)
           (vp : Once.LinCore.VCode.Layers.VLowered.vprog (Once.LinCore.VCode.Trace.LoweredWithTrace.T.VLoweredT.V VT) ≡ VP)
           (vs : Once.LinCore.VCode.Layers.VLowered.v-start (Once.LinCore.VCode.Trace.LoweredWithTrace.T.VLoweredT.V VT) ≡ v₀) where

    lowered : Lowered {Mach} ds f W σ₀
    lowered = Once.LinCore.VCode.LayersWindowed.lowered-ofG (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ldConst fr lit-log VT
                (subst₂ (λ P v → SW.EmitSimG {Mach} ldConst fr P v image fs₀) (sym vp) (sym vs) E)

    lowered-image : Lowered.image lowered ≡ image
    lowered-image = refl

    lowered-start : Lowered.start-fs lowered ≡ fs₀
    lowered-start = refl
