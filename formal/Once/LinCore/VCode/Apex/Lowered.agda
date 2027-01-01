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

open import Data.Bool.Base using (Bool; true; false)
open import Data.List.Base using (List; [])
open import Data.List.Relation.Unary.All using (All; [])
open import Data.Product.Base using (_×_; _,_)
open import Data.Sum.Base using (inj₁)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; subst₂; sym)
open import Once.CCC.Label using (EntryId)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Machine.SMCore
open import Once.LinCore.Apex.Lowered (fs-numerics Mach) (fs-ffi Mach) bw using (Lowered; module Lowered)
open import Once.LinCore.Core.Syntax (fs-numerics Mach) using (One; Defs; LTm)
open import Once.LinCore.Events.Total (fs-numerics Mach) (fs-ffi Mach) bw using (World; module World)
open import Once.LinCore.Machine.Literals Mach bw using (ldConst)
open import Once.LinCore.VCode.Emit.Literals Mach bw using (lc; lit-log)
open import Once.LinCore.VCode.Syntax (fs-numerics Mach) using (VFun; module VFun; module Machine)
open import Once.Spec.Name using (CanonicalName)
import Data.List.Relation.Unary.All
import Data.Nat
import Once.LinCore.Events.BudgetSound
import Once.LinCore.VCode.Check.Program
import Once.LinCore.VCode.Check.Soundness
import Once.LinCore.VCode.Compile.Emit
import Once.LinCore.VCode.Emit.Assemble
import Once.LinCore.VCode.Emit.ImageBounds
import Once.LinCore.VCode.Emit.RegisterResidue
import Once.LinCore.VCode.Emit.Start
import Once.LinCore.VCode.Emit.Placed
import Once.LinCore.VCode.Emit.RegsKept
import Once.LinCore.VCode.Emit.RunningFunction
import Once.LinCore.VCode.Emit.NoPush
import Once.LinCore.VCode.Emit.StepImageFacts
import Once.LinCore.VCode.Emit.StepResidue
import Once.LinCore.VCode.Emit.StepSimulationWindowed
import Once.LinCore.VCode.Emit.SuspendedCallers
import Once.LinCore.VCode.Emit.Vop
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
    using (FunIs; module FunIs; module ProgOK; cvP; coveredP; pushBare; pushOwn)
  open ProgOK ok

  -- the image, and a function's frame in it
  image : AbstractTrace
  image = Once.LinCore.VCode.Compile.Emit.EmitAt.Prog.progC (fs-numerics Mach) ldConst k ro H free mainF VP

  fr : VFun ℕ → ℕ
  fr = Once.LinCore.VCode.Compile.Emit.EmitAt.Prog.frOf (fs-numerics Mach) ldConst k ro H free

  private
    module St = Once.LinCore.VCode.Emit.Start.Start (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ldConst fr VP k ro H image mainF entry-frame entry-regs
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
    checked i = FunIs.valid i , FunIs.calls i , (coveredP i , (λ e → inj₁ (pushBare i e)) , pushOwn i)

    no-reg : ∀ {g} → FunIs cvP g → Once.LinCore.VCode.Compile.Emit.EmitAt.regFramed (fs-numerics Mach) ldConst k ro H g ≡ false
    no-reg {g} i = Once.LinCore.VCode.Emit.NoPush.Covered.regFramed-cvP (fs-numerics Mach) {Mach} ldConst k ro H free g (FunIs.covered i)

    pv = Data.List.Relation.Unary.All.map checked funs-are

    -- main's parameters, every field its own
    PM : Once.LinCore.VCode.Emit.SuspendedCallers.Calls.FunP (fs-numerics Mach) {Mach} ldConst fr VP k ro H image
    PM = Once.LinCore.VCode.Emit.StepImageFacts.Steps.ImageFacts.funP (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ldConst fr VP k ro H free image I
           kg lc mainF refl apart (λ _ → refl) pv held mainF (FunIs.valid main-is) (inj₁ refl) (FunIs.calls main-is) (coveredP main-is , (λ e → inj₁ (pushBare main-is e)) , pushOwn main-is)

    ini : Once.LinCore.VCode.Emit.Assemble.Assemble.Rel (fs-numerics Mach) {Mach} ldConst fr VP k ro H image v₀ St.fs₁
    ini = Once.LinCore.VCode.Emit.Start.Init.ini (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ldConst fr VP k ro H free image entry-frame entry-regs mainF
            refl refl (FunIs.valid main-is) main-stays main-params
            (Once.LinCore.VCode.Emit.RegsKept.Bounded.fl-zip {Mach} H k _
               (Once.LinCore.VCode.Emit.ImageBounds.ImageHeld.At.main-held (fs-numerics Mach) {Mach} ldConst
                  (Once.LinCore.VCode.Emit.Assemble.Assemble.lcEx (fs-numerics Mach) {Mach} ldConst fr VP k ro H image lc)
                  k ro H free fr (Once.LinCore.VCode.Emit.RegisterResidue.Inst.sclob I) mainF VP image refl held)
               (Once.LinCore.VCode.Emit.ImageBounds.ImageHeld.body-bare (fs-numerics Mach) {Mach} ldConst
                  (Once.LinCore.VCode.Emit.Assemble.Assemble.lcEx (fs-numerics Mach) {Mach} ldConst fr VP k ro H image lc)
                  k ro H free fr (Once.LinCore.VCode.Emit.RegisterResidue.Inst.sclob I) mainF)) PM
            (record { eO = refl ; eB = refl ; efb = refl ; ecol = refl ; eus = refl ; eps = refl ; enb = refl
                    ; eLI = refl ; ePm = refl ; eFR = refl ; efn = refl ; eh = refl })

  -- ★ the windowed emission, from the start
  E : SW.EmitSimG {Mach} ldConst fr VP v₀ image fs₀
  E = SW.emitSimG {Mach} ldConst fr
        (Once.LinCore.VCode.Emit.StepResidue.Steps.ImageFacts.stepSimG (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ldConst fr VP k ro H free image I
           kg lc mainF refl apart (λ _ → refl) pv held St.se St.sl (St.fst free refl refl) ini
           (Once.LinCore.VCode.Emit.RunningFunction.runs-at (refl , inj₁ Once.LinCore.VCode.Emit.Placed.here) refl [])
           ((inj₁ refl , FunIs.valid main-is , FunIs.calls main-is , (coveredP main-is , (λ e → inj₁ (pushBare main-is e)) , pushOwn main-is)) , no-reg main-is)
           (Data.List.Relation.Unary.All.map no-reg funs-are))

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
