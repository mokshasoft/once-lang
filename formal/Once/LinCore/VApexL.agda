-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VApexL — plan 0.159 (D743 item 7, D744): ★★ THE REGISTER
-- PATH'S `Lowered` AT THE APEX INSTANCE. The joint, assembled:
--   * the VCode run with its residue traces (`VApexW.W.vloweredT`: VBase's
--     base simulation at `fs-interp Mach`, the ops dispatched by
--     `OpMachine.OM.Dispatch` under `decl`);
--   * the windowed emission (`EmitStepSimG.Steps.ImageFacts.stepSimG`) over
--     the instance's program `Pv` and sizing `fr` (`VApexI.I`, opaque), the
--     image `progC mainV Pv` (by definition, `img = refl`), the small facts
--     `lc`, `nu`, `frq` (`VApexFacts`), the arch's `I`, `kg`;
--   * its start (`VEmitStart`: master's state, `c-start`, main's frame
--     related; the VCode start is the emission's, `VApexEq`);
--   * `LayerSimG.lowered-ofG`.
--
-- Open, as module parameters: `decl` (this program's ops declared by the
-- machine's world), the arch's `rsig`, `I`, `kg`, and the checker's results
-- over the instance's program — `pv` (`VPvAll.P.Pv` of every function of
-- `Pv`, as `VPvAll.P.pv-of` gives it) and main's (`MainAt`: `VShMain`'s
-- `MainFacts` at `Pv`, its no-parameters conjunct `refl`).
-- (D700: `Pv` is the instance's own spelling, `VApexI.I.Pv`; no other
-- spelling of the program is compared with it.)
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _≤_)
open import Data.List using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All)
open import Data.Bool using (true)
open import Data.Maybe using (nothing)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; subst; sym; cong)
open import Once.SigOp.Info using (SigOpInfo)
open import Once.LinCore.Flat using (Base)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
import Data.Nat
open import Once.Denotation.Program using (Declared-at)
import Once.IR.Semantics.Trace

module Once.LinCore.VApexL (Mach : FrameSemantics) (bw : Base → ℕ) where

open import Once.LinCore.Core (fs-numerics Mach) using (One; Defs; LTm; Sig)
open import Once.LinCore.CoreOpt (fs-numerics Mach) using (isAdd)
open import Once.LinCore.Keys (fs-numerics Mach) bw using (univ; module Univ; module Program)
open import Once.LinCore.VLower (fs-numerics Mach) bw using (module ProgramV)
open import Once.LinCore.VCode (fs-numerics Mach) using (VFun; module VFun; module Machine)
open import Once.LinCore.MachineLit Mach bw using (ldConst; wordOf)
open import Once.LinCore.Lowered (fs-numerics Mach) (fs-ffi Mach) bw using (Lowered; module Lowered)
import Once.LinCore.BudgetSound
import Once.LinCore.LayerSim
import Once.LinCore.VRunTr
import Once.LinCore.VEmit
import Once.LinCore.VCheckSound
import Once.LinCore.EmitRegEx
import Once.LinCore.EmitStepG
import Once.LinCore.EmitAssemble
import Once.LinCore.EmitCall
import Once.LinCore.EmitStepSimI
import Once.LinCore.EmitStepSimG
import Once.LinCore.LayerSimG
import Once.LinCore.VEmitStart
import Once.LinCore.VPvAll
import Once.LinCore.VPvFix
import Once.LinCore.VApexI
import Once.LinCore.VApexW
import Once.LinCore.VApexFacts
import Once.LinCore.VApexEq
import Once.LinCore.VBaseE
import Once.LinCore.VOwedApex

module L {Γ} (ds : Defs Γ) (f : LTm Γ One One)
         -- the emission's register count and the arch's register SigOps (`VEmit.Emit`)
         (k : ℕ) (ro : RegOps)
         -- master's start state's frame and registers
         (entry-frame : FrameSemantics.Frame Mach) (entry-regs : Registers Mach)
         -- ★ LINKED (D450): this program's ops are declared by the world the machine runs against
         (decl : ∀ {s} → s ∈ Univ.ops (Program.U ds f)
               → Declared-at (Once.IR.Semantics.Trace.Interp.sig (FrameSemantics.fs-interp Mach)) (Sig.info s) (SigOpInfo.sem (Sig.info s)))
         -- the arch's (`Target.<arch>.VRSig`, `Target.<arch>.VInst`)
         (rsig : ∀ (s : Sig) → isAdd s ≡ true → FrameSemantics.fs-rsig Mach (Sig.info s) ≡ true)
         (I : Once.LinCore.EmitRegEx.Inst (fs-numerics Mach) {Mach} ro)
         (kg : k ≤ FrameSemantics.fs-gp Mach) where

  -- the instance's names (`VApexI.I` at the compiler's image parameter)
  image₀ : AbstractTrace
  image₀ = Once.LinCore.VApexFacts.At.image₀ Mach bw ds f k ro entry-frame entry-regs

  fr : VFun ℕ → ℕ
  fr = Once.LinCore.VApexI.I.fr Mach bw ds f k ro entry-frame entry-regs image₀

  Pv : List (VFun ℕ)
  Pv = Once.LinCore.VApexI.I.Pv Mach bw ds f k ro entry-frame entry-regs image₀

  mainV : VFun ℕ
  mainV = ProgramV.mainV ds f (univ ds f) refl

  -- the image the emission makes of main and the program
  image : AbstractTrace
  image = Once.LinCore.VEmit.Emit.progC (fs-numerics Mach) ldConst k ro mainV Pv

  -- it is shaped: `c-start` at main's budget first (as the arch's simulation takes it, `ApexImage.shaped`)
  image-shaped : Σ ℕ λ b → Σ AbstractTrace λ t → image ≡ instr-ctrl (c-start b start-stack-words) ∷ t
  image-shaped = _ , _ , refl

  -- ★ the checker's results over the instance's program (`VPvAll.P.Pv`, as `pv-of` gives them)
  PvAt : VFun ℕ → Set
  PvAt = Once.LinCore.VPvAll.P.Pv (fs-numerics Mach) {Mach} ldConst k ro Pv (Once.LinCore.VPvFix.fix-ok (fs-numerics Mach))

  -- main's (`VShMain.M.MainFacts` at `Pv`; main has no parameters by definition)
  MainAt : Set
  MainAt = PvAt mainV × Once.LinCore.VCheckSound.retF (fs-numerics Mach) nothing mainV ≡ true

  module _ (pv : All PvAt Pv) (mf : MainAt) where
    private
      okM = proj₁ (proj₁ mf)
      cfM = proj₁ (proj₂ (proj₁ mf))
      vfM = proj₁ (proj₂ (proj₂ (proj₁ mf)))
      zfM = proj₂ (proj₂ (proj₂ (proj₁ mf)))
      rtM = proj₂ mf

      frq = Once.LinCore.VApexFacts.At.frq Mach bw ds f k ro entry-frame entry-regs
      nu  = Once.LinCore.VApexFacts.At.nu Mach bw ds f k ro entry-frame entry-regs
      lc  = Once.LinCore.VApexFacts.lc Mach bw

    -- ★ the VCode run with its traces
    VT : Once.LinCore.VRunTr.T.VLoweredT (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ldConst fr ds f
           (Once.LinCore.BudgetSound.W.Wι (fs-numerics Mach) (fs-ffi Mach) bw (FrameSemantics.fs-interp Mach)) []
    VT = Once.LinCore.VApexW.W.vloweredT Mach bw ds f k ro entry-frame entry-regs decl
           (Once.LinCore.VApexW.W.rest Mach bw ds f k ro entry-frame entry-regs decl rsig)

    -- main's parameters, every field its own
    PM : Once.LinCore.EmitCall.Calls.FunP (fs-numerics Mach) {Mach} ldConst fr Pv k ro image
    PM = Once.LinCore.EmitStepSimI.Steps.ImageFacts.funP (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ldConst fr Pv k ro image I
           kg lc mainV refl nu frq pv mainV okM (inj₁ refl) cfM vfM zfM

    MM : Once.LinCore.VEmitStart.Init.MainP (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ldConst fr Pv k ro image entry-frame entry-regs mainV
           refl (frq mainV) okM rtM refl PM
    MM = record { eO = refl ; eB = refl ; efb = refl ; ecol = refl ; eus = refl ; eps = refl ; enb = refl
                ; eLI = refl ; ePm = refl ; eFR = refl ; efn = refl }

    -- ★ the start: master's state, and after `c-start`
    fs₀ fs₁ : FlatMachine.FlatState {Mach}
    fs₀ = Once.LinCore.VEmitStart.Start.start-fs (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ldConst fr Pv k ro image mainV entry-frame entry-regs
    fs₁ = Once.LinCore.VEmitStart.Start.fs₁ (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ldConst fr Pv k ro image mainV entry-frame entry-regs

    -- the VCode machine's start (VBase's)
    v₀ : Machine.VState {Mach} {ℕ} Data.Nat._≟_ ldConst fr
    v₀ = Once.LinCore.VBaseE.EB.vstart (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst fr wordOf Pv
           (Once.LinCore.VApexI.I.m₀ Mach bw ds f k ro entry-frame entry-regs image₀)

    -- main's frame related there
    ini : Once.LinCore.EmitAssemble.Assemble.Rel (fs-numerics Mach) {Mach} ldConst fr Pv k ro image v₀ fs₁
    ini = subst (λ v → Once.LinCore.EmitAssemble.Assemble.Rel (fs-numerics Mach) {Mach} ldConst fr Pv k ro image v fs₁)
                {Once.LinCore.VEmitStart.Start.v₀ (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ldConst fr Pv k ro image mainV entry-frame entry-regs} {v₀}
                (sym (Once.LinCore.VApexEq.Q.vstart≡ Mach bw ds f k ro entry-frame entry-regs image₀ image mainV refl))
                (Once.LinCore.VApexEq.S.ini Mach bw {Mach} ldConst fr Pv k ro image entry-frame entry-regs mainV
                   refl (frq mainV) okM rtM refl PM MM)

    -- ★ the windowed emission, from the start
    E : Once.LinCore.EmitStepG.EmitSimG (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ldConst fr Pv v₀ image fs₀
    E = Once.LinCore.EmitStepG.emitSimG (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ldConst fr
          (Once.LinCore.EmitStepSimG.Steps.ImageFacts.stepSimG (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ldConst fr Pv k ro image I
             kg lc mainV refl nu frq pv
             (Once.LinCore.VEmitStart.Start.se (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ldConst fr Pv k ro image mainV entry-frame entry-regs)
             (Once.LinCore.VEmitStart.Start.sl (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ldConst fr Pv k ro image mainV entry-frame entry-regs)
             (Once.LinCore.VEmitStart.Start.fst (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ldConst fr Pv k ro image mainV entry-frame entry-regs refl (frq mainV))
             ini)

    -- ★★ THE REGISTER PATH'S `Lowered`, at the instance
    lowered : Lowered {Mach} ds f (Once.LinCore.BudgetSound.W.Wι (fs-numerics Mach) (fs-ffi Mach) bw (FrameSemantics.fs-interp Mach)) []
    lowered = Once.LinCore.LayerSimG.lowered-ofG (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ldConst fr VT E

    -- its image and start, by definition
    lowered-image : Lowered.image lowered ≡ image
    lowered-image = refl

    lowered-start : Lowered.start-fs lowered ≡ fs₀
    lowered-start = refl
