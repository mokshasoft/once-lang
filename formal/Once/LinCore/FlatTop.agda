-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.FlatTop — plan 0.146 B1.5 (D448): ★ THE FLAT THEOREM FOR THE
-- NEW IMAGE, IN THE SHAPE THE APEX CONSUMES (master's `FlatFromObs.flat-ends`).
--
-- Top-down: the statement first, composed from what is proved — the world's
-- run of the compiled program (`Events.Total.exec` in the world the machine's
-- interpretation is, its state the log), the image on it (`Image.Simulation`), the
-- flat machine on the image (`End.ends`). Every link was first owed as a named
-- field and discharged in place, so every lemma below is reachable from this
-- statement; none is owed now (D451 discharged the last, structured answers).
--
-- For a budget `k`: some fuel at which the flat run's events and its end are
-- the meaning's at that budget (master's `eventsAt`/`endAp` of `⟪ m ⟫ k`, from
-- the empty log). The meaning is the pass's (`Bridge.IR.PassMeaning.ev`); master's `evalᴰ` is
-- one link above (`Bridge.IR.Proof.bridge`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _≤_; _+_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; _++_; map)
open import Data.Maybe using (Maybe; just; nothing)
import Data.Maybe
import Data.Bool
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Once.Arith.SigOp.AsBlock using (Canonical)
open import Data.Unit using (tt)
open import Data.Sum using (_⊎_; inj₁; inj₂)
import Data.Maybe.Properties
import Data.Nat.Properties
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Function using (case_of_)
open import Once.LinCore.Core.FlatTypes using (Base)
open import Once.Type using (fits-int; fits-float)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi; module FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open import Once.IR.Semantics.Event using (SigOpEvent)
import Once.IR.Semantics.Trace as TM
open import Once.IR.Semantics.Out using (end-of-left; _▹_)
open import Data.Nat.Properties using (+-comm; +-identityʳ; ≤-trans; m≤m+n)
open import Data.List.Properties using (++-identityʳ)
open import Once.Spec.Trace using (End; returned)
import Once.Spec.Trace
open import Once.Denotation.Approx using (approx; endAp)
open import Once.Adequacy.FlatEvents using (module FlatEventTrace)
import Once.IR
import Once.IRTy
open import Once.Denotation.Program using (IRFun; tableEnv; tableCalls; LinkedProgram; irProgram)
import Once.LinCore.LinkedCore
import Once.LinCore.Events.RunOps
import Once.LinCore.Bridge.IR.Proof
import Once.Denotation.DenotTrace as DT
import Once.Compile.Source
import Once.Compile.Main
import Once.Spec.Type
import Once.Spec.Sub
import Once.LinCore.Bridge.Program.Table
import Once.LinCore.Bridge.Program.Build
import Once.LinCore.Bridge.Program.OpsDeclared
import Once.LinCore.Apex.FlatTheorem

module Once.LinCore.FlatTop (Mach : FrameSemantics) (bw : Base → ℕ) where

private
  fmt = fs-numerics Mach
  ans = fs-ffi Mach
  ι   = FrameSemantics.fs-interp Mach

open import Once.LinCore.Core.Syntax fmt using (Defs; LTm; One; Sig; lit; sig; module Defs; module Sig)
open import Once.LinCore.Core.FlatTypes using (funit; Base; int; float; ⟦_⟧b; Lit)
open Sig using (info)
open import Once.LinCore.Core.Meaning fmt ans using (⟦_⟧D; module Sem)
open import Once.LinCore.Events.Semantics fmt ans bw using (Run; ios; Outcome; gives; stop; OpPath; er)
open import Once.LinCore.Core.Values fmt bw using (MV; mone; Trace; mvF)
import Once.LinCore.Events.Semantics
open import Once.LinCore.Image.PlainRuns fmt ans bw using (Plain)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; Sh; Cfg; start)
open import Once.LinCore.Events.Total fmt ans bw using (World; exec; Ran; module Ran)
open import Once.LinCore.Bridge.IR.PassMeaning fmt ans using (⟦_⟧P; ev; pass-okᶠ; pass-okP)
open import Once.LinCore.Bridge.IR.PassSyntax fmt using (Prog; IR; trP; tr)
import Once.LinCore.Events.BudgetSound
import Once.LinCore.AgreeRun
import Once.LinCore.Machine.Op
module AgreeRun = Once.LinCore.AgreeRun fmt ans bw
open import Once.LinCore.Events.Total fmt ans bw using (WTr)
open import Once.LinCore.Machine.OpStep fmt ans bw using (module Agree)
open import Once.LinCore.Image.Universe fmt bw using (module Program; ps; defsGot; module Univ)
open Univ using (ops)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Membership.Propositional using (_∈_)
open import Once.Denotation.Program using (Declared-at)
open import Once.SigOp.Info using (module SigOpInfo)
open import Once.LinCore.Events.Spends fmt ans bw using (module Budget; UnCut; CutsIn; rounds)
open import Once.LinCore.Events.Total fmt ans bw using (CutOp)
module BudgetSound = Once.LinCore.Events.BudgetSound fmt ans bw
open import Once.LinCore.Image.Machine fmt bw using (Codeᴵ; halted)
open import Once.LinCore.Image.Run fmt ans bw using (Ret; []ʳ)
open import Once.LinCore.Image.Simulation fmt ans bw using (StepsI; loops)
open import Once.LinCore.Image.SimulationRun fmt ans bw using (image-noleak; image-halts; image-cut)
open import Once.LinCore.Labels fmt ans bw using (module NoLabels)
open import Once.LinCore.Lower fmt bw using (module Program′)
open import Once.LinCore.PointAt fmt ans bw using (module Ctl)
open import Once.LinCore.Machine.OpStep fmt ans bw using (evsOf; ioEvent)
open import Once.LinCore.RunWord fmt ans bw using (module RunW)
open import Once.LinCore.Start fmt ans bw using (module StartR)
open import Once.LinCore.End fmt ans bw using (module EndR)
open import Once.LinCore.OpStep fmt ans bw using (SlotApart)
open import Once.LinCore.Apex.Lowered fmt ans bw using (Lowered; module Lowered; f-end; f-halt; mainᴵ)
import Once.LinCore.Bridge.IR.Translate
import Once.LinCore.Bridge.IR.PassMeaning
module BP = Once.LinCore.Bridge.IR.Proof fmt ans
open import Once.LinCore.Bridge.IR.Casts fmt ans using (casts)
open import Once.LinCore.Table fmt ans using (env-ok)
open import Once.LinCore.Events.RunBisimilar fmt ans using (run-≈)
module FromIR = Once.LinCore.Bridge.IR.Translate fmt
module LinkedCore = Once.LinCore.LinkedCore fmt ans bw
module RunOps = Once.LinCore.Events.RunOps fmt ans bw

------------------------------------------------------------------------
-- ★★ R0 (D524): the flat theorem over any lowering (`Gen`), the program
-- linked (`Linked`), the compiled program's flat theorem from any lowering
-- (`ExprApexL`), and the world/meaning they are over: moved to `Apex.FlatTheorem`
-- (plan 0.159, so the VCode tops load none of the slot lowering's
-- simulation) and named back here, unchanged.
------------------------------------------------------------------------

module FG = Once.LinCore.Apex.FlatTheorem Mach bw

-- ★ the world the machine's interpretation is (D448)
Wι : World
Wι = FG.Wι

-- how a run's outcome is observed to end
endO : ∀ {B} → Outcome B → Maybe (End Data.Unit.⊤)
endO = FG.endO

-- the meaning of program `f₀` over `ds`, and what it shows at a budget from the empty log
obsP : ∀ {Γ} (ds : Defs Γ) (f₀ : LTm Γ One One) → ℕ → TM.Run (Once.Denotation.Approx.Ap Data.Unit.⊤)
obsP = FG.obsP

-- the compiled program's run in the world, at a budget (D449)
RP : ∀ {Γ} (ds : Defs Γ) (f₀ : LTm Γ One One) (K : ℕ) → Ran Wι ds f₀ mone mone 1 K []
RP = FG.RP

module Gen = FG.Gen
module Linked = FG.Linked
module ExprApexL = FG.ExprApexL


module Top {Γ} (ds : Defs Γ) (f₀ : LTm Γ One One)
           (ldConst : ∀ {b} → Lit b → AbstractInstr)
           (ld-nl : ∀ {b} (v : Lit b) → NoLabels.mark {Mach} (ldConst v) ≡ nothing)
           (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue Mach)
           (w-int   : ∀ (n : ⟦ int ⟧b)   → wordOf {int} n ≡ SV-Lit fits-int n)
           (w-float : ∀ (n : ⟦ float ⟧b) → wordOf {float} n ≡ SV-Lit fits-float n)
           (entry-frame : FrameSemantics.Frame Mach) (entry-regs : Registers Mach) where
  open FlatMachine {Mach} using (FlatState; module FlatState)
  open FlatState using (floc; fpc)
  open FlatStepsAPI {Mach} using (FlatSteps)
  open FlatEventTrace {Mach} using (flat-events)

  image = Program′.image ds f₀ ldConst
  open Ctl {Mach} ds f₀ ldConst ld-nl using (main)
  start-fs = StartR.start-fs {Mach} ds f₀ ldConst ld-nl wordOf entry-frame entry-regs
  open RunW {Mach} ds f₀ ldConst ld-nl wordOf using (AgreesAll)
  module OM = Once.LinCore.Machine.Op.OM Mach bw (Program.U ds f₀) wordOf w-int w-float using (module Dispatch; module Linked)

  -- the meaning, and what it shows at a budget from the empty log
  obs : ℕ → TM.Run (Once.Denotation.Approx.Ap Data.Unit.⊤)
  obs = obsP ds f₀

  -- the compiled program's run in the world, at a budget (D449)
  R : (K : ℕ) → Ran Wι ds f₀ mone mone 1 K []
  R = RP ds f₀

  module _ (ld : ∀ {b} (v : Lit b) (fs : FlatState)
                 → FlatMachine.flat-exec-instr {Mach} (ldConst v) image fs
                   ≡ record fs { floc = record (floc fs) { regs = writeReg (LocState.regs (floc fs)) Output (wordOf (lit v)) } ; fpc = suc (fpc fs) })
              -- ★ LINKED (D450): the program's ops are declared by the interpretation the machine runs against
              (decl : ∀ {s} → s ∈ ops (Program.U ds f₀) → Declared-at (TM.Interp.sig ι) (info s) (SigOpInfo.sem (info s)))
              -- the lowering's own limit: no call with an answer in memory has an argument there
              (ap : SlotApart {Mach} image) where
    open EndR {Mach} ds f₀ ldConst ld-nl wordOf using (ends)
    open RunW {Mach} ds f₀ ldConst ld-nl wordOf using (from-startC)


    -- ★ LINKED (D450): the world's run meets no call the interpretation leaves unanswered (`Linked`)
    o-uncut : ∀ k → UnCut (Ran.run (R k))
    o-uncut = Linked.o-uncut ds f₀ wordOf w-int w-float decl


    -- the machine agrees along an image run the world answered (`AgreeRun`), the ops' contracts dispatched
    module ARo = AgreeRun.AR {Mach} ds f₀ ldConst ld-nl wordOf ι
                      (λ {s} {x} {y₀} {tp} {L} {L′} → OM.Dispatch.o-op decl {s} {x} {y₀} {tp} {L} {L′})
                      (λ {s} {x} {tp} {L} {L′} → OM.Dispatch.o-opend decl {s} {x} {tp} {L} {L′})
                      using (agrees-all)

    -- ★ R0 (D524): the slot lowering (`Lower`), as the apex consumes it
    Lw : Lowered {Mach} ds f₀ Wι []
    Lw = record { image = image ; start-fs = start-fs ; start-ending = refl ; start-log = refl
                ; ends = λ st w fin → ends ld ap entry-frame entry-regs st (ARo.agrees-all st w) fin
                ; from-startC = λ st w → from-startC ld ap entry-frame entry-regs st (ARo.agrees-all st w) }


------------------------------------------------------------------------
-- ★ THE BRIDGE'S PROGRAM (D460–D462): the table from the definitions'
-- sources (`Bridge.Program.Table`, in `Compile.tableOf`'s order) and the core's `main`
-- (`Compile.mainEntry`'s, at main's grade), against master's meaning.
------------------------------------------------------------------------

module ExprTop (tl : List Once.Compile.Source.CompiledSrc) (gb : Once.LinCore.Bridge.Program.Build.GradedBodies fmt tl)
               {ty : Once.Spec.Type.Type} (pm : ty Once.Spec.Sub.<: Once.Compile.Main.EffUU)
               (gm : Once.LinCore.Bridge.Program.Build.MainGraded fmt (Once.LinCore.Bridge.Program.Build.ETProg.rs (Once.LinCore.Bridge.Program.Build.exprTable fmt tl)) pm)
               (ldConst : ∀ {b} → Lit b → AbstractInstr)
               (ld-nl : ∀ {b} (v : Lit b) → NoLabels.mark {Mach} (ldConst v) ≡ nothing)
               (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue Mach)
               (w-int   : ∀ (n : ⟦ int ⟧b)   → wordOf {int} n ≡ SV-Lit fits-int n)
               (w-float : ∀ (n : ⟦ float ⟧b) → wordOf {float} n ≡ SV-Lit fits-float n)
               (entry-frame : FrameSemantics.Frame Mach) (entry-regs : Registers Mach) where
  module ET = Once.LinCore.Bridge.Program.Table fmt ans
  module EB = Once.LinCore.Bridge.Program.Build fmt
  t = EB.exprTable tl
  ds = EB.ETProg.defs t
  f₀ = EB.mainCore (EB.ETProg.rs t) pm
  tbl = EB.tblOf tl
  module TP = Top ds f₀ ldConst ld-nl wordOf w-int w-float entry-frame entry-regs

  -- the bridge's program's ops are canonical (D464): a block named by its
  -- digest, a primitive a comparison (`Bridge.Program.OpsDeclared`, beside `decl`)
  canon : Once.LinCore.Bridge.Program.Build.SrcsDecl fmt (TM.Interp.sig ι) tl → ∀ {s} → s ∈ ops (Program.U ds f₀) → Canonical (info s)
  canon srcs m = proj₂ (Once.LinCore.Bridge.Program.OpsDeclared.Table.decl-ok fmt bw (TM.Interp.sig ι) tl srcs pm m)

------------------------------------------------------------------------
-- ★ THE COMPILED PROGRAM'S (D460–D462): a program `ir` over `tbl` with the
-- bridge's facts (`Bridge.Program.Build.Bridged`, which the compile pipeline gives:
-- `Bridge.Program.Linked.bridged`): its core, its ops canonical, and the slot lowering
-- of it (`XT.TP`: its image and `Lowered`). Its flat theorem at master's
-- meaning is `ExprApexL`'s, of any lowering (plan 0.159 RT).
------------------------------------------------------------------------

module ExprApex (tbl : List IRFun) (ir : Once.IR.IR Once.IRTy.Unit Once.IRTy.Unit)
                (bf : Once.LinCore.Bridge.Program.Build.Bridged fmt (TM.Interp.sig ι) tbl ir)
                (ldConst : ∀ {b} → Lit b → AbstractInstr)
                (ld-nl : ∀ {b} (v : Lit b) → NoLabels.mark {Mach} (ldConst v) ≡ nothing)
                (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue Mach)
                (w-int   : ∀ (n : ⟦ int ⟧b)   → wordOf {int} n ≡ SV-Lit fits-int n)
                (w-float : ∀ (n : ⟦ float ⟧b) → wordOf {float} n ≡ SV-Lit fits-float n)
                (entry-frame : FrameSemantics.Frame Mach) (entry-regs : Registers Mach) where
  module BF = Once.LinCore.Bridge.Program.Build.Bridged bf
  module XT = ExprTop BF.tl BF.gb BF.mpm BF.mg ldConst ld-nl wordOf w-int w-float entry-frame entry-regs
  ds = XT.ds
  f₀ = XT.f₀

  -- its ops are canonical (D464)
  canon : ∀ {s} → s ∈ ops (Program.U ds f₀) → Canonical (info s)
  canon = XT.canon BF.sd
