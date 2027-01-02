-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Apex.Instance (was `VApexI`, T4b) — plan 0.159 R2b: ★ THE APEX INSTANCE AND ITS PROVED
-- FACTS, named once, away from `VCode.Sim.Base.Assembly`'s cone (loading it leaves `VCode.Apex.BaseSimulation`
-- no heap to spare). The instance: a machine `Mach` (the core's format and
-- answers its own), its literal load and words (`Machine.Literals`), the
-- emitted sizing (`EmitAt.Prog.frOf`, route 1: `fr`, `fr-eq`), the lowering's program
-- (`VCode.Sim.Owed.Function.F.Prog`, the recognised folds found by `find-fold`) and main's
-- start memory after `c-start` (`VCode.Apex.OwedInstance.Start.m₀`). Each fact below is
-- `VCode.Sim.Base.Assembly.BB.Owed`'s field of its name, at this instance:
--
--   * `arch` (`VCode.Sim.Step.FoldCall.MonoidArch`): the add on registers, a word SigOp at any frame
--     (`Rx.rxW`), the literals and an `Int`'s word (`VCode.Arm.Monoid.Literal`),
--     the widths (`VCode.Apex.OwedMachine.bits`);
--   * `o-lit`, `o-run₀`, `o-fs₀`, `o-start-log`, `o-fit` (route 1: at the emitted sizing), `o-fn`
--     (D740).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _≤_)
import Data.Nat
open import Data.Bool.Base using (true; false)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; _∷_)
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.LinCore.Core.FlatTypes using (Base)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Label using (e-fn; e-thunk)

module Once.LinCore.VCode.Apex.Instance (Mach : FrameSemantics) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax (fs-numerics Mach) using (One; Defs; LTm; Tm; Sig; LF∙; μt; _⊗t_; shapeF; lentOn)
open import Once.LinCore.CoreOpt.Recognise.Monoid (fs-numerics Mach) using (monoidFold?)
open import Once.LinCore.CoreOpt.Recognise.Verdict (fs-numerics Mach) using (lentRead)
open import Once.LinCore.CoreOpt.Recognise.Table (fs-numerics Mach) using (isOp)
open import Once.LinCore.Image.Machine (fs-numerics Mach) bw using (Key; BSig; bsig; kfold; kbfold)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Image.Universe (fs-numerics Mach) bw using (univ; allK; module ProgramW)
open import Once.LinCore.Core.Values (fs-numerics Mach) bw using (wsz)
open import Once.LinCore.VCode.Syntax (fs-numerics Mach) using (VFun; module VFun; module Step; module Machine)
open import Once.LinCore.VCode.Compile.Lower (fs-numerics Mach) bw using (module Lowering; module ProgramV; cellW; muLay)
open import Once.LinCore.Lower (fs-numerics Mach) bw using (nameOf; idx; tl)
open import Once.LinCore.VCode.Sim.Base.WhichCall (fs-numerics Mach) (fs-ffi Mach) bw using (NotSum; NotArm)
open import Once.LinCore.VCode.Layers (fs-numerics Mach) (fs-ffi Mach) bw using (locOf)
open import Once.LinCore.Machine.Literals Mach bw using (ldConst; wordOf)
import Once.LinCore.VCode.Compile.Emit
import Once.LinCore.VCode.Machine.FrameCoversCode
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Base.MainEnd
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Sim.Owed.Function
import Once.LinCore.VCode.Sim.Owed.Trampoline
import Once.LinCore.VCode.Apex.OwedInstance
import Once.LinCore.VCode.Apex.OwedMachine
import Once.LinCore.VCode.Arm.Monoid.Literal
import Once.LinCore.VCode.Sim.Step.FoldCall
import Once.LinCore.VCode.Passes.Compiled
import Once.LinCore.VCode.Passes.SinkFn
import Once.LinCore.Core.Syntax
import Once.LinCore.VCode.Machine.FrameOf
import Once.LinCore.VCode.Emit.Start
import Once.LinCore.VCode.Compile.Lower

module I {Γ} (ds : Defs Γ) (f : LTm Γ One One)
         -- the emission's register count and the arch's register SigOps (`VCode.Compile.Emit.Emit`)
         (k : ℕ) (ro : RegOps)
         -- master's start state's frame and registers, and the image the flat machine runs
         (entry-frame : FrameSemantics.Frame Mach) (entry-regs : Registers Mach) (image : AbstractTrace) where

  ----------------------------------------------------------------------
  -- ★ the instance (no module of the cone is applied: an application copies its whole signature)
  ----------------------------------------------------------------------

  -- ★ (opaque: a user of the instance never unfolds the program, its sizing or its start memory.
  -- `VCode.Sim.Base.Assembly.BB`'s statements (`Case`: `Land … Pv`, `KIn`) at the concrete names would otherwise reduce
  -- through the lowering when a record field's type is elaborated: past 3.5 GB in `VCode.Apex.BaseSimulation`)
  opaque
    -- (plan 0.159 route 1) the lowering's program runs at the EMITTED sizing (`EmitAt.Prog.frOf` over the compiler's
    -- bounds and free functions, `Passes.Compiled.compiled`): no sizing stage stands between it and the emitted program
    -- (B4) a function's size its emitted form's (`Passes.SinkFn.passFn`): what the program emits
    fr : VFun ℕ → ℕ
    fr g = Once.LinCore.VCode.Compile.Emit.EmitAt.Prog.frOf (fs-numerics Mach) ldConst k ro
           (Once.LinCore.VCode.Passes.Compiled.Compiled.H (Once.LinCore.VCode.Passes.Compiled.compiled Mach ds f k ro))
           (Once.LinCore.VCode.Passes.Compiled.Compiled.free (Once.LinCore.VCode.Passes.Compiled.compiled Mach ds f k ro))
           (Once.LinCore.VCode.Passes.SinkFn.passFn (fs-numerics Mach) bw ldConst k ro g)

    fr-eq : fr ≡ λ g → Once.LinCore.VCode.Compile.Emit.EmitAt.Prog.frOf (fs-numerics Mach) ldConst k ro
           (Once.LinCore.VCode.Passes.Compiled.Compiled.H (Once.LinCore.VCode.Passes.Compiled.compiled Mach ds f k ro))
           (Once.LinCore.VCode.Passes.Compiled.Compiled.free (Once.LinCore.VCode.Passes.Compiled.compiled Mach ds f k ro))
                   (Once.LinCore.VCode.Passes.SinkFn.passFn (fs-numerics Mach) bw ldConst k ro g)
    fr-eq = refl

    Pv : List (VFun ℕ)
    Pv = Once.LinCore.VCode.Sim.Owed.Function.F.Prog (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst fr wordOf

    m₀ : Step.Mem {Mach} {ℕ} Data.Nat._≟_ ldConst
    m₀ = Once.LinCore.VCode.Apex.OwedInstance.Start.m₀ (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst fr wordOf Pv entry-frame entry-regs image

    fP : ∀ {Γ′} (ds′ : Defs Γ′) F {E A} {pa : SrcPath} (alg : Tm Γ′ E (LF∙ F A) A)
           (p : (bsig (just E) (μt F) A , kfold {at = pa} ds′ F alg) ∈ allK (univ ds f)) {r}
       → monoidFold? ds′ F alg ≡ just r
       → Machine.findFn {Mach} {ℕ} Data.Nat._≟_ ldConst fr Pv (e-fn (nameOf (idx p)))
         ≡ just (Lowering.monoidFoldFun (univ ds f) (ProgramW.ncty ds f (univ ds f) refl) (idx p) (wsz E)
                   (cellW (muLay F) (wsz (LF∙ F (μt F)))) r)
    fP = Once.LinCore.VCode.Sim.Owed.Function.F.find-fold (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst fr wordOf

    -- (T3b S6b) the lent folds read as arms (`VCode.Sim.Owed.Function.F.find-lent`)
    fL : ∀ {Γ′} (ds′ : Defs Γ′) F {E A} {pa : SrcPath} (p : lentOn ≡ true) (alg : Tm Γ′ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A)
           (q : (bsig (just (μt F ⊗t E)) One A , kbfold {at = pa} ds′ F p alg) ∈ allK (univ ds f)) {r}
       → lentRead ds′ F alg ≡ just r
       → Machine.findFn {Mach} {ℕ} Data.Nat._≟_ ldConst fr Pv (e-fn (nameOf (idx q)))
         ≡ just (Lowering.lentFoldFun (univ ds f) (ProgramW.ncty ds f (univ ds f) refl) (idx q) (wsz E) r)
    fL = Once.LinCore.VCode.Sim.Owed.Function.F.find-lent (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst fr wordOf

  -- ★ (plan 0.159 route 1) the lowering's program is the simulation's (`Sim.Owed.Function.F.Prog`; `Passes.Compiled.prog-vp`
  -- relates it to the emitted one) and its start the emission's at the emitted sizing, at any image, the main a universe equation's
  -- `mainV`: what `Passes.Owed.pass-sim` hands the sinking's simulation (`Passes.SinkSim.sink-sim`).
  -- (D701: nothing here compares the program across two spellings of the universe; `fr` stays sealed)
  opaque
    unfolding Pv m₀

    Pv-def : Pv ≡ Once.LinCore.VCode.Sim.Owed.Function.F.Prog (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst fr wordOf
    Pv-def = refl

    start-eq : ∀ (VP′ : List (VFun ℕ)) (image′ : AbstractTrace) V (eV : univ ds f ≡ V)
             → subst (Machine.VState {Mach} {ℕ} Data.Nat._≟_ ldConst) fr-eq
                 (Once.LinCore.VCode.Sim.Base.MainEnd.EB.vstart (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst fr wordOf Pv m₀)
               ≡ Once.LinCore.VCode.Emit.Start.Start.v₀ (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ldConst (λ g → Once.LinCore.VCode.Compile.Emit.EmitAt.Prog.frOf (fs-numerics Mach) ldConst k ro (Once.LinCore.VCode.Passes.Compiled.Compiled.H (Once.LinCore.VCode.Passes.Compiled.compiled Mach ds f k ro)) (Once.LinCore.VCode.Passes.Compiled.Compiled.free (Once.LinCore.VCode.Passes.Compiled.compiled Mach ds f k ro)) (Once.LinCore.VCode.Passes.SinkFn.passFn (fs-numerics Mach) bw ldConst k ro g))
                   VP′ k ro (Once.LinCore.VCode.Passes.Compiled.Compiled.H (Once.LinCore.VCode.Passes.Compiled.compiled Mach ds f k ro)) image′ (Once.LinCore.VCode.Compile.Lower.ProgramV.mainV (fs-numerics Mach) bw ds f V eV) entry-frame entry-regs
    start-eq VP′ image′ V eV =
      trans (cong (subst (Machine.VState {Mach} {ℕ} Data.Nat._≟_ ldConst) fr-eq)
                  (Once.LinCore.VCode.Apex.OwedInstance.Start.start-at (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst fr wordOf Pv
                     entry-frame entry-regs image V eV VP′ k ro (Once.LinCore.VCode.Passes.Compiled.Compiled.H (Once.LinCore.VCode.Passes.Compiled.compiled Mach ds f k ro))))
            (Once.LinCore.VCode.Emit.Start.resize (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ldConst fr-eq VP′ VP′ k ro
               (Once.LinCore.VCode.Passes.Compiled.Compiled.H (Once.LinCore.VCode.Passes.Compiled.compiled Mach ds f k ro)) (Once.LinCore.VCode.Passes.Compiled.Compiled.H (Once.LinCore.VCode.Passes.Compiled.compiled Mach ds f k ro)) image image′ (Once.LinCore.VCode.Compile.Lower.ProgramV.mainV (fs-numerics Mach) bw ds f V eV) entry-frame entry-regs)

  -- the fold arm's target facts' record, at the instance
  MonoidArch : Set₁
  MonoidArch = Once.LinCore.VCode.Sim.Step.FoldCall.SS.MonoidArch (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst fr wordOf Pv fP

  -- ★ the facts, proved over the instance's definitions
  opaque
    unfolding fr Pv m₀ fP

    arch : MonoidArch
    arch = record
      { rx       = Once.LinCore.VCode.Apex.OwedInstance.Rx.rxW (fs-numerics Mach) (fs-ffi Mach) bw {Mach} (univ ds f) (ProgramW.ncty ds f (univ ds f) refl)
                     wordOf ldConst fr Pv k ro
      ; litW     = Once.LinCore.VCode.Arm.Monoid.Literal.LL.litW Mach bw (univ ds f) (ProgramW.ncty ds f (univ ds f) refl) fr Pv
      ; lit-out  = Once.LinCore.VCode.Arm.Monoid.Literal.LL.lit-out Mach bw (univ ds f) (ProgramW.ncty ds f (univ ds f) refl) fr Pv
      ; lit-kept = Once.LinCore.VCode.Arm.Monoid.Literal.LL.lit-kept Mach bw (univ ds f) (ProgramW.ncty ds f (univ ds f) refl) fr Pv
      ; lit-int  = Once.LinCore.VCode.Arm.Monoid.Literal.LL.lit-int Mach bw (univ ds f) (ProgramW.ncty ds f (univ ds f) refl) fr Pv
      ; w-int    = Once.LinCore.VCode.Arm.Monoid.Literal.LL.w-int Mach bw (univ ds f) (ProgramW.ncty ds f (univ ds f) refl) fr Pv
      ; bits     = Once.LinCore.VCode.Apex.OwedMachine.M.bits Mach bw (univ ds f) (ProgramW.ncty ds f (univ ds f) refl) fr Pv }

    ----------------------------------------------------------------------
    -- ★ the apex facts (D740), at the instance
    ----------------------------------------------------------------------

    o-lit : Once.LinCore.VCode.Machine.LoadCell.L.LitOK (fs-numerics Mach) (fs-ffi Mach) bw {Mach} (univ ds f) (ProgramW.ncty ds f (univ ds f) refl) wordOf ldConst fr Pv
    o-lit = Once.LinCore.VCode.Apex.OwedMachine.M.lit-ok Mach bw (univ ds f) (ProgramW.ncty ds f (univ ds f) refl) fr Pv

    o-run₀ : LocState.halted (locOf {Mach} ldConst fr (Once.LinCore.VCode.Sim.Base.MainEnd.EB.vstart (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst fr wordOf Pv m₀)) ≡ false
    o-run₀ = Once.LinCore.VCode.Apex.OwedInstance.Start.o-run₀ (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst fr wordOf Pv entry-frame entry-regs image

    o-fs₀ : Once.LinCore.VCode.Sim.Relation.R.FrameOK (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst fr wordOf (Once.LinCore.VCode.Sim.Base.MainEnd.EB.vstart (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst fr wordOf Pv m₀)
    o-fs₀ = Once.LinCore.VCode.Apex.OwedInstance.Start.o-fs₀ (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst fr wordOf Pv entry-frame entry-regs image

    o-start-log : LocState.ev-log (locOf {Mach} ldConst fr (Once.LinCore.VCode.Sim.Base.MainEnd.EB.vstart (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst fr wordOf Pv m₀)) ≡ []
    o-start-log = Once.LinCore.VCode.Apex.OwedInstance.Start.o-start-log (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst fr wordOf Pv entry-frame entry-regs image

    o-start-nf : LocState.faulted (locOf {Mach} ldConst fr (Once.LinCore.VCode.Sim.Base.MainEnd.EB.vstart (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst fr wordOf Pv m₀)) ≡ false
    o-start-nf = Once.LinCore.VCode.Apex.OwedInstance.Start.o-start-nf (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst fr wordOf Pv entry-frame entry-regs image

    -- (route 1) the emitted sizing covers every function's code (`VCode.Machine.FrameOf.fit-frOf`)
    o-fit : ∀ g → Once.LinCore.VCode.Machine.FrameCoversCode.F.FitF (fs-numerics Mach) bw {Mach} ldConst fr g
    o-fit g = Once.LinCore.VCode.Passes.SinkFn.fit-pass (fs-numerics Mach) bw ldConst k ro {Mach} (λ v → wordOf (Once.LinCore.Core.Syntax.lit (fs-numerics Mach) v))
                (Once.LinCore.VCode.Compile.Emit.EmitAt.Prog.frOf (fs-numerics Mach) ldConst k ro
           (Once.LinCore.VCode.Passes.Compiled.Compiled.H (Once.LinCore.VCode.Passes.Compiled.compiled Mach ds f k ro))
           (Once.LinCore.VCode.Passes.Compiled.Compiled.free (Once.LinCore.VCode.Passes.Compiled.compiled Mach ds f k ro)))
                g
                (Once.LinCore.VCode.Machine.FrameOf.FO.fit-frOf (fs-numerics Mach) bw {Mach} ldConst k ro
                  (Once.LinCore.VCode.Passes.Compiled.Compiled.H (Once.LinCore.VCode.Passes.Compiled.compiled Mach ds f k ro))
                  (Once.LinCore.VCode.Passes.Compiled.Compiled.free (Once.LinCore.VCode.Passes.Compiled.compiled Mach ds f k ro))
                  (Once.LinCore.VCode.Passes.SinkFn.passFn (fs-numerics Mach) bw ldConst k ro g))

    o-fn : ∀ {σ′ : BSig} {κ : Key σ′} (p : (σ′ , κ) ∈ allK (univ ds f)) → NotSum κ → NotArm κ
         → Machine.findFn {Mach} {ℕ} Data.Nat._≟_ ldConst fr Pv (e-fn (nameOf (idx p)))
           ≡ just (Once.LinCore.VCode.Sim.Relation.R.rootFun (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst fr wordOf
                     (Once.LinCore.VCode.Sim.Relation.R.r-blk p))
    o-fn = Once.LinCore.VCode.Sim.Owed.Function.F.o-fn-proof (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst fr wordOf

    -- (D741) a key's trampoline is found under its index's thunk name (`VCode.Sim.Owed.Trampoline`: the program matched as a list)
    o-tfn : ∀ {σ′ : BSig} {κ : Key σ′} (p : (σ′ , κ) ∈ allK (univ ds f)) {g}
          → Lowering.tramp (univ ds f) (ProgramW.ncty ds f (univ ds f) refl) (idx p) κ ≡ g ∷ []
          → Machine.findFn {Mach} {ℕ} Data.Nat._≟_ ldConst fr Pv (e-thunk (tl (idx p))) ≡ just g
    o-tfn = Once.LinCore.VCode.Sim.Owed.Trampoline.T.o-tfn-via (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst fr wordOf Pv _ refl
