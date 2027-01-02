-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Shape.ListMapLands — plan 0.159, the owned list-map B2: ★ A COVERED MAP'S KEY OWES NOTHING, at the
-- apex's instance (`VCode.Apex.Instance`): what `Sim.Base.ListArm.ListOwed` asks — the core's run (`Arm.ListMap.FnRunMap.
-- orunM`) and the machine's call (`Sim.Step.ListCall.list-callO`) — from the map's run at its name
-- (`Arm.ListMap.FnRunMap.fnRunMap`), the name finding the in-place loop (`Sim.Owed.Function.F.find-map`).
-- `Shape.OwedArmLands` narrows its `list-owed` by it, where the cover reads the key (`Arm.ListMap.CoverDec.CD.listCov`).
-- (Its own module: the run at the name is the costliest check of the landing.)
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product.Base using (_,_)
open import Data.Bool.Base using (true)
open import Data.Maybe.Base using (just)
import Data.Nat
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; subst; sym)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi)
open import Once.CCC.Machine.SMCore using (Registers; AbstractTrace; RegOps)
open import Once.CCC.Label using (e-fn)
open import Once.LinCore.Core.FlatTypes using (Base)
open import Once.SourcePath using (SrcPath)

module Once.LinCore.VCode.Shape.ListMapLands (Mach : FrameSemantics) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax (fs-numerics Mach) using (One; Defs; LTm; Tm; LF∙; μt; Kone; _⊕f_; Kb; _⊗f_; Idf; _⊗t_; lentOn; borrows)
open import Once.LinCore.Image.Machine (fs-numerics Mach) bw using (kfold; kbfold; bsig)
open import Once.LinCore.Image.Universe (fs-numerics Mach) bw using (allK; univ; module ProgramW)
open import Once.LinCore.Lower (fs-numerics Mach) bw using (nameOf; idx)
open import Once.LinCore.VCode.Syntax (fs-numerics Mach) using (module Machine)
open import Once.LinCore.Core.Values (fs-numerics Mach) bw using (wsz)
open import Data.List.Base using (_∷_; []; _++_; upTo)
open import Once.LinCore.VCode.Compile.Lower (fs-numerics Mach) bw using (listOn; module Lowering)
open import Once.LinCore.Machine.Literals Mach bw using (ldConst; wordOf)
import Once.LinCore.VCode.Apex.Instance
import Once.LinCore.VCode.Apex.OwedMachine
import Once.LinCore.VCode.Arm.Recursion.Expr
import Once.LinCore.VCode.Sim.Owed.Function
import Once.LinCore.VCode.Sim.Base.ListArm
import Once.LinCore.VCode.Sim.Step.ListCall
import Once.LinCore.VCode.Arm.ListMap.FnRunMap
import Once.LinCore.VCode.Arm.ListMap.Cover
import Once.LinCore.VCode.Arm.ListMap.CoverB
import Once.LinCore.VCode.Arm.ListMap.FnRunMapB

module LL {Γ} (ds : Defs Γ) (f : LTm Γ One One) (k : ℕ) (ro : RegOps)
          (entry-frame : FrameSemantics.Frame Mach) (entry-regs : Registers Mach) (image : AbstractTrace)
          -- the world's contract at a returning op (`Shape.OwedArmLands.Lands`'s `oV`)
          (oV : Once.LinCore.VCode.Arm.Recursion.Expr.EX.OpC (fs-numerics Mach) (fs-ffi Mach) bw {Mach} (univ ds f)
                  (ProgramW.ncty ds f (univ ds f) refl) wordOf ldConst
                  (Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image)
                  (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image)) where
  private
    module PW = ProgramW ds f (univ ds f) refl using (U; ncty)
    U = PW.U
    NCTY = PW.ncty
    frI = Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image
    PvI = Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image
    module OF = Once.LinCore.VCode.Sim.Owed.Function.F (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst frI wordOf using (find-map; find-mapB)
    module EXM = Once.LinCore.VCode.Arm.Recursion.Expr.EX (fs-numerics Mach) (fs-ffi Mach) bw {Mach} (univ ds f) NCTY wordOf ldConst frI PvI using (plainE)
    module OM = Once.LinCore.VCode.Apex.OwedMachine.M Mach bw (univ ds f) NCTY frI PvI using (lit-ok)
    module LAM = Once.LinCore.VCode.Sim.Base.ListArm.LA (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst frI wordOf PvI using (ListOwed; ListOwedW)
    module LCm = Once.LinCore.VCode.Sim.Step.ListCall.LC (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst frI wordOf PvI using (ListFnRun; ListFnRunB; list-callB; list-callO)
    module FMp = Once.LinCore.VCode.Arm.ListMap.FnRunMap.FM (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst frI wordOf PvI using (orunM; module Owned)
    module CMm = Once.LinCore.VCode.Arm.ListMap.Cover.CM (fs-numerics Mach) bw (univ ds f) NCTY using (CovM; inPlace; stepM; module CovM)
    module FMBp = Once.LinCore.VCode.Arm.ListMap.FnRunMapB.FMB (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst frI wordOf PvI using (orunMB; module Lent)
    module CMB = Once.LinCore.VCode.Arm.ListMap.CoverB.CMB (fs-numerics Mach) bw (univ ds f) NCTY

    -- a covered lent map's name finds its destination-passing loop (`Sim.Owed.Function.F.find-mapB`), as `fM`
    fMB : ∀ {Γ′} {ds′ : Defs Γ′} {E b₁ b₂} {pa : SrcPath} {p : lentOn ≡ true}
            {alg : Tm Γ′ (LF∙ (Kone ⊕f (Kb b₁ ⊗f Idf)) (μt (Kone ⊕f (Kb b₁ ⊗f Idf))) ⊗t E) (LF∙ (Kone ⊕f (Kb b₁ ⊗f Idf)) (μt (Kone ⊕f (Kb b₂ ⊗f Idf)))) (μt (Kone ⊕f (Kb b₂ ⊗f Idf)))}
            (q : (bsig (just (μt (Kone ⊕f (Kb b₁ ⊗f Idf)) ⊗t E)) One (μt (Kone ⊕f (Kb b₂ ⊗f Idf))) , kbfold {at = pa} ds′ (Kone ⊕f (Kb b₁ ⊗f Idf)) p alg) ∈ allK U)
        → listOn (kbfold {at = pa} ds′ (Kone ⊕f (Kb b₁ ⊗f Idf)) p alg) ≡ true → (C : CMB.CovMB ds′ alg)
        → Machine.findFn {Mach} {ℕ} Data.Nat._≟_ ldConst frI PvI (e-fn (nameOf (idx q)))
          ≡ just (Lowering.named (univ ds f) NCTY (idx q) (CMB.freshFun (idx q) (wsz E) (wsz E ∷ upTo (wsz E)) (CMB.stepB (wsz E) (CMB.CovMB.is C) (CMB.CovMB.v C)) (CMB.CovMB.fr′ C)))
    fMB {E = E} q l C =
      subst (λ P → Machine.findFn {Mach} {ℕ} Data.Nat._≟_ ldConst frI P (e-fn (nameOf (idx q)))
                   ≡ just (Lowering.named (univ ds f) NCTY (idx q) (CMB.freshFun (idx q) (wsz E) (wsz E ∷ upTo (wsz E)) (CMB.stepB (wsz E) (CMB.CovMB.is C) (CMB.CovMB.v C)) (CMB.CovMB.fr′ C))))
            (sym (Once.LinCore.VCode.Apex.Instance.I.Pv-def Mach bw ds f k ro entry-frame entry-regs image))
            (OF.find-mapB q l C)

    -- a covered map's name finds its in-place loop, at the program `Pv` is (`Sim.Owed.Function.F.find-map`, moved along
    -- the opaque `Pv-def`; its type written out, no hole for Agda to solve against the program)
    fM : ∀ {Γ′} {ds′ : Defs Γ′} {E b₁ b₂} {pa : SrcPath}
           {alg : Tm Γ′ E (LF∙ (Kone ⊕f (Kb b₁ ⊗f Idf)) (μt (Kone ⊕f (Kb b₂ ⊗f Idf)))) (μt (Kone ⊕f (Kb b₂ ⊗f Idf)))}
           (p : (bsig (just E) (μt (Kone ⊕f (Kb b₁ ⊗f Idf))) (μt (Kone ⊕f (Kb b₂ ⊗f Idf))) , kfold {at = pa} ds′ (Kone ⊕f (Kb b₁ ⊗f Idf)) alg) ∈ allK U)
       → listOn (kfold {at = pa} ds′ (Kone ⊕f (Kb b₁ ⊗f Idf)) alg) ≡ true → (C : CMm.CovM ds′ alg)
       → Machine.findFn {Mach} {ℕ} Data.Nat._≟_ ldConst frI PvI (e-fn (nameOf (idx p)))
         ≡ just (Lowering.named (univ ds f) NCTY (idx p) (CMm.inPlace (idx p) (wsz E) (upTo (wsz E) ++ wsz E ∷ []) (CMm.stepM (wsz E) (CMm.CovM.is C) (CMm.CovM.v C)) (CMm.CovM.fr′ C)))
    fM {E = E} p l C =
      subst (λ P → Machine.findFn {Mach} {ℕ} Data.Nat._≟_ ldConst frI P (e-fn (nameOf (idx p)))
                   ≡ just (Lowering.named (univ ds f) NCTY (idx p) (CMm.inPlace (idx p) (wsz E) (upTo (wsz E) ++ wsz E ∷ []) (CMm.stepM (wsz E) (CMm.CovM.is C) (CMm.CovM.v C)) (CMm.CovM.fr′ C))))
            (sym (Once.LinCore.VCode.Apex.Instance.I.Pv-def Mach bw ds f k ro entry-frame entry-regs image))
            (OF.find-map p l C)

  -- ★★ a covered map's key: its landing's obligations, proved
  list-cov : ∀ {Γ′} {ds′ : Defs Γ′} {E b₁ b₂} {pa : SrcPath}
               {alg : Tm Γ′ E (LF∙ (Kone ⊕f (Kb b₁ ⊗f Idf)) (μt (Kone ⊕f (Kb b₂ ⊗f Idf)))) (μt (Kone ⊕f (Kb b₂ ⊗f Idf)))}
           → listOn (kfold {at = pa} ds′ (Kone ⊕f (Kb b₁ ⊗f Idf)) alg) ≡ true
           → (C : CMm.CovM ds′ alg) → EXM.plainE (Once.LinCore.VCode.Arm.ListMap.Cover.MapRead.h (CMm.CovM.R C)) ≡ true
           → LAM.ListOwed ds′ pa alg
  list-cov {ds′ = ds′} {E} {b₁} {b₂} {pa} {alg} l C pl = record
    { o-run  = FMp.orunM (CMm.CovM.R C)
    ; o-call = λ V iv ij _ _ n″ inv″ → LCm.list-callO (FMp.orunM (CMm.CovM.R C)) fn V iv ij n″ inv″ }
    where
      fn : ∀ (p : (bsig (just E) (μt (Kone ⊕f (Kb b₁ ⊗f Idf))) (μt (Kone ⊕f (Kb b₂ ⊗f Idf))) , kfold {at = pa} ds′ (Kone ⊕f (Kb b₁ ⊗f Idf)) alg) ∈ allK U)
         → LCm.ListFnRun ds′ pa alg (FMp.orunM (CMm.CovM.R C)) (nameOf (idx p))
      fn p = FMp.Owned.fnRunMap OM.lit-ok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) {ds′ = ds′} {b₁} {b₂} {E} {pa} {alg} (idx p) C pl
               (fM p l C)

  -- ★★ (plan 0.159 arm 6) a covered lent map's key: its landing's obligations, proved (the lent pair's core run, the
  -- destination-passing loop at the call)
  list-covB : ∀ {Γ′} {ds′ : Defs Γ′} {E b₁ b₂} {pa : SrcPath} {p : lentOn ≡ true}
                {alg : Tm Γ′ (LF∙ (Kone ⊕f (Kb b₁ ⊗f Idf)) (μt (Kone ⊕f (Kb b₁ ⊗f Idf))) ⊗t E) (LF∙ (Kone ⊕f (Kb b₁ ⊗f Idf)) (μt (Kone ⊕f (Kb b₂ ⊗f Idf)))) (μt (Kone ⊕f (Kb b₂ ⊗f Idf)))}
            → listOn (kbfold {at = pa} ds′ (Kone ⊕f (Kb b₁ ⊗f Idf)) p alg) ≡ true
            → (C : CMB.CovMB ds′ alg) → EXM.plainE (Once.LinCore.VCode.Arm.ListMap.Cover.MapRead.h (CMB.CovMB.R C)) ≡ true
            → LAM.ListOwedW ds′ pa (borrows {Kone ⊕f (Kb b₁ ⊗f Idf)} {E} p) alg
  list-covB {ds′ = ds′} {E} {b₁} {b₂} {pa} {p} {alg} l C pl = record
    { o-run  = FMBp.orunMB (CMB.CovMB.R C)
    ; o-call = λ V iv ij fok _ n″ inv″ → LCm.list-callB (FMBp.orunMB (CMB.CovMB.R C)) fn V iv ij fok n″ inv″ }
    where
      fn : ∀ (q : (bsig (just (μt (Kone ⊕f (Kb b₁ ⊗f Idf)) ⊗t E)) One (μt (Kone ⊕f (Kb b₂ ⊗f Idf))) , kbfold {at = pa} ds′ (Kone ⊕f (Kb b₁ ⊗f Idf)) p alg) ∈ allK U)
         → LCm.ListFnRunB ds′ pa p alg (FMBp.orunMB (CMB.CovMB.R C)) (nameOf (idx q))
      fn q = FMBp.Lent.fnRunMapB OM.lit-ok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) {ds′ = ds′} {b₁} {b₂} {E} {pa} {p} {alg} (idx q) C pl
               (fMB q l C)
