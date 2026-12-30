-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson
------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Walk.Cover — plan 0.159 arm 3 (foldl) B: ★★ WHAT AN ACCUMULATOR SITE OWES, PROVED WHERE THE
-- KEY IS A COVERED LIST WALK (`Sim.Base.AccSite.SiteOwed`, at the cover `Arm.Walk.CoverFacts.CovK`): the core's run
-- (`Arm.Walk.FnRun.orunF`), the machine's call (`Sim.Step.WalkSite.walk-call`, over `walkFnRun`), no cell answered.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ)
import Data.Nat
open import Data.List using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
import Data.List.Membership.DecPropositional
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_; is-just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Bool.Base using (Bool; true; false)
import Data.Bool.Properties
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit; int)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr)
open import Once.CCC.Label using (e-fn)

module Once.LinCore.VCode.Arm.Walk.Cover (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; Tm; LF∙; μt; Bt; Fn; many; owns; borrows; lentOn; shapeF; _⊗t_; Kone; _⊕f_; Kb; _⊗f_; Idf)
open import Once.LinCore.CoreOpt.Recognise.MonoidInversion fmt using (LIST)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Image.Machine fmt bw using (Key; kfold; kbfold; bsig)
open import Once.LinCore.Image.Universe fmt bw using (AKey; allK; univ; module ProgramW)
open import Once.LinCore.Core.Values fmt bw using (MV; mbase; wsz)
open import Once.LinCore.Events.Semantics fmt ans bw using (cnt)
open import Once.LinCore.Image.Configurations fmt bw using (see)
open import Once.LinCore.VCode.Arm.Walk.Step fmt ans bw using (WalkOut; module WalkOut)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VIns; module Machine)
open import Once.LinCore.Lower fmt bw using (nameA; idx)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.VCode.Arm.Walk.Read fmt using (ListRead; module ListRead; listRead?)
import Once.LinCore.VCode.Arm.Walk.FnRun
import Once.LinCore.VCode.Arm.Walk.FnRunRev
import Once.LinCore.VCode.Arm.Walk.FnRunRevB
import Once.LinCore.VCode.Arm.Walk.FnRunFlatB
import Once.LinCore.VCode.Arm.Walk.FnRunFlat
import Once.LinCore.VCode.Arm.Recursion.Cells
import Once.LinCore.VCode.Arm.Walk.CoverTree
import Once.LinCore.VCode.Arm.Walk.CoverRev
import Once.LinCore.VCode.Sim.Step.WalkSiteL
import Once.LinCore.VCode.Arm.Walk.CoverFacts
import Once.LinCore.VCode.Arm.Recursion.Expr
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Sim.Step.WalkSite
import Once.LinCore.VCode.Sim.Step.CallPoint
import Once.LinCore.VCode.Sim.Base.AccSite

open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (f-id; f-b; f-pair)
module CV {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
          (Pv : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Lowering U ncty using (accFn₀; accNamed; svCE; readsF)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (findFn)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (LitOK)
  open Once.LinCore.VCode.Arm.Recursion.Expr.EX fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (plainE; OpC)
  open Once.LinCore.VCode.Arm.Walk.FnRun.FN fmt ans bw {FS} ds f ldConst fr wordOf Pv using (orunF; orunB; module Owned; module Lent)
  open Once.LinCore.VCode.Arm.Walk.CoverFacts.CF fmt ans bw {FS} U ncty ldConst using (CovO; module CovO; CovK; cov-f; cov-b; cov-r; cov-rb; cov-t; cov-tb)
  open Once.LinCore.VCode.Sim.Step.WalkSite.WS fmt ans bw {FS} ds f ldConst fr wordOf Pv using (walk-call; walk-callB)
  open Once.LinCore.VCode.Sim.Step.WalkSiteL.WSL fmt ans bw {FS} ds f ldConst fr wordOf Pv using (walk-callL; walk-callG; walk-callBL)
  open Once.LinCore.VCode.Arm.Walk.FnRunRevB.FB fmt ans bw {FS} ds f ldConst fr wordOf Pv using (orunRB)
  open Once.LinCore.VCode.Arm.Walk.FnRunRev.FR fmt ans bw {FS} ds f ldConst fr wordOf Pv using (orunR)
  open Once.LinCore.VCode.Arm.Walk.CoverRev.CR fmt bw U ncty using (CovR; module CovR)
  open Once.LinCore.VCode.Arm.Walk.CoverTree.CT fmt bw U ncty using (CovT; module CovT)
  open Once.LinCore.VCode.Arm.Walk.FnRunFlatB.FT fmt ans bw {FS} ds f ldConst fr wordOf Pv using (orunTB)
  open Once.LinCore.VCode.Arm.Walk.FnRunFlat.FO fmt ans bw {FS} ds f ldConst fr wordOf Pv using (orunT)
  open Once.LinCore.VCode.Arm.Recursion.Cells.TC fmt ans bw {FS} U ncty wordOf ldConst fr Pv (f-pair f-id (f-pair (f-b {int}) f-id)) using (tids; tids-cnt; tcells-of; wC)
  open Once.LinCore.VCode.Sim.Step.CallPoint.SC fmt ans bw {FS} ds f ldConst fr wordOf using (ow-int)
  open Once.LinCore.VCode.Sim.Base.AccSite.SA fmt ans bw {FS} ds f ldConst fr wordOf Pv using (SiteOwed; call-kept)

  ------------------------------------------------------------------------
  -- ★★ what a covered key owes, proved
  ------------------------------------------------------------------------

  module Owe (lok : LitOK) (oV : OpC)
             (fPa : ∀ {σ} {κ : Key σ} (p : (σ , κ) ∈ allK U) {g} → accFn₀ κ ≡ just g
                  → findFn Pv (e-fn (nameA (idx p))) ≡ just (accNamed (idx p) g)) where
    open Owned lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) fPa using (walkFnRun)
    open Lent lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) fPa using (walkFnRunB)
    open Once.LinCore.VCode.Arm.Walk.FnRunRev.FR.Owned fmt ans bw {FS} ds f ldConst fr wordOf Pv fPa using (walkFnRunR)
    open Once.LinCore.VCode.Arm.Walk.FnRunRevB.FB.Lent fmt ans bw {FS} ds f ldConst fr wordOf Pv fPa using (walkFnRunRB)
    open Once.LinCore.VCode.Arm.Walk.FnRunFlatB.FT.Lent fmt ans bw {FS} ds f ldConst fr wordOf Pv fPa using (walkFnRunTB)
    open Once.LinCore.VCode.Arm.Walk.FnRunFlat.FO.Owned fmt ans bw {FS} ds f ldConst fr wordOf Pv fPa using (walkFnRunT)

    -- an `Int` holds no cell
    c0i : ∀ (w : MV (Bt int)) i → cnt w i ≡ 0
    c0i (mbase x) i = refl

    siteOwed : ∀ {Γ′} {ds′ : Defs Γ′} {F E g B R} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ F (Fn many g B R)) (Fn many g B R)}
             → (bsig (just E) (μt F) (Fn many g B R) , kfold {at = pa} ds′ F alg) ∈ allK U
             → is-just (accFn₀ (kfold {at = pa} ds′ F alg)) ≡ true
             → CovK (kfold {at = pa} ds′ F alg) → SiteOwed ds′ pa owns alg
    siteOwed {alg = alg} p ej (cov-f C) = record
      { o-run  = orunF (CovO.R C)
      ; o-call = λ {es = es} {v = v} {a = a} {n = n} V inv inj _ _ kin → call-kept V inv inj (c0i (WalkOut.w (orunF (CovO.R C) (see es) v a n)))
                   (walk-call ow-int (orunF (CovO.R C)) (λ p′ → walkFnRun p′ C) ej V inv inj kin) }
    siteOwed {alg = alg} p ej (cov-r C) = record
      { o-run  = orunR (CovR.R C)
      ; o-call = λ V inv inj fok _ kin → walk-callL (orunR (CovR.R C)) (λ p′ → walkFnRunR p′ C) ej V inv inj fok kin }

    siteOwed {alg = alg} p ej (cov-t C) = record
      { o-run  = orunT (CovT.R C)
      ; o-call = λ V inv inj fok _ kin → walk-callG wC tids tcells-of tids-cnt (orunT (CovT.R C)) (λ p′ → walkFnRunT p′ C) ej V inv inj fok kin }

    siteOwedB : ∀ {Γ′} {ds′ : Defs Γ′} {F E g B R} {pa : SrcPath} {p : lentOn ≡ true}
                  {alg : Tm Γ′ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) (Fn many g B R)) (Fn many g B R)}
              → (bsig (just (μt F ⊗t E)) One (Fn many g B R) , kbfold {at = pa} ds′ F p alg) ∈ allK U
              → is-just (accFn₀ (kbfold {at = pa} ds′ F p alg)) ≡ true
              → CovK (kbfold {at = pa} ds′ F p alg) → SiteOwed ds′ pa (borrows p) alg
    siteOwedB {alg = alg} q ej (cov-b C) = record
      { o-run  = orunB (CovO.R C)
      ; o-call = λ {es = es} {v = v} {a = a} {n = n} V inv inj _ _ kin → call-kept V inv inj (c0i (WalkOut.w (orunB (CovO.R C) (see es) v a n)))
                   (walk-callB ow-int (orunB (CovO.R C)) (λ q′ → walkFnRunB q′ C) ej V inv inj kin) }
    siteOwedB {alg = alg} q ej (cov-rb C) = record
      { o-run  = orunRB (CovR.R C)
      ; o-call = λ V inv inj fok _ kin → walk-callBL (orunRB (CovR.R C)) (λ q′ → walkFnRunRB q′ C) ej V inv inj fok kin }
    siteOwedB {alg = alg} q ej (cov-tb C) = record
      { o-run  = orunTB (CovT.R C)
      ; o-call = λ V inv inj fok _ kin → walk-callBL (orunTB (CovT.R C)) (λ q′ → walkFnRunTB q′ C) ej V inv inj fok kin }
