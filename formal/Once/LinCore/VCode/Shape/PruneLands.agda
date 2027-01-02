-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Shape.PruneLands — plan 0.159, the other tree walks, prune B P1c: ★ A COVERED OWNED PRUNE'S KEY
-- OWES NOTHING BUT ITS RUN, at the apex's instance (`VCode.Apex.Instance`): what `Sim.Base.ListArm.ListOwed` asks — the
-- core's run (`Arm.TreeWrite.FnRunPrune.FRP.orunP`, the map's) and the machine's call
-- (`Sim.Step.TreeCall.TCall.tree-callO`) — from the prune's run at its name (`FRP.PruneFnRun`, this module's parameter
-- until the loop's proof), the name finding the prune's function (`Arm.TreeWrite.CoverPrune.CP.block-prune`). A walk
-- key lands so where the answer's layer is the tree's, the layer flat, the cover reads a prune (`CP.covP?`) and its
-- writes and test are plain; elsewhere `fb`, the caller's. (As `Shape.TreeMapLands` for the map.)
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; _<ᵇ_; suc)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Bool.Base using (true; false)
open import Data.Unit.Base using (tt)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.List.Base using ([]; _∷_; _++_; length; upTo)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.LinCore.Core.FlatTypes using (Base)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi)
open import Once.CCC.Machine.SMCore using (Registers; AbstractTrace; RegOps)
open import Once.SourcePath using (SrcPath)

module Once.LinCore.VCode.Shape.PruneLands (Mach : FrameSemantics) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax (fs-numerics Mach) using (One; Defs; LTm; Tm; LF∙; μt; Kone; _⊕f_)
open import Once.LinCore.Image.Machine (fs-numerics Mach) bw using (Codeᴵ; _⨾_; call; Key; BSig; _⊳_; kbody1; kbodyω; kfold; kbfold; kobs; kcopy; kfree; ktr1; ktrω; ktro; ktrc; ktrf; bsig)
open import Once.LinCore.Lower (fs-numerics Mach) bw using (nameOf; idx)
open BSig using (top; dom; cod)
open import Once.LinCore.Image.Run (fs-numerics Mach) (fs-ffi Mach) bw using (Ret; StepI)
open import Once.LinCore.Image.Configurations (fs-numerics Mach) bw using (_∣_; _∥_; Slots; Stk; _∷ˢ_; see)
open import Once.LinCore.Image.HoldsImage (fs-numerics Mach) (fs-ffi Mach) bw using (InvI; module InvI)
open import Once.LinCore.VCode.Compile.Lower (fs-numerics Mach) bw using (walkOn)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun (fs-numerics Mach) (fs-ffi Mach) bw using (Flat; flat-of)
open import Once.LinCore.CoreOpt.Recognise.Tree (fs-numerics Mach) using (layIn; kidsOf; flatL)
open import Once.LinCore.Image.Universe (fs-numerics Mach) bw using (module Program; module In; allK; univ; module ProgramW)
open import Once.LinCore.Core.Values (fs-numerics Mach) bw using (MV; wsz)
open import Once.LinCore.Machine.Literals Mach bw using (ldConst; wordOf)
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Base.Relation
import Once.LinCore.VCode.Apex.Instance
import Once.LinCore.VCode.Apex.OwedMachine
import Once.LinCore.VCode.Arm.Recursion.Expr
import Once.LinCore.VCode.Sim.Owed.Function
import Once.LinCore.VCode.Compile.Lower
import Data.Nat
open import Once.LinCore.VCode.Syntax (fs-numerics Mach) using (module Machine)
open import Once.LinCore.VCode.Arm.TreeWalk.CoverSum (fs-numerics Mach) (fs-ffi Mach) bw using (wCT)
open import Data.Bool.ListAction using (all)
open import Once.CCC.Label using (e-fn)

import Once.LinCore.VCode.Sim.Base.ListArm
import Once.LinCore.VCode.Sim.Step.TreeCall
import Once.LinCore.VCode.Arm.TreeWrite.CoverPrune
import Once.LinCore.VCode.Arm.TreeWrite.FnRunPrune
import Once.LinCore.VCode.Arm.TreeWrite.FnPrune
open import Once.LinCore.VCode.Arm.TreeWrite.SameLayer (fs-numerics Mach) using (eqF?)


module PL {Γ} (ds : Defs Γ) (f : LTm Γ One One) (k : ℕ) (ro : RegOps)
           (entry-frame : FrameSemantics.Frame Mach) (entry-regs : Registers Mach) (image : AbstractTrace)
           (oV : Once.LinCore.VCode.Arm.Recursion.Expr.EX.OpC (fs-numerics Mach) (fs-ffi Mach) bw {Mach} (univ ds f)
                   (ProgramW.ncty ds f (univ ds f) refl) wordOf ldConst
                   (Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image)
                   (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image)) where
  private
    U = Program.U ds f
    NCTY = ProgramW.ncty ds f (univ ds f) refl
    frI = Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image
    PvI = Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image
    module OF = Once.LinCore.VCode.Sim.Owed.Function.F (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst frI wordOf using (find-prog)
    module EXM = Once.LinCore.VCode.Arm.Recursion.Expr.EX (fs-numerics Mach) (fs-ffi Mach) bw {Mach} (univ ds f) NCTY wordOf ldConst frI PvI using (plainE)
    module VR = Once.LinCore.VCode.Sim.Relation.R (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst frI wordOf using (T₀)
    module BR = Once.LinCore.VCode.Sim.Base.Relation.BR (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst frI wordOf
    module LAM = Once.LinCore.VCode.Sim.Base.ListArm.LA (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst frI wordOf PvI using (ListOwed; land-list)
    module TCm = Once.LinCore.VCode.Sim.Step.TreeCall.TCall (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst frI wordOf PvI using (TreeFnRun; tree-callO)
    module FRPm = Once.LinCore.VCode.Arm.TreeWrite.FnRunPrune.FRP (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst frI wordOf PvI using (PlP; orunP)
    module FPrm = Once.LinCore.VCode.Arm.TreeWrite.FnPrune.FPr (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst frI wordOf PvI using (module Owned)
    module OM = Once.LinCore.VCode.Apex.OwedMachine.M Mach bw (univ ds f) NCTY frI PvI using (lit-ok)
    module CPm = Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.CP (fs-numerics Mach) (fs-ffi Mach) bw (univ ds f) NCTY using (CovP; block-prune; covP?; module CovP)
    module LW = Once.LinCore.VCode.Compile.Lower.Lowering (fs-numerics Mach) bw (univ ds f) NCTY using (cellOff; module TreeWrite)

    -- a covered prune's name finds its function, at the program `Pv` is (moved along the opaque `Pv-def`)
    fPr : ∀ {Γ′} {ds′ : Defs Γ′} {G E} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G))) (μt (Kone ⊕f G))}
            (q : (bsig (just E) (μt (Kone ⊕f G)) (μt (Kone ⊕f G)) , kfold {at = pa} ds′ (Kone ⊕f G) alg) ∈ allK U)
        → walkOn (kfold {at = pa} ds′ (Kone ⊕f G) alg) ≡ true → (C : CPm.CovP ds′ G alg (wsz E) true)
        → Machine.findFn {Mach} {ℕ} Data.Nat._≟_ ldConst frI PvI (e-fn (nameOf (idx q)))
          ≡ just (LW.TreeWrite.Prune.pruneFun (wsz E) (wCT G) (CPm.CovP.p C) (CPm.CovP.qs C) (CPm.CovP.fs C) (CPm.CovP.t C) (CPm.CovP.inr C)
                    (idx q) (upTo (wsz E) ++ wsz E ∷ []) (CPm.CovP.rs C) (CPm.CovP.rg C) (CPm.CovP.ts C) (CPm.CovP.g C) (CPm.CovP.is C , CPm.CovP.fr C))
    fPr {ds′ = ds′} {G} {E} {pa} {alg} q w C =
      subst (λ P → Machine.findFn {Mach} {ℕ} Data.Nat._≟_ ldConst frI P (e-fn (nameOf (idx q)))
                   ≡ just (LW.TreeWrite.Prune.pruneFun (wsz E) (wCT G) (CPm.CovP.p C) (CPm.CovP.qs C) (CPm.CovP.fs C) (CPm.CovP.t C) (CPm.CovP.inr C)
                             (idx q) (upTo (wsz E) ++ wsz E ∷ []) (CPm.CovP.rs C) (CPm.CovP.rg C) (CPm.CovP.ts C) (CPm.CovP.g C) (CPm.CovP.is C , CPm.CovP.fr C)))
            (sym (Once.LinCore.VCode.Apex.Instance.I.Pv-def Mach bw ds f k ro entry-frame entry-regs image))
            (trans (OF.find-prog q) (cong just (CPm.block-prune (idx q) {ds′ = ds′} {E} {G} {pa} {alg} _ C w)))

  -- ★★ a covered prune's key: its landing's obligations, from its run
  prune-cov : ∀ {Γ′} {ds′ : Defs Γ′} {G E} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G))) (μt (Kone ⊕f G))}
            → walkOn (kfold {at = pa} ds′ (Kone ⊕f G) alg) ≡ true → (C : CPm.CovP ds′ G alg (wsz E) true) → FRPm.PlP C
            → LW.cellOff (wCT G) (CPm.CovP.p C) ≡ suc (CPm.CovP.p C)
            → LAM.ListOwed ds′ pa alg
  prune-cov {ds′ = ds′} {G} {E} {pa} {alg} w C pl offP = record
    { o-run  = FRPm.orunP C tt
    ; o-call = λ V iv ij _ wv n″ inv″ → TCm.tree-callO (CPm.CovP.fG C) (FRPm.orunP C tt) fn V iv ij wv n″ inv″ }
    where
      fn : ∀ (q : (bsig (just E) (μt (Kone ⊕f G)) (μt (Kone ⊕f G)) , kfold {at = pa} ds′ (Kone ⊕f G) alg) ∈ allK U)
         → TCm.TreeFnRun ds′ (CPm.CovP.fG C) pa alg (FRPm.orunP C tt) (nameOf (idx q))
      fn q = FPrm.Owned.fnRunPrune OM.lit-ok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) {ds′ = ds′} {E} {G} {pa} {alg} C tt (idx q) pl offP (fPr q w C)

  -- ★ a walk key's call lands as the prune's where the cover reads it; elsewhere `fb`, the caller's
  module _ {Γ′} {ds′ : Defs Γ′} {E Es S U′} {pa : SrcPath} {r : Ret U′ VR.T₀} {os : Stk S} {n σ h k₀} where
    LandAt : ∀ {F A} (alg : Tm Γ′ E (LF∙ F A) A) (kc : Codeᴵ (E ∷ Es ∣ A ∷ S) U′) (es : Slots (E ∷ Es)) (v : MV (μt F)) → Set
    LandAt {F} alg kc es v = BR.L.Land PvI (StepI.i-call {κ = kfold {at = pa} ds′ F alg} {k = kc} {r = r} {es = es} {a = v} {os = os} {n = n}) σ k₀

    prune-landC : ∀ {G} {alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G))) (μt (Kone ⊕f G))} {kc es v}
                → walkOn (kfold {at = pa} ds′ (Kone ⊕f G) alg) ≡ true
                → InvI (es ∥ v ∷ˢ os) r n h → In.CIn U (call (kfold {at = pa} ds′ (Kone ⊕f G) alg) ⨾ kc)
                → BR.BaseR (call (kfold {at = pa} ds′ (Kone ⊕f G) alg) ⨾ kc) r (es ∥ v ∷ˢ os) n σ k₀
                → LandAt alg kc es v → Maybe (CPm.CovP ds′ G alg (wsz E) true) → LandAt alg kc es v
    prune-landC {G} w inv Ci b fb (just C) =
      byP (all (λ w′ → EXM.plainE (proj₂ w′)) (LW.TreeWrite.changed (wsz E) (wCT G) (CPm.CovP.p C) (CPm.CovP.qs C) (CPm.CovP.fs C))) refl
          (EXM.plainE (CPm.CovP.t C)) refl
      where
        byO : FRPm.PlP C → Dec (LW.cellOff (wCT G) (CPm.CovP.p C) ≡ suc (CPm.CovP.p C)) → LandAt _ _ _ _
        byO pl (yes offP) = LAM.land-list (prune-cov w C pl offP) StepI.i-call inv Ci b
        byO pl (no _)     = fb
        byP : ∀ x → all (λ w′ → EXM.plainE (proj₂ w′)) (LW.TreeWrite.changed (wsz E) (wCT G) (CPm.CovP.p C) (CPm.CovP.qs C) (CPm.CovP.fs C)) ≡ x
            → ∀ y → EXM.plainE (CPm.CovP.t C) ≡ y → LandAt _ _ _ _
        byP true  pl true pt = byO (pl , pt) (Data.Nat._≟_ (LW.cellOff (wCT G) (CPm.CovP.p C)) (suc (CPm.CovP.p C)))
        {-# CATCHALL #-}
        byP x pl y pt = fb
    prune-landC w inv Ci b fb nothing = fb

    prune-landF : ∀ {G} {alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G))) (μt (Kone ⊕f G))} {kc es v}
                → walkOn (kfold {at = pa} ds′ (Kone ⊕f G) alg) ≡ true
                → InvI (es ∥ v ∷ˢ os) r n h → In.CIn U (call (kfold {at = pa} ds′ (Kone ⊕f G) alg) ⨾ kc)
                → BR.BaseR (call (kfold {at = pa} ds′ (Kone ⊕f G) alg) ⨾ kc) r (es ∥ v ∷ˢ os) n σ k₀
                → LandAt alg kc es v → ∀ a → flatL G ≡ a → ∀ c → (1 <ᵇ length (kidsOf G 0)) ≡ c → LandAt alg kc es v
    prune-landF {G} {alg} w inv Ci b fb true fl true kd = prune-landC w inv Ci b fb (CPm.covP? ds′ G alg (wsz E) true (flat-of G fl) kd)
    {-# CATCHALL #-}
    prune-landF w inv Ci b fb a fl c kd = fb

    prune-landE : ∀ {G G′} {alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G′))) (μt (Kone ⊕f G′))} {kc es v}
                → walkOn (kfold {at = pa} ds′ (Kone ⊕f G) alg) ≡ true
                → InvI (es ∥ v ∷ˢ os) r n h → In.CIn U (call (kfold {at = pa} ds′ (Kone ⊕f G) alg) ⨾ kc)
                → BR.BaseR (call (kfold {at = pa} ds′ (Kone ⊕f G) alg) ⨾ kc) r (es ∥ v ∷ˢ os) n σ k₀
                → LandAt alg kc es v → Maybe (G ≡ G′) → LandAt alg kc es v
    prune-landE {G} w inv Ci b fb (just refl) = prune-landF w inv Ci b fb (flatL G) refl (1 <ᵇ length (kidsOf G 0)) refl
    prune-landE w inv Ci b fb nothing = fb

    -- ★★ A COVERED OWNED PRUNE'S CALL LANDS (else `fb`)
    prune-land : ∀ {F A} {alg : Tm Γ′ E (LF∙ F A) A} {kc es v}
               → walkOn (kfold {at = pa} ds′ F alg) ≡ true
               → InvI (es ∥ v ∷ˢ os) r n h → In.CIn U (call (kfold {at = pa} ds′ F alg) ⨾ kc)
               → BR.BaseR (call (kfold {at = pa} ds′ F alg) ⨾ kc) r (es ∥ v ∷ˢ os) n σ k₀
               → LandAt alg kc es v → LandAt alg kc es v
    prune-land {F = Kone ⊕f G} {A = μt (Kone ⊕f G′)} w inv Ci b fb = prune-landE w inv Ci b fb (eqF? G G′)
    {-# CATCHALL #-}
    prune-land w inv Ci b fb = fb
