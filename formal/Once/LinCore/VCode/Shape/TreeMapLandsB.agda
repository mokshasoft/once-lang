-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Shape.TreeMapLandsB — plan 0.159, the other tree walks, map B50: ★ A COVERED LENT TREE MAP'S KEY
-- OWES NOTHING, at the apex's instance (`VCode.Apex.Instance`), as `Shape.TreeMapLands` for the owned map: what
-- `Sim.Base.ListArm.ListOwedW` asks at the lent hold — the core's run (`Arm.TreeWrite.FnRunMapB.FRMB.orunTB`) and the
-- machine's call (`Sim.Step.TreeCall.TCall.tree-callB`) — from the lent map's run at its name (`FRMB.Lent.fnRunMapB`), the
-- name finding the copy's function (`Arm.TreeWrite.CoverB.CNB.block-mapB`). A lent walk key the recursion's reader does
-- not read lands by `ListArm.land-list` where the answer's layer is the tree's, the layer flat, the lent cover reads the
-- map (`CNB.covNB?`) and its copy's words are plain; elsewhere the caller's (`Shape.WalkLands.walk-lentR`).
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

module Once.LinCore.VCode.Shape.TreeMapLandsB (Mach : FrameSemantics) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax (fs-numerics Mach) using (One; Defs; LTm; Tm; LF∙; μt; Kone; _⊕f_; _⊗t_; shapeF; lentOn; borrows)
open import Once.LinCore.Image.Machine (fs-numerics Mach) bw using (Codeᴵ; _⨾_; call; Key; BSig; _⊳_; kbfold; bsig)
open import Once.LinCore.Lower (fs-numerics Mach) bw using (nameOf; idx)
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
import Once.LinCore.VCode.Arm.TreeWrite.CoverB
import Once.LinCore.VCode.Arm.TreeWrite.FnRunMapB
open import Once.LinCore.VCode.Arm.TreeWrite.SameLayer (fs-numerics Mach) using (eqF?)


module TMLB {Γ} (ds : Defs Γ) (f : LTm Γ One One) (k : ℕ) (ro : RegOps)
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
    module OM = Once.LinCore.VCode.Apex.OwedMachine.M Mach bw (univ ds f) NCTY frI PvI using (lit-ok)
    module VR = Once.LinCore.VCode.Sim.Relation.R (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst frI wordOf using (T₀)
    module BR = Once.LinCore.VCode.Sim.Base.Relation.BR (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst frI wordOf
    module LAM = Once.LinCore.VCode.Sim.Base.ListArm.LA (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst frI wordOf PvI using (ListOwedW; land-list)
    module TCm = Once.LinCore.VCode.Sim.Step.TreeCall.TCall (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst frI wordOf PvI using (TreeFnRunB; tree-callB)
    module FRMBm = Once.LinCore.VCode.Arm.TreeWrite.FnRunMapB.FRMB (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst frI wordOf PvI using (orunTB; module Lent)
    module CNBm = Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB (fs-numerics Mach) (fs-ffi Mach) bw (univ ds f) NCTY using (CovNB; block-mapB; covNB?; module CovNB)
    module LW = Once.LinCore.VCode.Compile.Lower.Lowering (fs-numerics Mach) bw (univ ds f) NCTY using (module TreeWrite)

    -- the copy's words, plain
    PlWB : ∀ {Γ′} {ds′ : Defs Γ′} {E X G} {alg : Tm Γ′ E X (μt (Kone ⊕f G))} {x} → CNBm.CovNB ds′ G alg x → Set
    PlWB {G = G} {x = x} C = all (λ w → EXM.plainE (proj₂ w)) (LW.TreeWrite.words x (wCT G) (CNBm.CovNB.p C) (CNBm.CovNB.qs C) (CNBm.CovNB.fs C)) ≡ true

    -- a covered lent tree map's name finds the copy's function, at the program `Pv` is
    fMpB : ∀ {Γ′} {ds′ : Defs Γ′} {G E} {pa : SrcPath} {p : lentOn ≡ true}
             {alg : Tm Γ′ (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E) (LF∙ (shapeF (Kone ⊕f G)) (μt (Kone ⊕f G))) (μt (Kone ⊕f G))}
             (q : (bsig (just (μt (Kone ⊕f G) ⊗t E)) One (μt (Kone ⊕f G)) , kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ∈ allK U)
         → walkOn (kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ≡ true → (C : CNBm.CovNB ds′ G alg (wsz E))
         → Machine.findFn {Mach} {ℕ} Data.Nat._≟_ ldConst frI PvI (e-fn (nameOf (idx q)))
           ≡ just (LW.TreeWrite.copyFun (wsz E) (wCT G) (CNBm.CovNB.p C) (CNBm.CovNB.qs C) (CNBm.CovNB.fs C) (idx q) (wsz E ∷ upTo (wsz E)) (CNBm.CovNB.is C , CNBm.CovNB.fr C))
    fMpB {ds′ = ds′} {G} {E} {pa} {p} {alg} q w C =
      subst (λ P → Machine.findFn {Mach} {ℕ} Data.Nat._≟_ ldConst frI P (e-fn (nameOf (idx q)))
                   ≡ just (LW.TreeWrite.copyFun (wsz E) (wCT G) (CNBm.CovNB.p C) (CNBm.CovNB.qs C) (CNBm.CovNB.fs C) (idx q) (wsz E ∷ upTo (wsz E)) (CNBm.CovNB.is C , CNBm.CovNB.fr C)))
            (sym (Once.LinCore.VCode.Apex.Instance.I.Pv-def Mach bw ds f k ro entry-frame entry-regs image))
            (trans (OF.find-prog q) (cong just (CNBm.block-mapB (idx q) {ds′ = ds′} {E} {G} {pa} {p} {alg} _ C w)))

  -- ★★ a covered lent tree map's key: its landing's obligations, proved
  tree-covB : ∀ {Γ′} {ds′ : Defs Γ′} {G E} {pa : SrcPath} {p : lentOn ≡ true}
                {alg : Tm Γ′ (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E) (LF∙ (shapeF (Kone ⊕f G)) (μt (Kone ⊕f G))) (μt (Kone ⊕f G))}
            → walkOn (kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ≡ true → (C : CNBm.CovNB ds′ G alg (wsz E)) → PlWB C
            → LAM.ListOwedW ds′ pa (borrows {Kone ⊕f G} {E} p) alg
  tree-covB {ds′ = ds′} {G} {E} {pa} {p} {alg} w C pl = record
    { o-run  = FRMBm.orunTB C tt
    ; o-call = λ V iv ij fok _ n″ inv″ → TCm.tree-callB (FRMBm.orunTB C tt) fn V iv ij fok n″ inv″ }
    where
      fn : ∀ (q : (bsig (just (μt (Kone ⊕f G) ⊗t E)) One (μt (Kone ⊕f G)) , kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ∈ allK U)
         → TCm.TreeFnRunB ds′ pa p alg (FRMBm.orunTB C tt) (nameOf (idx q))
      fn q = FRMBm.Lent.fnRunMapB OM.lit-ok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) {ds′ = ds′} {E} {G} {pa} {p} {alg} C tt (idx q) pl (fMpB q w C)

  -- ★ a lent walk key's call lands as the lent tree map's where the lent cover reads it; elsewhere `fb`, the caller's
  module _ {Γ′} {ds′ : Defs Γ′} {E Es S U′} {pa : SrcPath} {p : lentOn ≡ true} {r : Ret U′ VR.T₀} {os : Stk S} {n σ h k₀} where
    LandAtB : ∀ {F A} (alg : Tm Γ′ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A) (kc : Codeᴵ ((μt F ⊗t E) ∷ Es ∣ A ∷ S) U′)
                (es : Slots ((μt F ⊗t E) ∷ Es)) (a : MV One) → Set
    LandAtB {F} alg kc es a = BR.L.Land PvI (StepI.i-call {κ = kbfold {at = pa} ds′ F p alg} {k = kc} {r = r} {es = es} {a = a} {os = os} {n = n}) σ k₀

    map-landCB : ∀ {G} {alg : Tm Γ′ (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E) (LF∙ (shapeF (Kone ⊕f G)) (μt (Kone ⊕f G))) (μt (Kone ⊕f G))} {kc es a}
               → walkOn (kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ≡ true
               → InvI (es ∥ a ∷ˢ os) r n h → In.CIn U (call (kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ⨾ kc)
               → BR.BaseR (call (kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ⨾ kc) r (es ∥ a ∷ˢ os) n σ k₀
               → LandAtB alg kc es a → Maybe (CNBm.CovNB ds′ G alg (wsz E)) → LandAtB alg kc es a
    map-landCB {G} w inv Ci b fb (just C) = byP (all (λ w′ → EXM.plainE (proj₂ w′)) (LW.TreeWrite.words (wsz E) (wCT G) (CNBm.CovNB.p C) (CNBm.CovNB.qs C) (CNBm.CovNB.fs C))) refl
      where
        byP : ∀ x → all (λ w′ → EXM.plainE (proj₂ w′)) (LW.TreeWrite.words (wsz E) (wCT G) (CNBm.CovNB.p C) (CNBm.CovNB.qs C) (CNBm.CovNB.fs C)) ≡ x → LandAtB _ _ _ _
        byP true  pl = LAM.land-list (tree-covB w C pl) StepI.i-call inv Ci b
        byP false _  = fb
    map-landCB w inv Ci b fb nothing = fb

    map-landFB : ∀ {G} {alg : Tm Γ′ (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E) (LF∙ (shapeF (Kone ⊕f G)) (μt (Kone ⊕f G))) (μt (Kone ⊕f G))} {kc es a}
               → walkOn (kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ≡ true
               → InvI (es ∥ a ∷ˢ os) r n h → In.CIn U (call (kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ⨾ kc)
               → BR.BaseR (call (kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ⨾ kc) r (es ∥ a ∷ˢ os) n σ k₀
               → LandAtB alg kc es a → ∀ x → flatL G ≡ x → ∀ c → (1 <ᵇ length (kidsOf G 0)) ≡ c → LandAtB alg kc es a
    map-landFB {G} {alg} w inv Ci b fb true fl true kd = map-landCB w inv Ci b fb (CNBm.covNB? ds′ G alg (wsz E) (flat-of G fl) kd)
    {-# CATCHALL #-}
    map-landFB w inv Ci b fb x fl c kd = fb

    map-landEB : ∀ {G G′} {alg : Tm Γ′ (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E) (LF∙ (shapeF (Kone ⊕f G)) (μt (Kone ⊕f G′))) (μt (Kone ⊕f G′))} {kc es a}
               → walkOn (kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ≡ true
               → InvI (es ∥ a ∷ˢ os) r n h → In.CIn U (call (kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ⨾ kc)
               → BR.BaseR (call (kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ⨾ kc) r (es ∥ a ∷ˢ os) n σ k₀
               → LandAtB alg kc es a → Maybe (G ≡ G′) → LandAtB alg kc es a
    map-landEB {G} w inv Ci b fb (just refl) = map-landFB w inv Ci b fb (flatL G) refl (1 <ᵇ length (kidsOf G 0)) refl
    map-landEB w inv Ci b fb nothing = fb

    map-landB : ∀ {F A} {alg : Tm Γ′ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A} {kc es a}
              → walkOn (kbfold {at = pa} ds′ F p alg) ≡ true
              → InvI (es ∥ a ∷ˢ os) r n h → In.CIn U (call (kbfold {at = pa} ds′ F p alg) ⨾ kc)
              → BR.BaseR (call (kbfold {at = pa} ds′ F p alg) ⨾ kc) r (es ∥ a ∷ˢ os) n σ k₀
              → LandAtB alg kc es a → LandAtB alg kc es a
    map-landB {F = Kone ⊕f G} {A = μt (Kone ⊕f G′)} w inv Ci b fb = map-landEB w inv Ci b fb (eqF? G G′)
    {-# CATCHALL #-}
    map-landB w inv Ci b fb = fb
