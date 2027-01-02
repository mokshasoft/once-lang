-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Shape.WalkLands — plan 0.159, the other tree walks W6: ★ A TREE WALK'S CALL LANDS AS THE TREE
-- RECURSION'S, at the apex's instance (`VCode.Apex.Instance`). A walk's key (`Compile.Lower.walkOn`) whose algebra the
-- recursion's reader reads (`Recognise.Recursion.recursion?`) at an `Int` answer lands by `Sim.Base.Recursion.land-rec`:
-- its answer words (`Arm.Recursion.Words.width-cnt`), the core's run R3's (`CoreRun.rec-run`, `runB-at`), the machine's
-- call R4a's (`Call.rec-call`, `CallB.rec-callB`) over the walk function's run at its name (`walk-fn-owed`,
-- `walk-fn-owedB`, owed until the walk's loop is proved). A walk the reader does not read lands as the owned tree map's
-- where the cover reads it (`Shape.TreeMapLands.TML.map-land`), else as the owned prune's where the prune's cover reads it
-- (`Shape.PruneLands.PL.prune-land`), a lent one as the lent tree map's where the lent cover
-- reads it (`Shape.TreeMapLandsB.TMLB.map-landB`), else as the lent prune's where the prune's cover reads it lent
-- (`Shape.PruneLandsB.PLB.prune-landB`). Elsewhere the caller's `owed` (`Shape.OwedArmLands`'s
-- `arm-lands-owed`). (Its own module: `Shape.OwedArmLands` is past the module time cap.)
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
open import Once.LinCore.Core.FlatTypes using (Base; int)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi)
open import Once.CCC.Machine.SMCore using (Registers; AbstractTrace; RegOps)
open import Once.SourcePath using (SrcPath)

module Once.LinCore.VCode.Shape.WalkLands (Mach : FrameSemantics) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax (fs-numerics Mach) using (One; Defs; LTm; Tm; LF∙; μt; borrows; _⊗t_; shapeF; lentOn; Bt; Kone; _⊕f_)
open import Once.LinCore.Image.Machine (fs-numerics Mach) bw using (Codeᴵ; _⨾_; call; Key; BSig; _⊳_; kbody1; kbodyω; kfold; kbfold; kobs; kcopy; kfree; ktr1; ktrω; ktro; ktrc; ktrf; bsig)
open import Once.LinCore.Lower (fs-numerics Mach) bw using (nameOf; idx)
open BSig using (top; dom; cod)
open import Once.LinCore.Image.Run (fs-numerics Mach) (fs-ffi Mach) bw using (Ret; StepI)
open import Once.LinCore.Image.Configurations (fs-numerics Mach) bw using (_∣_; _∥_; Slots; Stk; _∷ˢ_; see)
open import Once.LinCore.Image.HoldsImage (fs-numerics Mach) (fs-ffi Mach) bw using (InvI; module InvI)
open import Once.LinCore.VCode.Compile.Lower (fs-numerics Mach) bw using (walkOn)
open import Once.LinCore.VCode.Sim.Base.WhichCall (fs-numerics Mach) (fs-ffi Mach) bw using (ArmKey; walk-key; NonRec)
open import Once.LinCore.VCode.Arm.Recursion.Words (fs-numerics Mach) (fs-ffi Mach) bw using (width-cnt; recursion-width)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun (fs-numerics Mach) (fs-ffi Mach) bw using (atB; rec-inv; RecInv; rinv; layered; w-bt; Flat)
open import Once.LinCore.VCode.Arm.TreeWalk.CoreRun (fs-numerics Mach) (fs-ffi Mach) bw using (walk-run; walk-runB)
open import Once.LinCore.CoreOpt.Normalise (fs-numerics Mach) using (SV; normal; envOf; sv-inl; sv-inr; sv-unit)
open import Once.LinCore.CoreOpt.Recognise.Tree (fs-numerics Mach) using (layIn; kidsOf)
open import Once.LinCore.CoreOpt.Recognise.Recursion (fs-numerics Mach) using (Recursion; recursion?)
open import Once.LinCore.Image.Pointwise (fs-numerics Mach) (fs-ffi Mach) bw using (pw-see)
open import Once.LinCore.Image.Worded (fs-numerics Mach) (fs-ffi Mach) bw using (wordAt)
open import Once.LinCore.VCode.Arm.Recursion.Worded (fs-numerics Mach) (fs-ffi Mach) bw using (Worded)
open import Once.LinCore.Image.Universe (fs-numerics Mach) bw using (module Program; module In; allK; univ; module ProgramW)
open import Once.LinCore.Core.Values (fs-numerics Mach) bw using (MV; wsz)
open import Once.LinCore.Events.Semantics (fs-numerics Mach) (fs-ffi Mach) bw using (cnt)
open import Once.LinCore.Machine.Literals Mach bw using (ldConst; wordOf)
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Base.Relation
import Once.LinCore.VCode.Sim.Base.Recursion
import Once.LinCore.VCode.Arm.Recursion.Call
import Once.LinCore.VCode.Arm.Recursion.CallB
import Once.LinCore.VCode.Apex.Instance
import Once.LinCore.VCode.Apex.OwedMachine
import Once.LinCore.VCode.Arm.Recursion.Expr
import Once.LinCore.VCode.Sim.Owed.Function
import Once.LinCore.VCode.Arm.TreeWalk.CoverSum
import Once.LinCore.VCode.Arm.TreeWalk.FnRunLent
import Once.LinCore.VCode.Arm.TreeWalk.FnRunOwn
import Once.LinCore.VCode.Arm.TreeWalk.BlockWalk
import Once.LinCore.VCode.Shape.TreeMapLands
import Once.LinCore.VCode.Shape.PruneLands
import Once.LinCore.VCode.Shape.TreeMapLandsB
import Once.LinCore.VCode.Shape.PruneLandsB
import Once.LinCore.VCode.Shape.ArmOwed
import Once.LinCore.VCode.Compile.Lower
import Data.Nat
open import Once.LinCore.VCode.Syntax (fs-numerics Mach) using (module Machine)
open import Once.LinCore.VCode.Arm.TreeWalk.CoverSum (fs-numerics Mach) (fs-ffi Mach) bw using (wCT)
open import Once.LinCore.CoreOpt.Rewrite (fs-numerics Mach) using (isAdd)
open import Data.Bool.ListAction using (all)
open import Once.CCC.Label using (e-fn)

module WL {Γ} (ds : Defs Γ) (f : LTm Γ One One) (k : ℕ) (ro : RegOps)
          (entry-frame : FrameSemantics.Frame Mach) (entry-regs : Registers Mach) (image : AbstractTrace)
          -- the world's contract at a returning op (`Shape.OwedArmLands.Lands`'s `oV`)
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
    module CSm = Once.LinCore.VCode.Arm.TreeWalk.CoverSum.CS (fs-numerics Mach) (fs-ffi Mach) bw (univ ds f) NCTY using (CovT; block-walkB; covT?; sumF; module CovT)
    module FRLm = Once.LinCore.VCode.Arm.TreeWalk.FnRunLent.FRL (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst frI wordOf PvI using (module Lent)
    module FROm = Once.LinCore.VCode.Arm.TreeWalk.FnRunOwn.FRO (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst frI wordOf PvI using (module Own)
    module TMLm = Once.LinCore.VCode.Shape.TreeMapLands.TML Mach bw ds f k ro entry-frame entry-regs image (λ {s} {x} {y₀} → oV {s} {x} {y₀}) using (map-land)
    module PLm = Once.LinCore.VCode.Shape.PruneLands.PL Mach bw ds f k ro entry-frame entry-regs image (λ {s} {x} {y₀} → oV {s} {x} {y₀}) using (prune-land)
    module TMLBm = Once.LinCore.VCode.Shape.TreeMapLandsB.TMLB Mach bw ds f k ro entry-frame entry-regs image (λ {s} {x} {y₀} → oV {s} {x} {y₀}) using (map-landB)
    module PLBm = Once.LinCore.VCode.Shape.PruneLandsB.PLB Mach bw ds f k ro entry-frame entry-regs image (λ {s} {x} {y₀} → oV {s} {x} {y₀}) using (prune-landB)
    module BWm = Once.LinCore.VCode.Arm.TreeWalk.BlockWalk.BW (fs-numerics Mach) (fs-ffi Mach) bw (univ ds f) NCTY using (block-walk)
    module VR = Once.LinCore.VCode.Sim.Relation.R (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst (Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image) wordOf
    module BR = Once.LinCore.VCode.Sim.Base.Relation.BR (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst (Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image) wordOf
    module RC = Once.LinCore.VCode.Arm.Recursion.Call.RC (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst (Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image) wordOf (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image)
    module RCB = Once.LinCore.VCode.Arm.Recursion.CallB.RCB (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst (Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image) wordOf (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image)
    open Once.LinCore.VCode.Sim.Base.Recursion.SR (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst (Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image) wordOf (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image) using (land-rec)

    -- a tree a configuration holds is worded (`Shape.OwedArmLands`'s `worded-of`)
    worded-of : ∀ {Es S U′ A} {es : Slots Es} {v : MV A} {os : Stk S} {r : Ret U′ VR.T₀} {n h}
              → InvI (es ∥ v ∷ˢ os) r n h → Worded v
    worded-of inv = proj₁ (proj₂ (proj₁ (InvI.i-wd inv)))

  -- what lands a walk the recursion's reader does not read: the caller's (`Shape.ArmOwed`)
  module Lands (arm-lands-owed : Once.LinCore.VCode.Shape.ArmOwed.AO.Owed Mach bw ds f k ro entry-frame entry-regs image) where
    -- ★★ (W6) the walk function's run at its name, at the walk's core run (`Call.FnRunAt`, `CallB.FnRunBAt` at
    -- `TreeWalk.CoreRun.walk-run`, `walk-runB`): owed until the walk's loop is proved
    postulate
      walk-fn-owed : ∀ {Γ′} {ds′ : Defs Γ′} {G E} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (Bt int)) (Bt int)}
                       (w : walkOn (kfold {at = pa} ds′ (Kone ⊕f G) alg) ≡ true) (fG : Flat G) (kids : (1 <ᵇ length (kidsOf G 0)) ≡ true) {z c : SV}
                       (nilS : normal ds′ alg (envOf E) (sv-inl sv-unit) ≡ just z)
                       (nodeT : normal ds′ alg (envOf E) (sv-inr (proj₁ (layIn G 0))) ≡ just c)
                   → (q : (bsig (just E) (μt (Kone ⊕f G)) (Bt int) , kfold {at = pa} ds′ (Kone ⊕f G) alg) ∈ allK U)
                   → RC.FnRunAt ds′ fG pa alg (walk-run ds′ pa alg fG kids nilS nodeT) (nameOf (idx q))
      walk-fn-owedB : ∀ {Γ′} {ds′ : Defs Γ′} {G E} {pa : SrcPath} {p : lentOn ≡ true}
                        {alg : Tm Γ′ (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E) (LF∙ (shapeF (Kone ⊕f G)) (Bt int)) (Bt int)}
                        (w : walkOn (kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ≡ true) (fG : Flat G) {z c : SV}
                        (nilS : normal ds′ alg (envOf (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E)) (sv-inl sv-unit) ≡ just z)
                        (nodeT : normal ds′ alg (envOf (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E)) (sv-inr (proj₁ (layIn G 0))) ≡ just c)
                    → (q : (bsig (just (μt (Kone ⊕f G) ⊗t E)) One (Bt int) , kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ∈ allK U)
                    → RCB.FnRunBAt ds′ fG pa {p} alg (walk-runB ds′ pa {p} alg fG nilS nodeT) (nameOf (idx q))

    -- ★ (W7) a covered owned tree sum's name finds its function (`Arm.TreeWalk.BlockWalk.BW.block-walk`)
    fW : ∀ {Γ′} {ds′ : Defs Γ′} {G E} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (Bt int)) (Bt int)}
           (q : (bsig (just E) (μt (Kone ⊕f G)) (Bt int) , kfold {at = pa} ds′ (Kone ⊕f G) alg) ∈ allK U)
       → walkOn (kfold {at = pa} ds′ (Kone ⊕f G) alg) ≡ true → (C : CSm.CovT ds′ G alg (wsz E) true)
       → Machine.findFn {Mach} {ℕ} Data.Nat._≟_ ldConst frI PvI (e-fn (nameOf (idx q)))
         ≡ just (CSm.sumF true (wsz E) (wCT G) (CSm.CovT.p C) (CSm.CovT.qs C) (CSm.CovT.s C) (idx q) (upTo (wsz E) ++ wsz E ∷ []) (CSm.CovT.tc C) (CSm.CovT.fr′ C))
    fW {ds′ = ds′} {G} {E} {pa} {alg} q w C =
      subst (λ P → Machine.findFn {Mach} {ℕ} Data.Nat._≟_ ldConst frI P (e-fn (nameOf (idx q)))
                   ≡ just (CSm.sumF true (wsz E) (wCT G) (CSm.CovT.p C) (CSm.CovT.qs C) (CSm.CovT.s C) (idx q) (upTo (wsz E) ++ wsz E ∷ []) (CSm.CovT.tc C) (CSm.CovT.fr′ C)))
            (sym (Once.LinCore.VCode.Apex.Instance.I.Pv-def Mach bw ds f k ro entry-frame entry-regs image))
            (trans (OF.find-prog q) (cong just (BWm.block-walk (idx q) {ds′ = ds′} {E} {G} {pa} {alg} _ C w)))

    -- ★★ (W7) an owned walk's function's run at its name: where the cover reads the tree sum (`CoverSum.CS.covT?`, its
    -- op an add, its terms plain, its first child's offset off the link word), the tree sum's
    -- (`Arm.TreeWalk.FnRunOwn.FRO.Own.fnRunO`); elsewhere owed
    walk-fn : ∀ {Γ′} {ds′ : Defs Γ′} {G E} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (Bt int)) (Bt int)}
                (w : walkOn (kfold {at = pa} ds′ (Kone ⊕f G) alg) ≡ true) (fG : Flat G) (kids : (1 <ᵇ length (kidsOf G 0)) ≡ true) {z c : SV}
                (nilS : normal ds′ alg (envOf E) (sv-inl sv-unit) ≡ just z)
                (nodeT : normal ds′ alg (envOf E) (sv-inr (proj₁ (layIn G 0))) ≡ just c)
            → (q : (bsig (just E) (μt (Kone ⊕f G)) (Bt int) , kfold {at = pa} ds′ (Kone ⊕f G) alg) ∈ allK U)
            → RC.FnRunAt ds′ fG pa alg (walk-run ds′ pa alg fG kids nilS nodeT) (nameOf (idx q))
    walk-fn {ds′ = ds′} {G} {E} {pa} {alg} w fG kids nilS nodeT q = pick (CSm.covT? ds′ G alg (wsz E) true fG kids)
      where
        off : CSm.CovT ds′ G alg (wsz E) true → Set
        off C = Once.LinCore.VCode.Compile.Lower.Lowering.cellOff (fs-numerics Mach) bw (univ ds f) NCTY (wCT G) (CSm.CovT.p C) ≡ suc (CSm.CovT.p C)
        pick3 : (C : CSm.CovT ds′ G alg (wsz E) true) → isAdd (CSm.CovT.s C) ≡ true → all EXM.plainE (CSm.CovT.es C) ≡ true → Dec (off C)
              → RC.FnRunAt ds′ fG pa alg (walk-run ds′ pa alg fG kids nilS nodeT) (nameOf (idx q))
        pick3 C ea eb (yes oq) =
          FROm.Own.fnRunO OM.lit-ok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) {ds′ = ds′} {G} {E} {pa} {alg} fG kids nilS nodeT C ea eb oq (idx q) (fW q w C)
        pick3 C ea eb (no _) = walk-fn-owed w fG kids nilS nodeT q
        pick2 : (C : CSm.CovT ds′ G alg (wsz E) true) → ∀ a → isAdd (CSm.CovT.s C) ≡ a → ∀ b → all EXM.plainE (CSm.CovT.es C) ≡ b
              → RC.FnRunAt ds′ fG pa alg (walk-run ds′ pa alg fG kids nilS nodeT) (nameOf (idx q))
        pick2 C true ea true eb =
          pick3 C ea eb (Once.LinCore.VCode.Compile.Lower.Lowering.cellOff (fs-numerics Mach) bw (univ ds f) NCTY (wCT G) (CSm.CovT.p C) Data.Nat.≟ suc (CSm.CovT.p C))
        {-# CATCHALL #-}
        pick2 C a ea b eb = walk-fn-owed w fG kids nilS nodeT q
        pick : Maybe (CSm.CovT ds′ G alg (wsz E) true) → RC.FnRunAt ds′ fG pa alg (walk-run ds′ pa alg fG kids nilS nodeT) (nameOf (idx q))
        pick (just C) = pick2 C (isAdd (CSm.CovT.s C)) refl (all EXM.plainE (CSm.CovT.es C)) refl
        pick nothing  = walk-fn-owed w fG kids nilS nodeT q

    -- ★ (W6) a covered lent tree sum's name finds its function, at the program `Pv` is (`Sim.Owed.Function.F.find-prog`
    -- at `Arm.TreeWalk.CoverSum.CS.block-walkB`, moved along the opaque `Pv-def`)
    fWB : ∀ {Γ′} {ds′ : Defs Γ′} {G E} {pa : SrcPath} {p : lentOn ≡ true}
            {alg : Tm Γ′ (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E) (LF∙ (shapeF (Kone ⊕f G)) (Bt int)) (Bt int)}
            (q : (bsig (just (μt (Kone ⊕f G) ⊗t E)) One (Bt int) , kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ∈ allK U)
        → walkOn (kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ≡ true → (C : CSm.CovT ds′ G alg (wsz E) false)
        → Machine.findFn {Mach} {ℕ} Data.Nat._≟_ ldConst frI PvI (e-fn (nameOf (idx q)))
          ≡ just (CSm.sumF false (wsz E) (wCT G) (CSm.CovT.p C) (CSm.CovT.qs C) (CSm.CovT.s C) (idx q) (wsz E ∷ upTo (wsz E)) (CSm.CovT.tc C) (CSm.CovT.fr′ C))
    fWB {ds′ = ds′} {G} {E} {pa} {p} {alg} q w C =
      subst (λ P → Machine.findFn {Mach} {ℕ} Data.Nat._≟_ ldConst frI P (e-fn (nameOf (idx q)))
                   ≡ just (CSm.sumF false (wsz E) (wCT G) (CSm.CovT.p C) (CSm.CovT.qs C) (CSm.CovT.s C) (idx q) (wsz E ∷ upTo (wsz E)) (CSm.CovT.tc C) (CSm.CovT.fr′ C)))
            (sym (Once.LinCore.VCode.Apex.Instance.I.Pv-def Mach bw ds f k ro entry-frame entry-regs image))
            (trans (OF.find-prog q) (cong just (CSm.block-walkB (idx q) {ds′ = ds′} {E} {G} {pa} {p} {alg} _ C w)))

    -- ★★ (W6) a lent walk's function's run at its name: where the cover reads the tree sum (`CoverSum.CS.covT?`, its op
    -- an add, its terms plain), the tree sum's (`Arm.TreeWalk.FnRunLent.FRL.Lent.fnRunL`); elsewhere owed
    walk-fnB : ∀ {Γ′} {ds′ : Defs Γ′} {G E} {pa : SrcPath} {p : lentOn ≡ true}
                 {alg : Tm Γ′ (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E) (LF∙ (shapeF (Kone ⊕f G)) (Bt int)) (Bt int)}
                 (w : walkOn (kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ≡ true) (fG : Flat G) (kids : (1 <ᵇ length (kidsOf G 0)) ≡ true) {z c : SV}
                 (nilS : normal ds′ alg (envOf (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E)) (sv-inl sv-unit) ≡ just z)
                 (nodeT : normal ds′ alg (envOf (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E)) (sv-inr (proj₁ (layIn G 0))) ≡ just c)
             → (q : (bsig (just (μt (Kone ⊕f G) ⊗t E)) One (Bt int) , kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ∈ allK U)
             → RCB.FnRunBAt ds′ fG pa {p} alg (walk-runB ds′ pa {p} alg fG nilS nodeT) (nameOf (idx q))
    walk-fnB {ds′ = ds′} {G} {E} {pa} {p} {alg} w fG kids nilS nodeT q = pick (CSm.covT? ds′ G alg (wsz E) false fG kids)
      where
        pick2 : (C : CSm.CovT ds′ G alg (wsz E) false) → ∀ a → isAdd (CSm.CovT.s C) ≡ a → ∀ b → all EXM.plainE (CSm.CovT.es C) ≡ b
              → RCB.FnRunBAt ds′ fG pa {p} alg (walk-runB ds′ pa {p} alg fG nilS nodeT) (nameOf (idx q))
        pick2 C true ea true eb =
          FRLm.Lent.fnRunL OM.lit-ok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) {ds′ = ds′} {G} {E} {pa} {p} {alg} fG nilS nodeT C ea eb (idx q) (fWB q w C)
        {-# CATCHALL #-}
        pick2 C a ea b eb = walk-fn-owedB w fG nilS nodeT q
        pick : Maybe (CSm.CovT ds′ G alg (wsz E) false) → RCB.FnRunBAt ds′ fG pa {p} alg (walk-runB ds′ pa {p} alg fG nilS nodeT) (nameOf (idx q))
        pick (just C) = pick2 C (isAdd (CSm.CovT.s C)) refl (all EXM.plainE (CSm.CovT.es C)) refl
        pick nothing  = walk-fn-owedB w fG nilS nodeT q

    -- a fold the recogniser read as a recursion: its answer holds no cell
    walk-words : ∀ {Γ′} {ds′ : Defs Γ′} {F E X A} {alg : Tm Γ′ E X A} {rc : Recursion} → recursion? ds′ F alg ≡ just rc
               → ∀ (w : MV A) i → cnt w i ≡ 0
    walk-words {ds′ = ds′} {F = F} {A = A} {alg = alg} er = width-cnt A (proj₂ (recursion-width ds′ F alg er))

    -- ★ an owned walk at the reader's node form: `land-rec` over the walk's run and call
    walk-ownM : ∀ {Γ′} {ds′ : Defs Γ′} {G E Es S U′} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (Bt int)) (Bt int)}
                  {kc : Codeᴵ (E ∷ Es ∣ Bt int ∷ S) U′} {r : Ret U′ VR.T₀}
                  {es : Slots (E ∷ Es)} {v : MV (μt (Kone ⊕f G))} {os : Stk S} {n σ h k₀} {z : SV}
              → walkOn (kfold {at = pa} ds′ (Kone ⊕f G) alg) ≡ true → (∀ (w : MV (Bt int)) i → cnt w i ≡ 0)
              → (fG : Flat G) (kids : (1 <ᵇ length (kidsOf G 0)) ≡ true) → normal ds′ alg (envOf E) (sv-inl sv-unit) ≡ just z
              → ∀ m → normal ds′ alg (envOf E) (sv-inr (proj₁ (layIn G 0))) ≡ m
              → InvI (es ∥ v ∷ˢ os) r n h → In.CIn U (call (kfold {at = pa} ds′ (Kone ⊕f G) alg) ⨾ kc)
              → BR.BaseR (call (kfold {at = pa} ds′ (Kone ⊕f G) alg) ⨾ kc) r (es ∥ v ∷ˢ os) n σ k₀
              → BR.L.Land (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image) (StepI.i-call {κ = kfold {at = pa} ds′ (Kone ⊕f G) alg} {k = kc} {r = r} {es = es} {a = v} {os = os} {n = n}) σ k₀
    walk-ownM {ds′ = ds′} {pa = pa} {alg = alg} {es = es} {v = v} {n = n} w wd fG kids nilS (just c) nodeT inv C b =
      land-rec StepI.i-call inv C b wd (walk-run ds′ pa alg fG kids nilS nodeT (see es) v n)
               (λ V iv ij → RC.rec-callAt fG (walk-run ds′ pa alg fG kids nilS nodeT) (walk-fn w fG kids nilS nodeT) V iv ij (worded-of inv))
    walk-ownM w wd fG kids nilS nothing nodeT inv C b = arm-lands-owed (walk-key w) tt inv C b

    walk-own : ∀ {Γ′} {ds′ : Defs Γ′} {F E Es S U′ A} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ F A) A}
                 {kc : Codeᴵ (E ∷ Es ∣ A ∷ S) U′} {r : Ret U′ VR.T₀}
                 {es : Slots (E ∷ Es)} {v : MV (μt F)} {os : Stk S} {n σ h k₀}
             → walkOn (kfold {at = pa} ds′ F alg) ≡ true → (∀ (w : MV A) i → cnt w i ≡ 0) → RecInv ds′ F alg
             → InvI (es ∥ v ∷ˢ os) r n h → In.CIn U (call (kfold {at = pa} ds′ F alg) ⨾ kc)
             → BR.BaseR (call (kfold {at = pa} ds′ F alg) ⨾ kc) r (es ∥ v ∷ˢ os) n σ k₀
             → BR.L.Land (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image) (StepI.i-call {κ = kfold {at = pa} ds′ F alg} {k = kc} {r = r} {es = es} {a = v} {os = os} {n = n}) σ k₀
    walk-own {ds′ = ds′} {E = E} {alg = alg} w wd (rinv {G} (layered fG kids) (w-bt {int}) nilS nodeS) inv C b =
      walk-ownM w wd fG kids nilS (normal ds′ alg (envOf E) (sv-inr (proj₁ (layIn G 0)))) refl inv C b
    {-# CATCHALL #-}
    walk-own w wd I inv C b = arm-lands-owed (walk-key w) tt inv C b

    walk-ownR : ∀ {Γ′} {ds′ : Defs Γ′} {F E Es S U′ A} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ F A) A}
                  {kc : Codeᴵ (E ∷ Es ∣ A ∷ S) U′} {r : Ret U′ VR.T₀}
                  {es : Slots (E ∷ Es)} {v : MV (μt F)} {os : Stk S} {n σ h k₀}
              → walkOn (kfold {at = pa} ds′ F alg) ≡ true → ∀ m → recursion? ds′ F alg ≡ m
              → InvI (es ∥ v ∷ˢ os) r n h → In.CIn U (call (kfold {at = pa} ds′ F alg) ⨾ kc)
              → BR.BaseR (call (kfold {at = pa} ds′ F alg) ⨾ kc) r (es ∥ v ∷ˢ os) n σ k₀
              → BR.L.Land (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image) (StepI.i-call {κ = kfold {at = pa} ds′ F alg} {k = kc} {r = r} {es = es} {a = v} {os = os} {n = n}) σ k₀
    walk-ownR {ds′ = ds′} {F = F} {alg = alg} w (just rc) er inv C b = walk-own w (walk-words {ds′ = ds′} {F = F} {alg = alg} er) (rec-inv ds′ F alg er) inv C b
    walk-ownR w nothing er inv C b = TMLm.map-land w inv C b (PLm.prune-land w inv C b (arm-lands-owed (walk-key w) tt inv C b))

    -- ★ a lent walk at the reader's node form: `land-rec` over the walk's lent run and call
    walk-lentM : ∀ {Γ′} {ds′ : Defs Γ′} {G E Es S U′} {pa : SrcPath} {p : lentOn ≡ true}
                   {alg : Tm Γ′ (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E) (LF∙ (shapeF (Kone ⊕f G)) (Bt int)) (Bt int)}
                   {kc : Codeᴵ ((μt (Kone ⊕f G) ⊗t E) ∷ Es ∣ Bt int ∷ S) U′} {r : Ret U′ VR.T₀}
                   {es : Slots ((μt (Kone ⊕f G) ⊗t E) ∷ Es)} {a : MV One} {os : Stk S} {n σ h k₀} {z : SV}
               → walkOn (kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ≡ true → (∀ (w : MV (Bt int)) i → cnt w i ≡ 0)
               → (fG : Flat G) (kids : (1 <ᵇ length (kidsOf G 0)) ≡ true) → normal ds′ alg (envOf (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E)) (sv-inl sv-unit) ≡ just z
               → ∀ m → normal ds′ alg (envOf (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E)) (sv-inr (proj₁ (layIn G 0))) ≡ m
               → InvI (es ∥ a ∷ˢ os) r n h → In.CIn U (call (kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ⨾ kc)
               → BR.BaseR (call (kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ⨾ kc) r (es ∥ a ∷ˢ os) n σ k₀
               → BR.L.Land (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image) (StepI.i-call {κ = kbfold {at = pa} ds′ (Kone ⊕f G) p alg} {k = kc} {r = r} {es = es} {a = a} {os = os} {n = n}) σ k₀
    walk-lentM {ds′ = ds′} {pa = pa} {p = p} {alg = alg} {es = es} {a = a} {n = n} w wd fG kids nilS (just c) nodeT inv C b =
      land-rec {w = borrows p} StepI.i-call inv C b wd (atB (walk-runB ds′ pa {p} alg fG nilS nodeT) (see es) a n)
               (λ V iv ij → RCB.rec-callBAt fG (walk-runB ds′ pa {p} alg fG nilS nodeT) (walk-fnB w fG kids nilS nodeT) V
                              (pw-see wordAt es (proj₁ (proj₁ (InvI.i-wd inv)))))
    walk-lentM w wd fG kids nilS nothing nodeT inv C b = arm-lands-owed (walk-key w) tt inv C b

    walk-lent : ∀ {Γ′} {ds′ : Defs Γ′} {F E Es S U′ A} {pa : SrcPath} {p : lentOn ≡ true}
                  {alg : Tm Γ′ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A}
                  {kc : Codeᴵ ((μt F ⊗t E) ∷ Es ∣ A ∷ S) U′} {r : Ret U′ VR.T₀}
                  {es : Slots ((μt F ⊗t E) ∷ Es)} {a : MV One} {os : Stk S} {n σ h k₀}
              → walkOn (kbfold {at = pa} ds′ F p alg) ≡ true → (∀ (w : MV A) i → cnt w i ≡ 0) → RecInv ds′ F alg
              → InvI (es ∥ a ∷ˢ os) r n h → In.CIn U (call (kbfold {at = pa} ds′ F p alg) ⨾ kc)
              → BR.BaseR (call (kbfold {at = pa} ds′ F p alg) ⨾ kc) r (es ∥ a ∷ˢ os) n σ k₀
              → BR.L.Land (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image) (StepI.i-call {κ = kbfold {at = pa} ds′ F p alg} {k = kc} {r = r} {es = es} {a = a} {os = os} {n = n}) σ k₀
    walk-lent {ds′ = ds′} {E = E} {alg = alg} w wd (rinv {G} (layered fG kids) (w-bt {int}) nilS nodeS) inv C b =
      walk-lentM w wd fG kids nilS (normal ds′ alg (envOf (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E)) (sv-inr (proj₁ (layIn G 0)))) refl inv C b
    {-# CATCHALL #-}
    walk-lent w wd I inv C b = arm-lands-owed (walk-key w) tt inv C b

    walk-lentR : ∀ {Γ′} {ds′ : Defs Γ′} {F E Es S U′ A} {pa : SrcPath} {p : lentOn ≡ true}
                   {alg : Tm Γ′ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A}
                   {kc : Codeᴵ ((μt F ⊗t E) ∷ Es ∣ A ∷ S) U′} {r : Ret U′ VR.T₀}
                   {es : Slots ((μt F ⊗t E) ∷ Es)} {a : MV One} {os : Stk S} {n σ h k₀}
               → walkOn (kbfold {at = pa} ds′ F p alg) ≡ true → ∀ m → recursion? ds′ F alg ≡ m
               → InvI (es ∥ a ∷ˢ os) r n h → In.CIn U (call (kbfold {at = pa} ds′ F p alg) ⨾ kc)
               → BR.BaseR (call (kbfold {at = pa} ds′ F p alg) ⨾ kc) r (es ∥ a ∷ˢ os) n σ k₀
               → BR.L.Land (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image) (StepI.i-call {κ = kbfold {at = pa} ds′ F p alg} {k = kc} {r = r} {es = es} {a = a} {os = os} {n = n}) σ k₀
    walk-lentR {ds′ = ds′} {F = F} {alg = alg} w (just rc) er inv C b = walk-lent w (walk-words {ds′ = ds′} {F = F} {alg = alg} er) (rec-inv ds′ F alg er) inv C b
    walk-lentR w nothing er inv C b = TMLBm.map-landB w inv C b (PLBm.prune-landB w inv C b (arm-lands-owed (walk-key w) tt inv C b))

    -- a tree walk's call: owned or lent, as above; no other key is taken
    walk-lands : ∀ {σ′ : BSig} {Es S U′} {κ : Key σ′} {kc : Codeᴵ (top σ′ ⊳ Es ∣ cod σ′ ∷ S) U′} {r : Ret U′ VR.T₀}
                   {es : Slots (top σ′ ⊳ Es)} {a : MV (dom σ′)} {os : Stk S} {n σ h k₀}
               → walkOn κ ≡ true → InvI (es ∥ a ∷ˢ os) r n h → In.CIn U (call κ ⨾ kc) → BR.BaseR (call κ ⨾ kc) r (es ∥ a ∷ˢ os) n σ k₀
               → BR.L.Land (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image) (StepI.i-call {κ = κ} {k = kc} {r = r} {es = es} {a = a} {os = os} {n = n}) σ k₀
    walk-lands {κ = kfold {at = pa} ds′ F alg} w inv C b = walk-ownR w (recursion? ds′ F alg) refl inv C b
    walk-lands {κ = kbfold {at = pa} ds′ F p alg} w inv C b = walk-lentR w (recursion? ds′ F alg) refl inv C b
    walk-lands {κ = kbody1 _ _ _} () inv C b
    walk-lands {κ = kbodyω _ _ _} () inv C b
    walk-lands {κ = kobs _ _ _}   () inv C b
    walk-lands {κ = kcopy _}      () inv C b
    walk-lands {κ = kfree _}      () inv C b
    walk-lands {κ = ktr1 _ _ _}   () inv C b
    walk-lands {κ = ktrω _ _ _}   () inv C b
    walk-lands {κ = ktro _ _ _}   () inv C b
    walk-lands {κ = ktrc _ _}     () inv C b
    walk-lands {κ = ktrf _ _}     () inv C b
