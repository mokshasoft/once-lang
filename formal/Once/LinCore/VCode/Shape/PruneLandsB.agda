-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Shape.PruneLandsB — plan 0.159, the other tree walks, lent prune L7: ★ A COVERED LENT PRUNE'S KEY
-- OWES NOTHING, at the apex's instance (`VCode.Apex.Instance`), as `Shape.TreeMapLandsB` for the lent map: what
-- `Sim.Base.ListArm.ListOwedW` asks at the lent hold — the core's run (`Arm.TreeWrite.FnRunPruneB.FRPB.orunTP`) and the
-- machine's call (`Sim.Step.TreeCall.TCall.tree-callB`) — from the lent prune's run at its name (`FRPB.Lent.fnRunPruneB`),
-- the name finding the prune's function (`Arm.TreeWrite.CoverPrune.CP.block-pruneB`). Where the answer's layer is the
-- tree's, the layer flat, the prune's cover reads it lent (`CP.covP? … false`), its copy's words and its test plain and its
-- children in place (`src` the identity on the child fields, decided here: no arm's lent prune moves them); elsewhere the
-- caller's (`Shape.WalkLands.walk-lentR`, after the lent map's).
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

module Once.LinCore.VCode.Shape.PruneLandsB (Mach : FrameSemantics) (bw : Base → ℕ) where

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
import Once.LinCore.VCode.Arm.TreeWrite.CoverPrune
import Once.LinCore.VCode.Arm.TreeWrite.FnRunPruneB
import Data.List.Relation.Unary.All
open import Once.LinCore.VCode.Arm.TreeWrite.SameLayer (fs-numerics Mach) using (eqF?)


module PLB {Γ} (ds : Defs Γ) (f : LTm Γ One One) (k : ℕ) (ro : RegOps)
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
    module OF = Once.LinCore.VCode.Sim.Owed.Function.F (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst frI wordOf
    module EXM = Once.LinCore.VCode.Arm.Recursion.Expr.EX (fs-numerics Mach) (fs-ffi Mach) bw {Mach} (univ ds f) NCTY wordOf ldConst frI PvI
    module OM = Once.LinCore.VCode.Apex.OwedMachine.M Mach bw (univ ds f) NCTY frI PvI
    module VR = Once.LinCore.VCode.Sim.Relation.R (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst frI wordOf
    module BR = Once.LinCore.VCode.Sim.Base.Relation.BR (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst frI wordOf
    module LAM = Once.LinCore.VCode.Sim.Base.ListArm.LA (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst frI wordOf PvI
    module TCm = Once.LinCore.VCode.Sim.Step.TreeCall.TCall (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst frI wordOf PvI
    module FRPBm = Once.LinCore.VCode.Arm.TreeWrite.FnRunPruneB.FRPB (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst frI wordOf PvI
    module CPm = Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.CP (fs-numerics Mach) (fs-ffi Mach) bw (univ ds f) NCTY
    module LW = Once.LinCore.VCode.Compile.Lower.Lowering (fs-numerics Mach) bw (univ ds f) NCTY

    -- the copy's words plain, the test plain, the children in place
    PlB : ∀ {Γ′} {ds′ : Defs Γ′} {E X G} {alg : Tm Γ′ E X (μt (Kone ⊕f G))} {x} → CPm.CovP ds′ G alg x false → Set
    PlB {G = G} {x = x} C = all (λ w → EXM.plainE (proj₂ w)) (LW.TreeWrite.words x (wCT G) (CPm.CovP.p C) (CPm.CovP.qs C) (CPm.CovP.fs C)) ≡ true

    Sid : ∀ {Γ′} {ds′ : Defs Γ′} {E X G} {alg : Tm Γ′ E X (μt (Kone ⊕f G))} {x} → CPm.CovP ds′ G alg x false → Set
    Sid {G = G} {x = x} C = ∀ {k} → k ∈ kidsOf G 0 → LW.TreeWrite.src x (wCT G) (CPm.CovP.p C) (CPm.CovP.qs C) (CPm.CovP.fs C) k ≡ k

    sid? : ∀ {Γ′} {ds′ : Defs Γ′} {E X G} {alg : Tm Γ′ E X (μt (Kone ⊕f G))} {x} (C : CPm.CovP ds′ G alg x false) → Maybe (Sid C)
    sid? {G = G} {x = x} C = by (Data.List.Relation.Unary.All.all? (λ k → LW.TreeWrite.src x (wCT G) (CPm.CovP.p C) (CPm.CovP.qs C) (CPm.CovP.fs C) k Data.Nat.≟ k) (kidsOf G 0))
      where
        by : Dec (Data.List.Relation.Unary.All.All (λ k → LW.TreeWrite.src x (wCT G) (CPm.CovP.p C) (CPm.CovP.qs C) (CPm.CovP.fs C) k ≡ k) (kidsOf G 0)) → Maybe (Sid C)
        by (yes a) = just (λ m → Data.List.Relation.Unary.All.lookup a m)
        by (no _)  = nothing

    -- a covered lent prune's name finds its function, at the program `Pv` is
    fPrB : ∀ {Γ′} {ds′ : Defs Γ′} {G E} {pa : SrcPath} {p : lentOn ≡ true}
             {alg : Tm Γ′ (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E) (LF∙ (shapeF (Kone ⊕f G)) (μt (Kone ⊕f G))) (μt (Kone ⊕f G))}
             (q : (bsig (just (μt (Kone ⊕f G) ⊗t E)) One (μt (Kone ⊕f G)) , kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ∈ allK U)
         → walkOn (kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ≡ true → (C : CPm.CovP ds′ G alg (wsz E) false)
         → Machine.findFn {Mach} {ℕ} Data.Nat._≟_ ldConst frI PvI (e-fn (nameOf (idx q)))
           ≡ just (LW.TreeWrite.PruneB.pruneBFun (wsz E) (wCT G) (CPm.CovP.p C) (CPm.CovP.qs C) (CPm.CovP.fs C) (CPm.CovP.t C) (CPm.CovP.inr C)
                     (idx q) (wsz E ∷ upTo (wsz E)) (CPm.CovP.rs C) (CPm.CovP.rg C) (CPm.CovP.ts C) (CPm.CovP.g C) (CPm.CovP.is C , CPm.CovP.fr C))
    fPrB {ds′ = ds′} {G} {E} {pa} {p} {alg} q w C =
      subst (λ P → Machine.findFn {Mach} {ℕ} Data.Nat._≟_ ldConst frI P (e-fn (nameOf (idx q)))
                   ≡ just (LW.TreeWrite.PruneB.pruneBFun (wsz E) (wCT G) (CPm.CovP.p C) (CPm.CovP.qs C) (CPm.CovP.fs C) (CPm.CovP.t C) (CPm.CovP.inr C)
                             (idx q) (wsz E ∷ upTo (wsz E)) (CPm.CovP.rs C) (CPm.CovP.rg C) (CPm.CovP.ts C) (CPm.CovP.g C) (CPm.CovP.is C , CPm.CovP.fr C)))
            (sym (Once.LinCore.VCode.Apex.Instance.I.Pv-def Mach bw ds f k ro entry-frame entry-regs image))
            (trans (OF.find-prog q) (cong just (CPm.block-pruneB (idx q) {ds′ = ds′} {E} {G} {pa} {p} {alg} _ C w)))

  -- ★★ a covered lent prune's key: its landing's obligations, proved
  prune-covB : ∀ {Γ′} {ds′ : Defs Γ′} {G E} {pa : SrcPath} {p : lentOn ≡ true}
                 {alg : Tm Γ′ (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E) (LF∙ (shapeF (Kone ⊕f G)) (μt (Kone ⊕f G))) (μt (Kone ⊕f G))}
             → walkOn (kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ≡ true → (C : CPm.CovP ds′ G alg (wsz E) false) → PlB C
             → EXM.plainE (CPm.CovP.t C) ≡ true → Sid C
             → LAM.ListOwedW ds′ pa (borrows {Kone ⊕f G} {E} p) alg
  prune-covB {ds′ = ds′} {G} {E} {pa} {p} {alg} w C pl tpl sid = record
    { o-run  = FRPBm.orunTP C tt
    ; o-call = λ V iv ij fok _ n″ inv″ → TCm.tree-callB (FRPBm.orunTP C tt) fn V iv ij fok n″ inv″ }
    where
      fn : ∀ (q : (bsig (just (μt (Kone ⊕f G) ⊗t E)) One (μt (Kone ⊕f G)) , kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ∈ allK U)
         → TCm.TreeFnRunB ds′ pa p alg (FRPBm.orunTP C tt) (nameOf (idx q))
      fn q = FRPBm.Lent.fnRunPruneB OM.lit-ok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) {ds′ = ds′} {E} {G} {pa} {p} {alg} C tt (idx q) pl tpl sid (fPrB q w C)

  -- ★ a lent walk key's call lands as the lent prune's where its cover reads it; elsewhere `fb`, the caller's
  module _ {Γ′} {ds′ : Defs Γ′} {E Es S U′} {pa : SrcPath} {p : lentOn ≡ true} {r : Ret U′ VR.T₀} {os : Stk S} {n σ h k₀} where
    LandAtB : ∀ {F A} (alg : Tm Γ′ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A) (kc : Codeᴵ ((μt F ⊗t E) ∷ Es ∣ A ∷ S) U′)
                (es : Slots ((μt F ⊗t E) ∷ Es)) (a : MV One) → Set
    LandAtB {F} alg kc es a = BR.L.Land PvI (StepI.i-call {κ = kbfold {at = pa} ds′ F p alg} {k = kc} {r = r} {es = es} {a = a} {os = os} {n = n}) σ k₀

    prune-landCB : ∀ {G} {alg : Tm Γ′ (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E) (LF∙ (shapeF (Kone ⊕f G)) (μt (Kone ⊕f G))) (μt (Kone ⊕f G))} {kc es a}
                 → walkOn (kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ≡ true
                 → InvI (es ∥ a ∷ˢ os) r n h → In.CIn U (call (kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ⨾ kc)
                 → BR.BaseR (call (kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ⨾ kc) r (es ∥ a ∷ˢ os) n σ k₀
                 → LandAtB alg kc es a → Maybe (CPm.CovP ds′ G alg (wsz E) false) → LandAtB alg kc es a
    prune-landCB {G} w inv Ci b fb (just C) =
      byP (all (λ w′ → EXM.plainE (proj₂ w′)) (LW.TreeWrite.words (wsz E) (wCT G) (CPm.CovP.p C) (CPm.CovP.qs C) (CPm.CovP.fs C))) refl
          (EXM.plainE (CPm.CovP.t C)) refl (sid? C)
      where
        byP : ∀ x → all (λ w′ → EXM.plainE (proj₂ w′)) (LW.TreeWrite.words (wsz E) (wCT G) (CPm.CovP.p C) (CPm.CovP.qs C) (CPm.CovP.fs C)) ≡ x
            → ∀ y → EXM.plainE (CPm.CovP.t C) ≡ y → Maybe (Sid C) → LandAtB _ _ _ _
        byP true pl true pt (just sid) = LAM.land-list (prune-covB w C pl pt sid) StepI.i-call inv Ci b
        {-# CATCHALL #-}
        byP x pl y pt s = fb
    prune-landCB w inv Ci b fb nothing = fb

    prune-landFB : ∀ {G} {alg : Tm Γ′ (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E) (LF∙ (shapeF (Kone ⊕f G)) (μt (Kone ⊕f G))) (μt (Kone ⊕f G))} {kc es a}
                 → walkOn (kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ≡ true
                 → InvI (es ∥ a ∷ˢ os) r n h → In.CIn U (call (kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ⨾ kc)
                 → BR.BaseR (call (kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ⨾ kc) r (es ∥ a ∷ˢ os) n σ k₀
                 → LandAtB alg kc es a → ∀ x → flatL G ≡ x → ∀ c → (1 <ᵇ length (kidsOf G 0)) ≡ c → LandAtB alg kc es a
    prune-landFB {G} {alg} w inv Ci b fb true fl true kd = prune-landCB w inv Ci b fb (CPm.covP? ds′ G alg (wsz E) false (flat-of G fl) kd)
    {-# CATCHALL #-}
    prune-landFB w inv Ci b fb x fl c kd = fb

    prune-landEB : ∀ {G G′} {alg : Tm Γ′ (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E) (LF∙ (shapeF (Kone ⊕f G)) (μt (Kone ⊕f G′))) (μt (Kone ⊕f G′))} {kc es a}
                 → walkOn (kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ≡ true
                 → InvI (es ∥ a ∷ˢ os) r n h → In.CIn U (call (kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ⨾ kc)
                 → BR.BaseR (call (kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ⨾ kc) r (es ∥ a ∷ˢ os) n σ k₀
                 → LandAtB alg kc es a → Maybe (G ≡ G′) → LandAtB alg kc es a
    prune-landEB {G} w inv Ci b fb (just refl) = prune-landFB w inv Ci b fb (flatL G) refl (1 <ᵇ length (kidsOf G 0)) refl
    prune-landEB w inv Ci b fb nothing = fb

    -- ★★ A COVERED LENT PRUNE'S CALL LANDS (else `fb`)
    prune-landB : ∀ {F A} {alg : Tm Γ′ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A} {kc es a}
                → walkOn (kbfold {at = pa} ds′ F p alg) ≡ true
                → InvI (es ∥ a ∷ˢ os) r n h → In.CIn U (call (kbfold {at = pa} ds′ F p alg) ⨾ kc)
                → BR.BaseR (call (kbfold {at = pa} ds′ F p alg) ⨾ kc) r (es ∥ a ∷ˢ os) n σ k₀
                → LandAtB alg kc es a → LandAtB alg kc es a
    prune-landB {F = Kone ⊕f G} {A = μt (Kone ⊕f G′)} w inv Ci b fb = prune-landEB w inv Ci b fb (eqF? G G′)
    {-# CATCHALL #-}
    prune-landB w inv Ci b fb = fb
