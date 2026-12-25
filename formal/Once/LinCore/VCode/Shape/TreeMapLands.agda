-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Shape.TreeMapLands — plan 0.159, the other tree walks, map B17: ★ A COVERED OWNED TREE MAP'S KEY
-- OWES NOTHING, at the apex's instance (`VCode.Apex.Instance`): what `Sim.Base.ListArm.ListOwed` asks — the core's run
-- (`Arm.TreeWrite.FnRunMap.FRM.orunT`) and the machine's call (`Sim.Step.TreeCall.TCall.tree-callO`) — from the map's run
-- at its name (`FRM.Owned.fnRunMap`), the name finding the map's function (`Arm.TreeWrite.BlockMap.BM.block-map`). A walk
-- key the recursion's reader does not read lands by `ListArm.land-list` where the answer's layer is the tree's, the
-- layer flat, the cover reads the map (`Arm.TreeWrite.Cover.CN.covN?`) and its writes are plain; elsewhere the caller's
-- (`Shape.WalkLands.walk-ownR`). (Its own module, as `Shape.ListMapLands`.)
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; _<ᵇ_; suc)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Bool.Base using (true; false)
open import Data.Unit.Base using (tt)
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_)
open import Data.List.Base using ([]; _∷_; _++_; length; upTo)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.LinCore.Core.FlatTypes using (Base; int; float)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi)
open import Once.CCC.Machine.SMCore using (Registers; AbstractTrace; RegOps)
open import Once.SourcePath using (SrcPath)

module Once.LinCore.VCode.Shape.TreeMapLands (Mach : FrameSemantics) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax (fs-numerics Mach) using (One; Defs; LTm; Tm; LF; LF∙; μt; Kone; _⊕f_; _⊗f_; Idf; Kzero; Kb; Kμ)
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
import Once.LinCore.VCode.Arm.TreeWalk.CoverSum
open import Data.Bool.ListAction using (all)
open import Once.CCC.Label using (e-fn)

import Once.LinCore.VCode.Sim.Base.ListArm
import Once.LinCore.VCode.Sim.Step.TreeCall
import Once.LinCore.VCode.Arm.TreeWrite.Cover
import Once.LinCore.VCode.Arm.TreeWrite.BlockMap
import Once.LinCore.VCode.Arm.TreeWrite.FnRunMap

-- two flat layers the same, decided (no other answer is needed: `nothing` elsewhere)
eqF? : (G H : LF) → Maybe (G ≡ H)
eqF? Idf        Idf        = just refl
eqF? Kone       Kone       = just refl
eqF? Kzero      Kzero      = just refl
eqF? (Kb int)   (Kb int)   = just refl
eqF? (Kb float) (Kb float) = just refl
eqF? (Kμ G)     (Kμ H)     = eqF? G H >>= λ e → just (cong Kμ e)
eqF? (G ⊕f H)   (I ⊕f J)   = eqF? G I >>= λ e₁ → eqF? H J >>= λ e₂ → just (cong₂ _⊕f_ e₁ e₂)
eqF? (G ⊗f H)   (I ⊗f J)   = eqF? G I >>= λ e₁ → eqF? H J >>= λ e₂ → just (cong₂ _⊗f_ e₁ e₂)
{-# CATCHALL #-}
eqF? G H = nothing

module TML {Γ} (ds : Defs Γ) (f : LTm Γ One One) (k : ℕ) (ro : RegOps)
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
    module FRMm = Once.LinCore.VCode.Arm.TreeWrite.FnRunMap.FRM (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst frI wordOf PvI
    module CNm = Once.LinCore.VCode.Arm.TreeWrite.Cover.CN (fs-numerics Mach) (fs-ffi Mach) bw (univ ds f) NCTY
    module BMm = Once.LinCore.VCode.Arm.TreeWrite.BlockMap.BM (fs-numerics Mach) (fs-ffi Mach) bw (univ ds f) NCTY
    module LW = Once.LinCore.VCode.Compile.Lower.Lowering (fs-numerics Mach) bw (univ ds f) NCTY

    -- the map's writes, plain
    PlW : ∀ {Γ′} {ds′ : Defs Γ′} {E X G} {alg : Tm Γ′ E X (μt (Kone ⊕f G))} → CNm.CovN ds′ G alg (wsz E) → Set
    PlW {E = E} {G = G} C = all (λ w → EXM.plainE (proj₂ w)) (LW.TreeWrite.changed (wsz E) (wCT G) (CNm.CovN.p C) (CNm.CovN.qs C) (CNm.CovN.fs C)) ≡ true

    -- a covered tree map's name finds its function, at the program `Pv` is (`Sim.Owed.Function.F.find-prog` at
    -- `BlockMap.BM.block-map`, moved along the opaque `Pv-def`)
    fMp : ∀ {Γ′} {ds′ : Defs Γ′} {G E} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G))) (μt (Kone ⊕f G))}
            (q : (bsig (just E) (μt (Kone ⊕f G)) (μt (Kone ⊕f G)) , kfold {at = pa} ds′ (Kone ⊕f G) alg) ∈ allK U)
        → walkOn (kfold {at = pa} ds′ (Kone ⊕f G) alg) ≡ true → (C : CNm.CovN ds′ G alg (wsz E))
        → Machine.findFn {Mach} {ℕ} Data.Nat._≟_ ldConst frI PvI (e-fn (nameOf (idx q)))
          ≡ just (LW.TreeWrite.mapFun (wsz E) (wCT G) (CNm.CovN.p C) (CNm.CovN.qs C) (CNm.CovN.fs C) (idx q) (upTo (wsz E) ++ wsz E ∷ []) (CNm.CovN.is C , CNm.CovN.fr C))
    fMp {ds′ = ds′} {G} {E} {pa} {alg} q w C =
      subst (λ P → Machine.findFn {Mach} {ℕ} Data.Nat._≟_ ldConst frI P (e-fn (nameOf (idx q)))
                   ≡ just (LW.TreeWrite.mapFun (wsz E) (wCT G) (CNm.CovN.p C) (CNm.CovN.qs C) (CNm.CovN.fs C) (idx q) (upTo (wsz E) ++ wsz E ∷ []) (CNm.CovN.is C , CNm.CovN.fr C)))
            (sym (Once.LinCore.VCode.Apex.Instance.I.Pv-def Mach bw ds f k ro entry-frame entry-regs image))
            (trans (OF.find-prog q) (cong just (BMm.block-map (idx q) {ds′ = ds′} {E} {G} {pa} {alg} _ C w)))

  -- ★★ a covered tree map's key: its landing's obligations, proved
  tree-cov : ∀ {Γ′} {ds′ : Defs Γ′} {G E} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G))) (μt (Kone ⊕f G))}
           → walkOn (kfold {at = pa} ds′ (Kone ⊕f G) alg) ≡ true → (C : CNm.CovN ds′ G alg (wsz E)) → PlW C
           → LAM.ListOwed ds′ pa alg
  tree-cov {ds′ = ds′} {G} {E} {pa} {alg} w C pl = record
    { o-run  = FRMm.orunT C tt
    ; o-call = λ V iv ij _ wv n″ inv″ → TCm.tree-callO (CNm.CovN.fG C) (FRMm.orunT C tt) fn V iv ij wv n″ inv″ }
    where
      fn : ∀ (q : (bsig (just E) (μt (Kone ⊕f G)) (μt (Kone ⊕f G)) , kfold {at = pa} ds′ (Kone ⊕f G) alg) ∈ allK U)
         → TCm.TreeFnRun ds′ (CNm.CovN.fG C) pa alg (FRMm.orunT C tt) (nameOf (idx q))
      fn q = FRMm.Owned.fnRunMap OM.lit-ok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) {ds′ = ds′} {E} {G} {pa} {alg} C tt (idx q)
               (CNm.CovN.is C) (CNm.CovN.fr C) (CNm.CovN.isE C) pl (fMp q w C)

  -- ★ a walk key's call lands as the tree map's where the cover reads it; elsewhere `fb`, the caller's
  module _ {Γ′} {ds′ : Defs Γ′} {E Es S U′} {pa : SrcPath} {r : Ret U′ VR.T₀} {os : Stk S} {n σ h k₀} where
    LandAt : ∀ {F A} (alg : Tm Γ′ E (LF∙ F A) A) (kc : Codeᴵ (E ∷ Es ∣ A ∷ S) U′) (es : Slots (E ∷ Es)) (v : MV (μt F)) → Set
    LandAt {F} alg kc es v = BR.L.Land PvI (StepI.i-call {κ = kfold {at = pa} ds′ F alg} {k = kc} {r = r} {es = es} {a = v} {os = os} {n = n}) σ k₀

    map-landC : ∀ {G} {alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G))) (μt (Kone ⊕f G))} {kc es v}
              → walkOn (kfold {at = pa} ds′ (Kone ⊕f G) alg) ≡ true
              → InvI (es ∥ v ∷ˢ os) r n h → In.CIn U (call (kfold {at = pa} ds′ (Kone ⊕f G) alg) ⨾ kc)
              → BR.BaseR (call (kfold {at = pa} ds′ (Kone ⊕f G) alg) ⨾ kc) r (es ∥ v ∷ˢ os) n σ k₀
              → LandAt alg kc es v → Maybe (CNm.CovN ds′ G alg (wsz E)) → LandAt alg kc es v
    map-landC {G} w inv Ci b fb (just C) = byP (all (λ w′ → EXM.plainE (proj₂ w′)) (LW.TreeWrite.changed (wsz E) (wCT G) (CNm.CovN.p C) (CNm.CovN.qs C) (CNm.CovN.fs C))) refl
      where
        byP : ∀ x → all (λ w′ → EXM.plainE (proj₂ w′)) (LW.TreeWrite.changed (wsz E) (wCT G) (CNm.CovN.p C) (CNm.CovN.qs C) (CNm.CovN.fs C)) ≡ x → LandAt _ _ _ _
        byP true  pl = LAM.land-list (tree-cov w C pl) StepI.i-call inv Ci b
        byP false _  = fb
    map-landC w inv Ci b fb nothing = fb

    map-landF : ∀ {G} {alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G))) (μt (Kone ⊕f G))} {kc es v}
              → walkOn (kfold {at = pa} ds′ (Kone ⊕f G) alg) ≡ true
              → InvI (es ∥ v ∷ˢ os) r n h → In.CIn U (call (kfold {at = pa} ds′ (Kone ⊕f G) alg) ⨾ kc)
              → BR.BaseR (call (kfold {at = pa} ds′ (Kone ⊕f G) alg) ⨾ kc) r (es ∥ v ∷ˢ os) n σ k₀
              → LandAt alg kc es v → ∀ a → flatL G ≡ a → ∀ c → (1 <ᵇ length (kidsOf G 0)) ≡ c → LandAt alg kc es v
    map-landF {G} {alg} w inv Ci b fb true fl true kd = map-landC w inv Ci b fb (CNm.covN? ds′ G alg (wsz E) (flat-of G fl) kd)
    {-# CATCHALL #-}
    map-landF w inv Ci b fb a fl c kd = fb

    map-landE : ∀ {G G′} {alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G′))) (μt (Kone ⊕f G′))} {kc es v}
              → walkOn (kfold {at = pa} ds′ (Kone ⊕f G) alg) ≡ true
              → InvI (es ∥ v ∷ˢ os) r n h → In.CIn U (call (kfold {at = pa} ds′ (Kone ⊕f G) alg) ⨾ kc)
              → BR.BaseR (call (kfold {at = pa} ds′ (Kone ⊕f G) alg) ⨾ kc) r (es ∥ v ∷ˢ os) n σ k₀
              → LandAt alg kc es v → Maybe (G ≡ G′) → LandAt alg kc es v
    map-landE {G} w inv Ci b fb (just refl) = map-landF w inv Ci b fb (flatL G) refl (1 <ᵇ length (kidsOf G 0)) refl
    map-landE w inv Ci b fb nothing = fb

    map-land : ∀ {F A} {alg : Tm Γ′ E (LF∙ F A) A} {kc es v}
             → walkOn (kfold {at = pa} ds′ F alg) ≡ true
             → InvI (es ∥ v ∷ˢ os) r n h → In.CIn U (call (kfold {at = pa} ds′ F alg) ⨾ kc)
             → BR.BaseR (call (kfold {at = pa} ds′ F alg) ⨾ kc) r (es ∥ v ∷ˢ os) n σ k₀
             → LandAt alg kc es v → LandAt alg kc es v
    map-land {F = Kone ⊕f G} {A = μt (Kone ⊕f G′)} w inv Ci b fb = map-landE w inv Ci b fb (eqF? G G′)
    {-# CATCHALL #-}
    map-land w inv Ci b fb = fb
