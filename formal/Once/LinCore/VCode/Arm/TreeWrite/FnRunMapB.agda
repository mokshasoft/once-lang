-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.FnRunMapB — plan 0.159, the other tree walks, map B49: ★★ THE LENT TREE MAP'S RUN AT
-- ITS NAME (`Sim.Step.TreeCall.TCall.TreeFnRunB`), `FnRunMap`'s form at fresh cells (`Arm.ListMap.FnRunMapB`'s). The
-- walked view's ids may repeat, so the copy walks the view at the answer's names, its child `k` at the answer's child
-- `inv k` (mirror M6: `v° = relabP inv w (er v)`, `inv` undoing `src`, `Walked.Inv`; read at `θ ∘ ρ`, `ρ` the view's
-- ids to the walked tree's: `RenTree.ρOf`, `ren ρ v° ≡ v`); its core the lent run at the view's subtree
-- (`MapRunFactsB.MRFB.core`), the copy's answer there the answer (`RelabBack.RB.Back.back`); the run over that view
-- `CopyRunAt.CRA`'s (the answer at the copies' blocks, `WalkSiteL.ListEnd`). The walked tree is only read.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _<_; z≤n; s≤s; _<ᵇ_)
import Data.Nat
open import Data.List using (List; []; _∷_; _++_; map; length; upTo)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe.Base using (Maybe; just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Bool.Base using (true; false)
open import Data.Bool.ListAction using (all)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState; AllocState; module AllocState)
open import Once.CCC.Label using (e-fn)

module Once.LinCore.VCode.Arm.TreeWrite.FnRunMapB (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (LF; One; Defs; LTm; Tm; LF∙; μt; Kone; _⊕f_; shapeF; borrows; lentOn; _⊗t_)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Image.Universe fmt bw using (univ; module ProgramW)
open import Once.LinCore.Core.Values fmt bw using (MV; Id; wsz; mpair; mone)
open import Once.LinCore.Events.Semantics fmt ans bw using (cnt; er)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; vcall; _⨾_; module Step; module Machine)
open import Once.LinCore.Lower fmt bw using (nameOf)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (kidsOf)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.VCode.Arm.Recursion.Step fmt ans bw using (RecOutW; module RecOutW)
open import Once.LinCore.VCode.Arm.Walk.CoreRun fmt ans bw using (NotFn)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat)
open import Once.LinCore.VCode.Arm.TreeWalk.CoverSum fmt ans bw using (wCT)
open import Once.LinCore.VCode.Arm.TreeWrite.CoverB fmt ans bw using (module CNB)
open import Once.LinCore.VCode.Arm.TreeWrite.CoreRunB fmt ans bw using (module MapRunB)
import Once.LinCore.VCode.Arm.TreeWrite.ViewB
open import Once.LinCore.VCode.Arm.TreeWrite.MapRunFactsB fmt ans bw using (module MRFB)
import Once.LinCore.VCode.Arm.TreeWrite.CopyCore
import Once.LinCore.VCode.Arm.TreeWrite.CopyRunAt
import Once.LinCore.VCode.Arm.TreeWrite.RelabP
import Once.LinCore.VCode.Arm.TreeWrite.CoverRead
import Once.LinCore.VCode.Arm.Recursion.Expr
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Sim.Words
import Once.LinCore.VCode.Sim.Step.TreeCall

module FRMB {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
            (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
            (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
            (Pv : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Lowering U ncty using (module TreeWrite)
  open Once.LinCore.VCode.Sim.Words.VRelW fmt ans bw {FS} U wordOf using (vpair)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (findFn)
  open Once.LinCore.VCode.Sim.Step.TreeCall.TCall fmt ans bw {FS} ds f ldConst fr wordOf Pv using (TreeFnRunB)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (LitOK)
  open Once.LinCore.VCode.Arm.Recursion.Expr.EX fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (OpC; plainE)

  -- ★ the lent tree map's core run: the lent walk's (`CoreRunB.MapRunB.map-runB`), at the pair
  orunTB : ∀ {Γ′} {ds′ : Defs Γ′} {E G} {pa : SrcPath} {p : lentOn ≡ true}
             {alg : Tm Γ′ (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E) (LF∙ (shapeF (Kone ⊕f G)) (μt (Kone ⊕f G))) (μt (Kone ⊕f G))}
         → CNB.CovNB U ncty ds′ G alg (wsz E) → NotFn (μt (Kone ⊕f G))
         → ∀ ev u n → RecOutW ds′ pa (borrows {Kone ⊕f G} {E} p) alg ev u n
  orunTB {ds′ = ds′} {pa = pa} {p = p} {alg = alg} C nA (mpair v e) mone n =
    MapRunB.map-runB ds′ pa {p} alg nA (CNB.CovNB.fG C) (CNB.CovNB.nilS C) (CNB.CovNB.nodeT C) e v n

  -- ★★ THE LENT TREE MAP'S RUN at its name
  module Lent (lok : LitOK) (oV : OpC) where

    fnRunMapB : ∀ {Γ′} {ds′ : Defs Γ′} {E G} {pa : SrcPath} {p : lentOn ≡ true}
                  {alg : Tm Γ′ (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E) (LF∙ (shapeF (Kone ⊕f G)) (μt (Kone ⊕f G))) (μt (Kone ⊕f G))}
                  (C : CNB.CovNB U ncty ds′ G alg (wsz E)) (nA : NotFn (μt (Kone ⊕f G))) (j : ℕ)
                  (plW : all (λ w → plainE (proj₂ w)) (TreeWrite.words (wsz E) (wCT G) (CNB.CovNB.p C) (CNB.CovNB.qs C) (CNB.CovNB.fs C)) ≡ true)
              → findFn Pv (e-fn (nameOf j))
                ≡ just (TreeWrite.copyFun (wsz E) (wCT G) (CNB.CovNB.p C) (CNB.CovNB.qs C) (CNB.CovNB.fs C) j (wsz E ∷ upTo (wsz E))
                                          (CNB.CovNB.is C , CNB.CovNB.fr C))
              → TreeFnRunB ds′ pa p alg (orunTB C nA) (nameOf j)
    fnRunMapB {ds′ = ds′} {E} {G} {pa} {p} {alg} C nA j plW fF
              frm₀ bl₀ cK st₀ e₀ m₀ as c .(wl ++ we) θ (mpair v e) n eg (vpair {wa = wl} {we} vT vE) CT U1 hm =
      Once.LinCore.VCode.Arm.TreeWrite.CopyRunAt.CRA.At.runAt fmt ans bw {FS} ds f ldConst fr wordOf Pv lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀})
        CB RB.core RB.node-mt nA j plW fF frm₀ bl₀ cK st₀ e₀ m₀ as c wl we θ VI.θ° VW.v° VW.w n eg VI.vT° CT VW.CNT U1 hm ANS
      where
        fG = CNB.CovNB.fG C
        CB = Once.LinCore.VCode.Arm.TreeWrite.CoverRead.CR.ofNBc fmt ans bw U ncty C

        -- ★ the copy's walk: the view at the answer's names (`ViewB`), read at the walked tree's words
        module VW = Once.LinCore.VCode.Arm.TreeWrite.ViewB.VB fmt ans bw {FS} U ncty wordOf ldConst fr Pv C nA e v n using (AGv; BACK; CNT; REL; v°; w; module MDb)
        module VI = Once.LinCore.VCode.Arm.TreeWrite.CopyRunAt.CRA.View fmt ans bw {FS} ds f ldConst fr wordOf Pv fG θ v VW.v° VW.w vT VW.AGv VW.REL VW.CNT U1 using (REN; vT°; θ°; ρ)

        -- ★ the core at the view's subtrees, its answer at the walk the core's
        module RB = MRFB ds′ pa {p} alg nA fG (CNB.CovNB.nilS C) (CNB.CovNB.nodeT C) e VI.ρ using (core; node-mt)
        open Once.LinCore.VCode.Arm.TreeWrite.CopyCore.CA fmt ans bw U ncty (Once.LinCore.VCode.Arm.TreeWrite.CoverRead.CR.ofNB fmt ans bw U ncty C) RB.core nA
          (Once.LinCore.VCode.Arm.TreeWrite.RelabP.keepN fmt ans bw) using (ansOf)
        ANS : ansOf (VW.v° , n) ≡ VW.w
        ANS = trans (cong (λ u → VW.MDb.RPm.relabP VW.v° (er (RecOutW.w (MapRunB.map-runB ds′ pa {p} alg nA fG (CNB.CovNB.nilS C) (CNB.CovNB.nodeT C) e u n)))) VI.REN) VW.BACK
