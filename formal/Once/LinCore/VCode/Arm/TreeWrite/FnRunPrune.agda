-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.FnRunPrune — plan 0.159, the other tree walks, prune B P1c: ★ THE OWNED PRUNE'S
-- RUN AT ITS NAME, stated (`PruneFnRun`): a covered owned prune (`CoverPrune.CP.CovP`) whose writes and test are plain,
-- its first child's field the word after the tag (`offP`, decided at the land), its name finding the prune's function
-- (`Lowering.TreeWrite.Prune.pruneFun`), runs as the core does
-- (`Sim.Step.TreeCall.TCall.TreeFnRun` at `orunP`). The core's run is the map's (`TreeWrite.CoreRun.MapRun.map-run`:
-- any node's normal form, here the test's `sv-cond`). The statement is the land's (`Shape.PruneLands`); its proof the
-- loop's (prune B P2, P3).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _+_)
import Data.Nat
open import Data.Bool.Base using (true)
open import Data.Bool.ListAction using (all)
open import Data.List using (List; []; _∷_; _++_; upTo)
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (_×_; _,_; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr)
open import Once.CCC.Label using (e-fn)

module Once.LinCore.VCode.Arm.TreeWrite.FnRunPrune (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Lower fmt bw using (nameOf)
open import Once.LinCore.Image.Universe fmt bw using (univ; module ProgramW)
open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LTm; One; LF∙; μt; Kone; _⊕f_; owns)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Core.Values fmt bw using (wsz)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module Machine)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.VCode.Arm.Recursion.Step fmt ans bw using (RecOutW)
open import Once.LinCore.VCode.Arm.Walk.CoreRun fmt ans bw using (NotFn)
open import Once.LinCore.VCode.Arm.TreeWalk.CoverSum fmt ans bw using (wCT)
open import Once.LinCore.VCode.Arm.TreeWrite.CoverPrune fmt ans bw using (module CP)
open import Once.LinCore.VCode.Arm.TreeWrite.CoreRun fmt ans bw using (module MapRun)
import Once.LinCore.VCode.Sim.Step.TreeCall
import Once.LinCore.VCode.Arm.Recursion.Expr

module FRP {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
           (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
           (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
           (Pv : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (findFn)
  open Once.LinCore.VCode.Sim.Step.TreeCall.TCall fmt ans bw {FS} ds f ldConst fr wordOf Pv using (TreeFnRun)
  open Once.LinCore.VCode.Arm.Recursion.Expr.EX fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (plainE)
  open Lowering U ncty using (module TreeWrite)
  open CP U ncty using (CovP; module CovP)

  -- ★ the owned prune's core run: the map's, at the test's node form (`MapRun.map-run`)
  orunP : ∀ {Γ′} {ds′ : Defs Γ′} {E G} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G))) (μt (Kone ⊕f G))}
        → CovP ds′ G alg (wsz E) true → NotFn (μt (Kone ⊕f G)) → ∀ e v n → RecOutW ds′ pa owns alg e v n
  orunP {ds′ = ds′} {pa = pa} {alg = alg} C nA e v n =
    MapRun.map-run ds′ pa alg nA (CovP.fG C) (CovP.kids C) (CovP.nilS C) (CovP.nodeT C) e v n

  -- ★ the prune's writes and test, plain
  PlP : ∀ {Γ′} {ds′ : Defs Γ′} {E X G} {alg : Tm Γ′ E X (μt (Kone ⊕f G))} → CovP ds′ G alg (wsz E) true → Set
  PlP {E = E} {G = G} C =
    all (λ w → plainE (proj₂ w)) (TreeWrite.changed (wsz E) (wCT G) (CovP.p C) (CovP.qs C) (CovP.fs C)) ≡ true
    × plainE (CovP.t C) ≡ true

  -- ★★ THE OWNED PRUNE'S RUN AT ITS NAME, stated
  PruneFnRun : Set
  PruneFnRun =
    ∀ {Γ′} {ds′ : Defs Γ′} {E G} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G))) (μt (Kone ⊕f G))}
      (C : CovP ds′ G alg (wsz E) true) (nA : NotFn (μt (Kone ⊕f G))) (j : ℕ) → PlP C
    → Lowering.cellOff U ncty (wCT G) (CovP.p C) ≡ Data.Nat.suc (CovP.p C)
    → findFn Pv (e-fn (nameOf j))
      ≡ just (TreeWrite.Prune.pruneFun (wsz E) (wCT G) (CovP.p C) (CovP.qs C) (CovP.fs C) (CovP.t C) (CovP.inr C) j (upTo (wsz E) ++ wsz E ∷ [])
                (CovP.rs C) (CovP.rg C) (CovP.ts C) (CovP.g C) (CovP.is C , CovP.fr C))
    → TreeFnRun ds′ (CovP.fG C) pa alg (orunP C nA) (nameOf j)
