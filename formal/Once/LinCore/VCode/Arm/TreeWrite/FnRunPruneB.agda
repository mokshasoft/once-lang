-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.FnRunPruneB — plan 0.159, the other tree walks, lent prune L6: ★★ THE LENT PRUNE'S
-- RUN AT ITS NAME (`Sim.Step.TreeCall.TCall.TreeFnRunB`), the lent map's (`FnRunMapB`) at a test. The answer `w` the lent
-- walk's (`CoreRunB.MapRunB.map-runB` at the prune's cover); the walked tree agrees with it, cut nodes its nils
-- (`PruneAgreeB.PAB.run-agP`); the copy walks the prune's view `v°` (`PruneView.PV`: the answer's ids, a cut subtree at
-- fresh ids), read at `θ ∘ ρ` (`ρ` the view's ids to the walked tree's, `Ren.ren-view`); its core the lent run at the
-- view's subtrees (`MapRunFactsB.MRFB.coreAt`), the answer there the answer (`Back.back`). The run: the lent copy's call
-- (`CopyCall.CC.Call`) at the prune's blocks (`PruneBCode.PBC.At`), its visit and root test (`PruneBVisit.PBV.V`), its
-- meaning (`PruneBMeaning.PBM`), the kept nodes' copies in their order (`CopyOrder.CO.KOrd`), the end
-- (`CopyListEnd`). The children in place (`sid`: the cover's `src` the identity on child fields), decided at the land.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _<_; z≤n; s≤s; _<ᵇ_)
import Data.Nat
import Data.Nat.Properties
open import Data.List using (List; []; _∷_; _++_; map; length; upTo)
import Data.List.Properties
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All
import Data.List.Relation.Unary.All.Properties
open import Data.Maybe.Base using (Maybe; just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Bool.ListAction using (all)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary.Negation.Core using (¬_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState; AllocState; module AllocState)
open import Once.CCC.Label using (e-fn)
open import Once.Memory.HeapAddress using (HeapLocation)

module Once.LinCore.VCode.Arm.TreeWrite.FnRunPruneB (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (LTy; LF; One; Defs; LTm; Tm; LF∙; μt; Kone; _⊕f_; shapeF; borrows; lentOn; _⊗t_)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Image.Universe fmt bw using (univ; module ProgramW)
open import Once.LinCore.Core.Values fmt bw using (MV; Id; wsz; mpair; mone)
open import Once.LinCore.Events.Semantics fmt ans bw using (cnt; er)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; vcall; vblock; _⨾_; module Step; module Machine)
open import Once.LinCore.Lower fmt bw using (nameOf)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (kidsOf)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.VCode.Arm.Recursion.Step fmt ans bw using (RecOutW; module RecOutW)
open import Once.LinCore.VCode.Arm.Walk.CoreRun fmt ans bw using (NotFn)
open import Once.LinCore.VCode.Arm.Walk.Assign fmt ans bw using (occ)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat)
open import Once.LinCore.VCode.Arm.TreeWalk.CoverSum fmt ans bw using (wCT)
open import Once.LinCore.VCode.Arm.TreeWalk.SumSem fmt ans bw using (module SM)
open import Once.LinCore.VCode.Arm.TreeWalk.Visited fmt ans bw using (module TCs)
open import Once.LinCore.VCode.Arm.TreeWrite.MapSem fmt ans bw using (noAns)
open import Once.LinCore.VCode.Arm.TreeWrite.CoreRunB fmt ans bw using (module MapRunB)
open import Once.LinCore.VCode.Arm.TreeWrite.MapRunFactsB fmt ans bw using (module MRFB)
open import Once.LinCore.VCode.Arm.TreeWrite.RenTree fmt ans bw using (occ-++; in-occ; module RN; module RT)
open import Once.LinCore.VCode.Arm.TreeWrite.CopyCore fmt ans bw using (MapCore; module MapCore)
open import Once.LinCore.VCode.Arm.TreeWrite.CoverRead fmt ans bw using (module CR)
open import Once.LinCore.VCode.Arm.TreeWrite.CopySetup fmt ans bw using (module CSU)
open import Once.LinCore.VCode.Arm.TreeWrite.PruneNil fmt ans bw using (kids-hasK; module NL)
open import Once.LinCore.VCode.Arm.TreeWrite.PruneView fmt ans bw using (mx; mx-in; module PV)
import Once.LinCore.VCode.Arm.TreeWrite.CoverPrune
import Once.LinCore.VCode.Arm.TreeWrite.RelabP
import Once.LinCore.VCode.Arm.TreeWrite.PruneAgreeB
import Once.LinCore.VCode.Arm.TreeWrite.PruneBMeaning
import Once.LinCore.VCode.Arm.TreeWrite.PruneRunAt
import Once.LinCore.VCode.Arm.TreeWrite.MapRen
import Once.LinCore.VCode.Arm.TreeWrite.Moved
import Once.LinCore.VCode.Arm.TreeWalk.Visited
import Once.LinCore.VCode.Arm.TreeWalk.Pushes
import Once.LinCore.VCode.Arm.Recursion.Cells
import Once.LinCore.VCode.Arm.Recursion.Expr
import Once.LinCore.VCode.Arm.Monoid.Segment
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Sim.Words
import Once.LinCore.VCode.Sim.Step.TreeCall
import Once.LinCore.VCode.Trace.Residue
import Once.LinCore.Words

private
  -- (a layer of no children where the node has more than one)
  no-kids : ∀ k → k ≡ 0 → (1 <ᵇ k) ≡ true → ⊥
  no-kids .0 refl ()

module FRPB {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
            (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
            (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
            (Pv : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Once.LinCore.Words fmt ans bw using (module Rel)
  open Rel {FS} U wordOf using (W)
  open Lowering U ncty using (module TreeWrite)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; module Mem; set; sets; gets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (findFn; ∅; susp; blockAt)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-hit; sets-miss)
  open Once.LinCore.VCode.Sim.Words.VRelW fmt ans bw {FS} U wordOf using (VV; vpair)
  open Once.LinCore.VCode.Sim.Step.TreeCall.TCall fmt ans bw {FS} ds f ldConst fr wordOf Pv using (TreeFnRunB)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (LitOK)
  open Once.LinCore.VCode.Arm.Recursion.Expr.EX fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (OpC; plainE)

  -- ★ the lent prune's core run: the lent walk's at the prune's cover, at the pair
  orunTP : ∀ {Γ′} {ds′ : Defs Γ′} {E G} {pa : SrcPath} {p : lentOn ≡ true}
             {alg : Tm Γ′ (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E) (LF∙ (shapeF (Kone ⊕f G)) (μt (Kone ⊕f G))) (μt (Kone ⊕f G))} {x}
         → Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.CP.CovP fmt ans bw U ncty ds′ G alg x false → NotFn (μt (Kone ⊕f G))
         → ∀ ev u n → RecOutW ds′ pa (borrows {Kone ⊕f G} {E} p) alg ev u n
  orunTP {ds′ = ds′} {pa = pa} {p = p} {alg = alg} CP nA (mpair v e) mone n =
    MapRunB.map-runB ds′ pa {p} alg nA (Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.CP.CovP.fG CP)
      (Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.CP.CovP.nilS CP) (Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.CP.CovP.nodeT CP) e v n

  -- ★★ THE LENT PRUNE'S RUN at its name
  module Lent (lok : LitOK) (oV : OpC) where
    module CovP = Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.CP.CovP

    -- ★ the run, at one call: the answer, the view, the core, the copies' order, the meaning, the call
    module Run {Γ′} {ds′ : Defs Γ′} {E G} {pa : SrcPath} {p : lentOn ≡ true}
               {alg : Tm Γ′ (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E) (LF∙ (shapeF (Kone ⊕f G)) (μt (Kone ⊕f G))) (μt (Kone ⊕f G))}
               (CP : Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.CP.CovP fmt ans bw U ncty ds′ G alg (wsz E) false)
               (nA : NotFn (μt (Kone ⊕f G))) (j : ℕ)
               (sid : ∀ {k} → k ∈ kidsOf G 0 → TreeWrite.src (wsz E) (wCT G) (CovP.p CP) (CovP.qs CP) (CovP.fs CP) k ≡ k)
               (θ : Id → ℕ) (hp₀ : HeapLocation → Maybe W) (al₀ : AllocState {FS})
               (v : MV (μt (Kone ⊕f G))) (e : MV E) (n : ℕ) {wl : List W}
               (vT : VV (θ , hp₀ , al₀) v wl)
               (U1 : ∀ i → cnt (RecOutW.w (MapRunB.map-runB ds′ pa {p} alg nA (CovP.fG CP) (CovP.nilS CP) (CovP.nodeT CP) e v n)) i ≤ 1) where
      x : ℕ
      x = wsz E
      T : LTy
      T = μt (Kone ⊕f G)
      C : CR.CovR U ncty G x
      C = Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.CP.ofP fmt ans bw U ncty CP
      fG : Flat G
      fG = CovP.fG CP
      open Once.LinCore.VCode.Arm.Recursion.Cells.TC fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG using (tids)
      open Once.LinCore.VCode.Arm.TreeWrite.MapRen.MR fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG using (nids; cnt-tree)
      open RT {FS} U ncty wordOf ldConst fr Pv fG using (vv-renρ)
      open RN fG using (ren-id)
      open Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ fmt ans bw {FS} U ncty wordOf ldConst fr Pv {G} using (treeW; kid-word)
      module MDb = Once.LinCore.VCode.Arm.TreeWrite.Moved.MD fmt ans bw U ncty C

      -- ★ the answer: the lent walk's; the walked tree agrees with it, its cut nodes the answer's nils
      w : MV T
      w = RecOutW.w (MapRunB.map-runB ds′ pa {p} alg nA fG (CovP.nilS CP) (CovP.nodeT CP) e v n)
      module PA0 = Once.LinCore.VCode.Arm.TreeWrite.PruneAgreeB.PAB fmt ans bw U ncty {pa = pa} {p} {alg} CP nA e (λ i → i)
      module RPc = Once.LinCore.VCode.Arm.TreeWrite.RelabP.RP fmt ans bw fG PA0.AG.src (NL.cutP fG)
      AGP : RPc.AgP v (er w)
      AGP = subst (λ u → RPc.AgP v (er (RecOutW.w (MapRunB.map-runB ds′ pa {p} alg nA fG (CovP.nilS CP) (CovP.nodeT CP) e u n))))
                  (ren-id v) (PA0.run-agP v n)

      -- ★ the view: past every id of the answer, the fresh ids
      K : ℕ
      K = suc (mx (tids w ++ nids w))
      lt : ∀ y → 1 ≤ cnt w y → proj₁ y < K
      lt y o = mx-in y (tids w ++ nids w) (subst (1 ≤_) (trans (cnt-tree w y) (sym (occ-++ y (tids w) (nids w)))) o)
      module PVm = PV fG K
      module BK = PVm.Back PA0.AG.src (kids-hasK fG 0 (sym (CovP.kE CP))) MDb.kin sid
      fit : PVm.Fit w v
      fit = BK.fit-of v w AGP
      module AGS = PVm.AgS {FS} U ncty wordOf ldConst fr Pv
      module RV = AGS.Ren w v fit U1 lt
      v° : MV T
      v° = RV.v°
      θ° : Id → ℕ
      θ° i = θ (RV.ρ i)
      vT° : VV (θ° , hp₀ , al₀) v° wl
      vT° = vv-renρ RV.ρ v° (subst (λ u → VV (θ , hp₀ , al₀) u wl) (sym RV.ren-view) vT)
      KW : wl ≡ treeW θ° v° ∷ []
      KW = kid-word vT°
      TV° : VV (θ° , hp₀ , al₀) v° (treeW θ° v° ∷ [])
      TV° = subst (VV (θ° , hp₀ , al₀) v°) KW vT°

      -- ★ the core: the lent run at the view's subtrees; its answer at the view the answer
      module RB = MRFB ds′ pa {p} alg nA fG (CovP.nilS CP) (CovP.nodeT CP) e RV.ρ
      Mk : MapCore fG e (CR.CovR.c C)
      Mk = RB.coreAt (CR.CovR.c C)
      U1v : ∀ i → cnt v° i ≤ 1
      U1v = PVm.co-le1 w v 0 fit U1 lt
      ANS : Once.LinCore.VCode.Arm.TreeWrite.PruneBMeaning.PBM.CAp.ansOf fmt ans bw {FS} U ncty wordOf ldConst fr Pv x CP nA Mk RB.node-mt (v° , n) ≡ w
      ANS = trans (cong (λ u → RPc.relabP v° (er (RecOutW.w (MapRunB.map-runB ds′ pa {p} alg nA fG (CovP.nilS CP) (CovP.nodeT CP) e u n))))
                        RV.ren-view)
                  (BK.back w v 0 fit)

    -- ★★ THE LENT PRUNE'S RUN at its name: the prune's function's over the view and the core
    fnRunPruneB : ∀ {Γ′} {ds′ : Defs Γ′} {E G} {pa : SrcPath} {p : lentOn ≡ true}
                    {alg : Tm Γ′ (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E) (LF∙ (shapeF (Kone ⊕f G)) (μt (Kone ⊕f G))) (μt (Kone ⊕f G))}
                    (CP : Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.CP.CovP fmt ans bw U ncty ds′ G alg (wsz E) false)
                    (nA : NotFn (μt (Kone ⊕f G))) (j : ℕ)
                    (plWB : all (λ w → plainE (proj₂ w)) (TreeWrite.words (wsz E) (wCT G) (CovP.p CP) (CovP.qs CP) (CovP.fs CP)) ≡ true)
                    (tpl : plainE (CovP.t CP) ≡ true)
                    (sid : ∀ {k} → k ∈ kidsOf G 0 → TreeWrite.src (wsz E) (wCT G) (CovP.p CP) (CovP.qs CP) (CovP.fs CP) k ≡ k)
                → findFn Pv (e-fn (nameOf j))
                  ≡ just (TreeWrite.PruneB.pruneBFun (wsz E) (wCT G) (CovP.p CP) (CovP.qs CP) (CovP.fs CP) (CovP.t CP) (CovP.inr CP)
                            j (wsz E ∷ upTo (wsz E)) (CovP.rs CP) (CovP.rg CP) (CovP.ts CP) (CovP.g CP) (CovP.is CP , CovP.fr CP))
                → TreeFnRunB ds′ pa p alg (orunTP CP nA) (nameOf j)
    fnRunPruneB {ds′ = ds′} {E} {G} {pa} {p} {alg} CP nA j plWB tpl sid fF
                frm₀ bl₀ cK st₀ e₀ m₀ as c .(wl ++ we) θ (mpair v e) n eg (vpair {wa = wl} {we} vT vE) CT U1 hm =
      Once.LinCore.VCode.Arm.TreeWrite.PruneRunAt.PRA.At.runAt fmt ans bw {FS} ds f ldConst fr wordOf Pv lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀})
        (wsz E) CP nA (Run.Mk {ds′ = ds′} {pa = pa} {p} {alg} CP nA j sid θ hp₀ al₀ v e n vT U1)
        (Run.RB.node-mt {ds′ = ds′} {pa = pa} {p} {alg} CP nA j sid θ hp₀ al₀ v e n vT U1) j plWB tpl fF
        frm₀ bl₀ cK st₀ e₀ m₀ as c wl we θ
        (Run.θ° {ds′ = ds′} {pa = pa} {p} {alg} CP nA j sid θ hp₀ al₀ v e n vT U1)
        (Run.v° {ds′ = ds′} {pa = pa} {p} {alg} CP nA j sid θ hp₀ al₀ v e n vT U1)
        (Run.w {ds′ = ds′} {pa = pa} {p} {alg} CP nA j sid θ hp₀ al₀ v e n vT U1) n eg
        (Run.vT° {ds′ = ds′} {pa = pa} {p} {alg} CP nA j sid θ hp₀ al₀ v e n vT U1) CT
        (Run.U1v {ds′ = ds′} {pa = pa} {p} {alg} CP nA j sid θ hp₀ al₀ v e n vT U1) hm
        (Run.ANS {ds′ = ds′} {pa = pa} {p} {alg} CP nA j sid θ hp₀ al₀ v e n vT U1)
      where
        hp₀ : HeapLocation → Maybe W
        hp₀ = LocState.heapMem (Mem.loc m₀)
        al₀ : AllocState {FS}
        al₀ = Mem.alloc m₀
