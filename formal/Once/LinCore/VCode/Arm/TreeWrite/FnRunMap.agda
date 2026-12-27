-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.FnRunMap — plan 0.159, the other tree walks, map B15d: ★★ THE OWNED TREE MAP'S RUN AT
-- ITS NAME (`Sim.Step.TreeCall.TCall.TreeFnRun`), `Arm.ListMap.FnRunMap`'s form. The call (`MapCall.MCl.Run.mapRun`)
-- leaves the answer at the walked tree's names related; the answer at its own names is placed at a placement of its own
-- (`Walk.Assign.assign`: its nodes at the walked nodes' blocks in order, its nils at 0) and related there
-- (`MapRen.MR.vv-ren`, its shape the walked tree's: `MapAgree.MA.run-ag`); the heap written at the walked blocks only,
-- the allocator as it was (`WalkSiteL.ListEnd`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _<_; _⊔_; z≤n; s≤s; _≡ᵇ_)
import Data.Nat
import Data.Nat.Properties
import Data.Empty
open import Data.Bool.Base using (Bool; true; false; if_then_else_; _∧_)
import Data.Bool.Base
open import Data.Bool.ListAction using (all)
open import Data.List using (List; []; _∷_; _++_; length; map)
import Data.List.Properties
import Once.LinCore.VCode.Arm.Recursion.Cells
open import Data.List using (upTo)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
import Data.List.Relation.Unary.AllPairs
open import Relation.Nullary using (¬_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.Memory.HeapAddress using (HeapLocation)
open import Data.List.Membership.Propositional using (_∈_)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; AllocState; module MemOps; LocState; module LocState)
open import Once.CCC.Label using (e-fn)

module Once.LinCore.VCode.Arm.TreeWrite.FnRunMap (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Lower fmt bw using (nameOf)
open import Once.LinCore.VCode.Arm.TreeWrite.MapCode fmt ans bw using (module MC)

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LTm; One; LF; LTy; LF∙; μt; Kone; _⊕f_; owns)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mmu; minl; minr; mone; mbase; wsz)
open import Once.LinCore.Events.Semantics fmt ans bw using (cnt; er)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; sv-var)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (layIn; kidsOf; own; module Node)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; VBlock; VCode; VIns; vcall; _⨾_; module Step; module Machine)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW; ordW)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; cellW; lay-null)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat)
open import Once.LinCore.VCode.Arm.Recursion.Step fmt ans bw using (RecOutW; module RecOutW)
open import Once.LinCore.VCode.Arm.Walk.CoreRun fmt ans bw using (NotFn)
open import Once.LinCore.VCode.Arm.TreeWalk.CoverSum fmt ans bw using (wCT)
open import Once.LinCore.VCode.Arm.TreeWalk.FnRunLent fmt ans bw using (wsz-layIn)
open import Once.LinCore.VCode.Arm.TreeWalk.Visited fmt ans bw using (module TCs; module KC)
open import Once.LinCore.VCode.Arm.TreeWrite.Cover fmt ans bw using (module CN)
open import Once.LinCore.VCode.Arm.TreeWrite.CoreRun fmt ans bw using (module MapRun)
open import Once.LinCore.VCode.Arm.TreeWrite.MapSem fmt ans bw using (layerSem)
open import Once.LinCore.VCode.Arm.TreeWrite.MapRunFacts fmt ans bw using (module MRF)
open import Once.LinCore.VCode.Arm.TreeWrite.MapStatic fmt ans bw using (module MS)
open import Once.LinCore.VCode.Arm.TreeWrite.Relab fmt ans bw using (module RL)
open import Once.LinCore.VCode.Arm.TreeWrite.LoopSetup fmt ans bw using (module LM)
import Once.LinCore.VCode.Machine.LoadCell
open import Once.LinCore.VCode.Arm.Recursion.Slots fmt ans bw using (nth; module SlotsOf)
open import Once.LinCore.CoreOpt.NormaliseSound fmt ans bw using (Asg; module Asg; Mt)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (σS)
open import Once.LinCore.VCode.Arm.TreeWrite.CoreRun fmt ans bw using (σT; layInT)
open import Once.LinCore.Core.Syntax fmt using (Bt)
import Once.LinCore.VCode.Arm.TreeWrite.Shape
import Once.LinCore.VCode.Arm.Recursion.Expr
import Once.LinCore.VCode.Arm.Recursion.KidCells
import Once.LinCore.VCode.Arm.TreeWalk.ChainFree
import Once.LinCore.VCode.Arm.TreeWalk.Pushes
import Once.LinCore.VCode.Arm.TreeWrite.MapCellFacts
import Once.LinCore.VCode.Arm.TreeWrite.MapNode
import Once.LinCore.VCode.Arm.TreeWrite.MapCode
import Once.LinCore.VCode.Arm.TreeWrite.FnMap
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Arm.TreeWalk.NodeFacts
import Once.LinCore.VCode.Arm.TreeWrite.MapFields
import Once.LinCore.VCode.Arm.TreeWrite.MapSem
import Once.LinCore.VCode.Arm.Recursion.NodeVal
import Once.LinCore.CoreOpt.Recognise.Tree
import Once.LinCore.CoreOpt.Normalise
import Once.LinCore.Core.Values
import Data.List.Membership.Propositional.Properties
open import Once.LinCore.VCode.Arm.TreeWalk.SumSem fmt ans bw using (module SM)

open import Once.LinCore.VCode.Arm.TreeWrite.MapMeaning fmt ans bw using (module MM)
open import Once.LinCore.VCode.Arm.TreeWrite.CoverRead fmt ans bw using (module CR)
open import Once.LinCore.VCode.Arm.TreeWrite.CellWords fmt ans bw using (module CW)
open import Once.LinCore.VCode.Arm.TreeWalk.Fields fmt ans bw using (module FL)
open import Once.LinCore.Core.Syntax fmt using (coh)
open import Once.LinCore.CoreOpt.NormaliseSound fmt ans bw using (m-var)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (has)
open import Once.LinCore.VCode.Arm.Recursion.Slots fmt ans bw using (nth-len; module View)
open import Once.LinCore.VCode.Arm.TreeWalk.Own fmt ans bw using (has-∈)

open import Once.LinCore.Image.Universe fmt bw using (univ; module ProgramW)
open import Once.LinCore.VCode.Arm.Walk.Assign fmt ans bw using (assign; sel; sel-yes; sel-no; occ; assign-map; assign-off; assign-in; assign-inj)
open import Once.CCC.Machine.SavedFrames using (savedOf)
import Once.LinCore.VCode.Arm.TreeWrite.MapCall
import Once.LinCore.VCode.Arm.TreeWrite.MapRen
import Once.LinCore.VCode.Arm.TreeWrite.MapAgree
import Once.LinCore.VCode.Sim.Step.TreeCall
import Once.LinCore.VCode.Sim.Step.WalkSiteL
import Once.LinCore.VCode.Sim.FreeKeepsWords
import Once.LinCore.VCode.Sim.AllocKeepsWords
import Data.List.Relation.Unary.All.Properties
import Once.LinCore.VCode.Arm.TreeWrite.MapMeaning
import Once.LinCore.VCode.Arm.TreeWrite.Moved
import Once.LinCore.VCode.Arm.TreeWalk.Visited
import Data.List.Relation.Binary.Permutation.Propositional.Properties
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; ↭-sym)
import Once.LinCore.VCode.Trace.Residue

private
  one≰0 : 1 ≤ 0 → Data.Empty.⊥
  one≰0 ()

  -- a count of one: the nils' ids off the nodes'
  le1-off : ∀ a b → a + b ≤ 1 → 1 ≤ b → a ≡ 0
  le1-off zero    b _ _ = refl
  le1-off (suc a) b (s≤s le) o = Data.Empty.⊥-elim (one≰0 (Data.Nat.Properties.≤-trans o (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤n+m b a) le)))

module FRM {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
           (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
           (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
           (Pv : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; module Mem; set)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (findFn; stepsS; vstate)
  open Rel {FS} U wordOf using (W)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr Pv using (Tr)
  open VRelW {FS} U wordOf using (VV; place)
  open Once.LinCore.VCode.Sim.Step.TreeCall.TCall fmt ans bw {FS} ds f ldConst fr wordOf Pv using (TreeFnRun)
  open Once.LinCore.VCode.Sim.Step.WalkSiteL.WSL fmt ans bw {FS} ds f ldConst fr wordOf Pv using (ListEnd; OldOrNew; nxt)
  open Once.LinCore.VCode.Sim.FreeKeepsWords.F fmt ans bw {FS} U wordOf using (Frm)
  open Once.LinCore.VCode.Sim.AllocKeepsWords.F fmt ans bw {FS} U wordOf using (Grow)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (Cells; module Cells)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (LitOK)
  open Once.LinCore.VCode.Arm.Recursion.Expr.EX fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (OpC; plainE)
  open Lowering U ncty using (module TreeWrite; module TreeNames)

  -- ★ the owned tree map's core run: the run's (`MapRun.map-run`)
  orunT : ∀ {Γ′} {ds′ : Defs Γ′} {E G} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G))) (μt (Kone ⊕f G))}
        → CN.CovN U ncty ds′ G alg (wsz E) → NotFn (μt (Kone ⊕f G)) → ∀ e v n → RecOutW ds′ pa owns alg e v n
  orunT {ds′ = ds′} {pa = pa} {alg = alg} C nA e v n =
    MapRun.map-run ds′ pa alg nA (CN.CovN.fG C) (CN.CovN.kids C) (CN.CovN.nilS C) (CN.CovN.nodeT C) e v n

  -- ★★ THE OWNED TREE MAP'S RUN at its name
  module Owned (lok : LitOK) (oV : OpC) where

    fnRunMap : ∀ {Γ′} {ds′ : Defs Γ′} {E G} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G))) (μt (Kone ⊕f G))}
                 (C : CN.CovN U ncty ds′ G alg (wsz E)) (nA : NotFn (μt (Kone ⊕f G))) (j : ℕ) (is : List (VIns ℕ)) (c′ : ℕ)
                 (inP : TreeWrite.inPlace (wsz E) (wCT G) (CN.CovN.p C) (CN.CovN.qs C) (CN.CovN.fs C) [] (TreeNames.flds (wsz E) + wCT G) ≡ just (is , c′))
                 (plW : all (λ w → plainE (proj₂ w)) (TreeWrite.changed (wsz E) (wCT G) (CN.CovN.p C) (CN.CovN.qs C) (CN.CovN.fs C)) ≡ true)
             → findFn Pv (e-fn (nameOf j))
               ≡ just (TreeWrite.mapFun (wsz E) (wCT G) (CN.CovN.p C) (CN.CovN.qs C) (CN.CovN.fs C) j (upTo (wsz E) ++ wsz E ∷ []) (is , c′))
             → TreeFnRun ds′ (CN.CovN.fG C) pa alg (orunT C nA) (nameOf j)
    fnRunMap {ds′ = ds′} {E} {G} {pa} {alg} C nA j is c′ inP plW fF frm₀ bl₀ cK st₀ e₀ m₀ as c wsE xw θ e v n wd eg vE vX CLv U1 hm =
      End.res (Run.mapRun lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) j is c′ inP plW fF frm₀ bl₀ cK st₀ e₀ m₀ as c wsE xw θ v n eg vE vX CLv hm)
      where
        fG = CN.CovN.fG C
        open Once.LinCore.VCode.Arm.TreeWrite.MapCall.MCl fmt ans bw {FS} U ncty wordOf ldConst fr Pv ds′ pa alg C nA e using (module Run)
        open Once.LinCore.VCode.Arm.TreeWrite.FnMap.FM fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (Res; module Res)
        open Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ fmt ans bw {FS} U ncty wordOf ldConst fr Pv {G} using (treeW)
        open Once.LinCore.VCode.Arm.Recursion.Cells.TC fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG using (tids; tids-cnt)
        open Once.LinCore.VCode.Arm.TreeWrite.MapRen.MR fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG using (nids; cnt-tree; ag-len; vv-ren)
        open Once.LinCore.VCode.Arm.TreeWrite.MapMeaning.MM fmt ans bw {FS} U ncty wordOf ldConst fr Pv ds′ pa alg (wsz E) (CR.ofN U ncty C) (CN.CovN.nilS C) (CN.CovN.nodeT C) nA e using (module MRP)
        open Once.LinCore.VCode.Arm.TreeWrite.Moved.MD fmt ans bw U ncty (CR.ofN U ncty C) using (src; module RPm)
        open Once.LinCore.VCode.Arm.TreeWrite.MapRen.MR.P fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG src using (ag-relabP; relab-relabP)
        open TCs fG using (cs)

        w = RecOutW.w (orunT C nA e v n)
        AG = Once.LinCore.VCode.Arm.TreeWrite.MapAgree.MA.run-agP fmt ans bw {FS} U ncty wordOf ldConst fr Pv ds′ pa alg (wsz E) (CR.ofN U ncty C) (CN.CovN.nilS C) (CN.CovN.nodeT C) nA e v n

        -- ★ the walked tree at the answer's names: each child slot at the walked child it holds; its nodes the walked nodes, reordered
        u = RPm.relabP v (er w)
        AGu = ag-relabP v (er w) AG
        TU : tids u ↭ tids v
        TU = MRP.tids-relabP v (er w)

        -- ★ the answer's placement: its nodes at the blocks of the walked nodes they sit in, its nils at 0
        Bv = map θ (tids u)
        dθ : Id → ℕ
        dθ i = sel (1 Data.Nat.≤? occ i (nids w)) 0 (θ i)
        θ′ = assign (tids w) Bv dθ

        LEN : length (tids w) ≡ length Bv
        LEN = trans (ag-len u w AGu) (sym (Data.List.Properties.length-map θ (tids u)))
        ole : ∀ i → occ i (tids w) ≤ 1
        ole i = Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m+n _ _) (subst (_≤ 1) (cnt-tree w i) (U1 i))
        MAP : map θ′ (tids w) ≡ Bv
        MAP = assign-map (tids w) Bv dθ ole LEN
        nz0 : ∀ i → 1 ≤ occ i (nids w) → θ′ i ≡ 0
        nz0 i o = trans (assign-off (tids w) Bv dθ i (le1-off (occ i (tids w)) (occ i (nids w)) (subst (_≤ 1) (cnt-tree w i) (U1 i)) o))
                        (sel-yes o (1 Data.Nat.≤? occ i (nids w)) 0 (θ i))
        UQ : Unique Bv
        UQ = Once.LinCore.VCode.Arm.TreeWalk.Visited.uniq-↭ fmt ans bw
               (subst Unique (Once.LinCore.VCode.Arm.TreeWalk.ChainFree.CF.ser-map fmt ans bw {FS} U ncty wordOf ldConst fr Pv θ (tids v)) (Cells.c-uniq CLv))
               (Data.List.Relation.Binary.Permutation.Propositional.Properties.map⁺ θ (↭-sym TU))

        occ-pos : ∀ i → 1 ≤ cnt w i → 1 ≤ θ′ i → 1 ≤ occ i (tids w)
        occ-pos i hh q = by (occ i (tids w)) refl
          where
            by : ∀ k → occ i (tids w) ≡ k → 1 ≤ occ i (tids w)
            by zero    o = Data.Empty.⊥-elim (one≰0 (subst (1 ≤_) (nz0 i (subst (1 ≤_) (trans (cnt-tree w i) (cong (_+ occ i (nids w)) o)) hh)) q))
            by (suc k) o = subst (1 ≤_) (sym o) (s≤s z≤n)

        keep : ∀ i → cnt w i ≡ 0 → θ′ i ≡ θ i
        keep i z = trans (assign-off (tids w) Bv dθ i (Data.Nat.Properties.m+n≡0⇒m≡0 _ (trans (sym (cnt-tree w i)) z)))
                         (sel-no (λ o → one≰0 (subst (1 ≤_) (Data.Nat.Properties.m+n≡0⇒n≡0 (occ i (tids w)) (trans (sym (cnt-tree w i)) z)) o))
                                 (1 Data.Nat.≤? occ i (nids w)) 0 (θ i))
        injW : ∀ i j′ → 1 ≤ cnt w i → 1 ≤ cnt w j′ → 1 ≤ θ′ i → θ′ i ≡ θ′ j′ → i ≡ j′
        injW i j′ hi hj q e′ = assign-inj (tids w) Bv dθ LEN UQ i j′ (occ-pos i hi q) (occ-pos j′ hj (subst (1 ≤_) e′ q)) e′
        plc : ∀ i → 1 ≤ cnt w i → 1 ≤ θ′ i → OldOrNew θ v (nxt m₀) (θ′ i)
        plc i hh q = let (k , mk , ek) = Data.List.Membership.Propositional.Properties.∈-map⁻ θ (assign-in (tids w) Bv dθ i LEN (occ-pos i hh q))
                     in inj₁ (k , tids-cnt v (Data.List.Relation.Binary.Permutation.Propositional.Properties.∈-resp-↭ TU mk) , ek)

        CS = Once.LinCore.VCode.Arm.TreeWalk.ChainFree.CF.cs-tids fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG v
        held : ∀ {k} → k ∈ cs v → OldOrNew θ v (nxt m₀) (θ k)
        held {k} mk = inj₁ (k , tids-cnt v (subst (k ∈_) CS mk) , refl)

        module End (R : Res frm₀ bl₀ cK st₀ e₀ m₀ (nameOf j) as c (treeW θ v) (map θ (cs v))
                           (λ h → VV (θ , h , Mem.alloc m₀) u (treeW θ v ∷ []))) where
          mF = Res.m′ R
          AL : Mem.alloc mF ≡ Mem.alloc m₀
          AL = Res.al R

          -- the answer related at its own names, where the call leaves the heap
          VVw : VV (θ′ , LocState.heapMem (Mem.loc mF) , Mem.alloc mF) w (treeW θ v ∷ [])
          VVw = subst (λ al → VV (θ′ , LocState.heapMem (Mem.loc mF) , al) w (treeW θ v ∷ [])) (sym AL) (vv-ren u w AGu MAP nz0 (subst (λ z → VV (θ , LocState.heapMem (Mem.loc mF) , Mem.alloc m₀) z (treeW θ v ∷ [])) (sym (relab-relabP v (er w) AG)) (Res.got R)))

          GR : Grow (Mem.alloc m₀) (Mem.alloc m₀)
          GR = record { g-next = Data.Nat.Properties.≤-refl ; g-size = λ _ _ → refl ; g-free = λ _ _ → refl }

          FMr : Frm (LocState.heapMem (Mem.loc m₀)) (LocState.heapMem (Mem.loc mF)) (Mem.alloc m₀) (Mem.alloc mF) (map θ (cs v))
          FMr = record { h-miss = λ hl d → Res.off R hl (Data.List.Relation.Unary.All.Properties.All¬⇒¬Any d)
                       ; a-size = λ y → cong (λ al → AllocState.block-size al y) AL
                       ; a-next = cong AllocState.next-heap-ref AL
                       ; a-free = λ y _ → cong (λ al → AllocState.freed al y) AL }

          WRT : All (OldOrNew θ v (nxt m₀)) (map θ (cs v))
          WRT = Data.List.Relation.Unary.All.Properties.map⁺ {f = θ} (Data.List.Relation.Unary.All.tabulate {P = λ k → OldOrNew θ v (nxt m₀) (θ k)} held)

          LE : ListEnd m₀ mF θ v n w (treeW θ v)
          LE = record { θ′ = θ′ ; al₁ = Mem.alloc m₀ ; L = map θ (cs v) ; vv = VVw
                      ; keepθ = keep ; injW = injW ; plc = plc ; gr = GR ; fm = FMr ; wrt = WRT
                      ; hlt = Res.hlt R ; log = Res.log R
                      ; slots = cong AllocState.frame-slots AL ; saved = cong savedOf AL
                      ; kfree′ = λ y _ → cong (λ al → AllocState.freed al y) AL }

          res : Σ ℕ λ N → Σ Mem λ m′ → Σ W λ wR → stepsS Pv N (vstate frm₀ bl₀ (vcall (nameOf j) as (c ∷ []) ⨾ cK) e₀ m₀ st₀)
                  ≡ vstate frm₀ bl₀ cK (set e₀ c wR) m′ st₀
                  × ListEnd m₀ m′ θ v n w wR
                  × Tr N (vstate frm₀ bl₀ (vcall (nameOf j) as (c ∷ []) ⨾ cK) e₀ m₀ st₀)
          res = Res.N R , Res.m′ R , treeW θ v , Res.run R , LE , Res.tr R
