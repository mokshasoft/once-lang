-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.CopyRunAt — plan 0.159, the other tree walks, drop D2: ★★ A COPY FUNCTION'S RUN AT
-- ITS NAME, OVER A VIEW. The copy function (`TreeWrite.copyFun`) walks a view `v°` of the walked tree `v` (its shape,
-- `Ag v° (er v)`, at its own names, `relab v° (er v) ≡ v°`), read at `θ ∘ ρ`, `ρ` the view's names to the walked tree's
-- (`View`: `RenTree.ρOf`, `ren ρ v° ≡ v`); a core run (`CopyCore.MapCore`) whose answer at the view's names is `w`
-- (`ansOf (v° , n) ≡ w`) and the call leaves `w` at the copies' blocks, in the order they are allocated
-- (`CopyOrder.CO.Ord.φOf`), the heap as it was off the fresh blocks (`WalkSiteL.ListEnd`; `At.runAt`). The lent tree
-- map's run (`FnRunMapB`: the view at the answer's names, mirror M6) and a tree's copy's (`FnRunCopy`: the view the
-- copy itself) are its instances.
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
open import Data.Bool.Base using (true; false)
open import Data.Bool.ListAction using (all)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary.Negation.Core using (¬_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState; AllocState; module AllocState)
open import Once.CCC.Label using (e-fn)

module Once.LinCore.VCode.Arm.TreeWrite.CopyRunAt (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (LF; One; Defs; LTm; μt; Kone; _⊕f_)
open import Once.LinCore.Image.Universe fmt bw using (univ; module ProgramW)
open import Once.LinCore.Core.Values fmt bw using (MV; Id; mone)
open import Once.LinCore.Events.Semantics fmt ans bw using (cnt; er)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; vcall; _⨾_; module Step; module Machine)
open import Once.LinCore.Lower fmt bw using (nameOf)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (kidsOf)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.VCode.Arm.Walk.CoreRun fmt ans bw using (NotFn)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat)
open import Once.LinCore.VCode.Arm.Walk.Assign fmt ans bw using (occ)
open import Once.LinCore.VCode.Arm.TreeWalk.CoverSum fmt ans bw using (wCT)
open import Once.LinCore.VCode.Arm.TreeWalk.SumSem fmt ans bw using (module SM)
open import Once.LinCore.VCode.Arm.TreeWalk.Visited fmt ans bw using (module TCs)
open import Once.LinCore.VCode.Arm.TreeWrite.MapSem fmt ans bw using (noAns)
open import Once.LinCore.VCode.Arm.TreeWrite.RenTree fmt ans bw using (ρOf; ρ-map2; ρ-off; occ-++; module RN; module RT)
open import Once.LinCore.VCode.Arm.TreeWrite.CopyOrder fmt ans bw using (module CO)
open import Once.LinCore.VCode.Arm.TreeWrite.CopyMeaning fmt ans bw using (module CMap)
open import Once.LinCore.VCode.Arm.TreeWrite.CopyNode fmt ans bw using (module CN)
import Once.LinCore.VCode.Arm.TreeWrite.RelabP
open import Once.LinCore.VCode.Arm.TreeWrite.CopyCore fmt ans bw using (MapCore; module MapCore; NodeMt)
import Once.LinCore.VCode.Arm.TreeWrite.CopyCore
open import Once.LinCore.VCode.Arm.TreeWrite.CoverRead fmt ans bw using (module CR)
import Once.LinCore.VCode.Arm.TreeWrite.CopyAlloc
import Once.LinCore.VCode.Arm.TreeWrite.CopyFn
import Once.LinCore.VCode.Arm.TreeWrite.CopyCode
import Once.LinCore.VCode.Arm.TreeWrite.MapRen
import Once.LinCore.VCode.Arm.TreeWalk.Visited
import Once.LinCore.VCode.Arm.TreeWalk.Pushes
import Once.LinCore.VCode.Arm.TreeWrite.CopyListEnd
import Once.LinCore.VCode.Arm.TreeWrite.CopyCallEnd
open import Once.LinCore.VCode.Arm.TreeWrite.CopySetup fmt ans bw using (module CSU)
import Once.LinCore.VCode.Arm.TreeWalk.NodeFacts
import Once.LinCore.VCode.Arm.Recursion.Cells
import Once.LinCore.VCode.Arm.Recursion.Expr
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Trace.Residue
import Once.LinCore.Words
import Once.LinCore.VCode.Sim.Words
import Once.LinCore.VCode.Sim.Step.WalkSiteL
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Arm.TreeWrite.Relab

private
  -- (a layer of no children where the node has more than one)
  no-kids : ∀ k → k ≡ 0 → (1 <ᵇ k) ≡ true → ⊥
  no-kids .0 refl ()

module CRA {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
           (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
           (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
           (Pv : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Lowering U ncty using (module TreeWrite)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; module Mem; set; sets; gets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (findFn; ∅; susp; stepsS; vstate)
  open Once.LinCore.Words fmt ans bw using (module Rel)
  open Rel {FS} U wordOf using (W)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr Pv using (Tr)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-hit; sets-miss)
  open Once.LinCore.VCode.Sim.Words.VRelW fmt ans bw {FS} U wordOf using (VV)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf using (Ctr)
  open Once.LinCore.VCode.Sim.Step.WalkSiteL.WSL fmt ans bw {FS} ds f ldConst fr wordOf Pv using (ListEnd)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (LitOK)
  open Once.LinCore.VCode.Arm.Recursion.Expr.EX fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (OpC; plainE)
  open Once.LinCore.VCode.Arm.TreeWrite.CopyAlloc.CA fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (bumpN)

  open Once.LinCore.VCode.Arm.TreeWrite.CopyListEnd.CLE fmt ans bw {FS} ds f ldConst fr wordOf Pv using (module Place; listEnd)

  -- ★ a view of the walked tree read at the walked tree's words: the view's names to the walked tree's
  module View {G : LF} (fG : Flat G) (θ : Id → ℕ) (v v° w : MV (μt (Kone ⊕f G))) {hp al wl}
              (vT : VV (θ , hp , al) v wl)
              (AGv : Once.LinCore.VCode.Arm.TreeWrite.MapRen.MR.Ag fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG v° (er v))
              (REL : Once.LinCore.VCode.Arm.TreeWrite.Relab.RL.relab fmt ans bw fG v° (er v) ≡ v°)
              (CNT : ∀ i → cnt v° i ≡ cnt w i) (U1 : ∀ i → cnt w i ≤ 1) where
    open Once.LinCore.VCode.Arm.TreeWrite.MapRen.MR fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG using (nids; cnt-tree; ag-len)
    open RT {FS} U ncty wordOf ldConst fr Pv fG using (vv-renρ; ag-sym; ag-nlen; ren-relab)
    open RN fG using (ren)
    open Once.LinCore.VCode.Arm.Recursion.Cells.TC fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG using (tids)

    ρ = ρOf (tids v° ++ nids v°) (tids v ++ nids v)
    ole : ∀ i → occ i (tids v° ++ nids v°) ≤ 1
    ole i = subst (_≤ 1) (trans (sym (CNT i)) (trans (cnt-tree v° i) (sym (occ-++ i (tids v°) (nids v°))))) (U1 i)
    AGs = ag-sym v° v AGv
    M2 = ρ-map2 (tids v°) (nids v°) (tids v) (nids v) ole (ag-len v v° AGs) (ag-nlen v v° AGs)
    REN : ren ρ v° ≡ v
    REN = trans (cong (ren ρ) (sym REL)) (ren-relab ρ v v° AGv (proj₁ M2) (proj₂ M2))
    θ° : Id → ℕ
    θ° i = θ (ρ i)
    vT° : VV (θ° , hp , al) v° wl
    vT° = vv-renρ ρ v° (subst (λ u → VV (θ , hp , al) u wl) (sym REN) vT)
    ρθ : ∀ i → cnt w i ≡ 0 → θ° i ≡ θ i
    ρθ i z = cong θ (ρ-off (tids v° ++ nids v°) (tids v ++ nids v) i (trans (occ-++ i (tids v°) (nids v°)) (trans (sym (cnt-tree v° i)) (trans (CNT i) z))))

  -- ★★ THE COPY FUNCTION'S RUN at its name, over a view and a core
  module At (lok : LitOK) (oV : OpC) {G : LF} {xN : ℕ} (CB : CR.CovCp U ncty G xN) {E′} {e : MV E′}
            (M : MapCore (CR.CovR.fG (CR.CovCp.rd CB)) e (CR.CovR.c (CR.CovCp.rd CB))) (nmt : ∀ i pv nv → NodeMt M i pv nv)
            (nA : NotFn (μt (Kone ⊕f G))) (j : ℕ)
            (plW : all (λ w → plainE (proj₂ w)) (TreeWrite.words xN (wCT G) (CR.CovR.p (CR.CovCp.rd CB)) (CR.CovR.qs (CR.CovCp.rd CB)) (CR.CovR.fs (CR.CovCp.rd CB))) ≡ true)
            (fF : findFn Pv (e-fn (nameOf j))
                  ≡ just (TreeWrite.copyFun xN (wCT G) (CR.CovR.p (CR.CovCp.rd CB)) (CR.CovR.qs (CR.CovCp.rd CB)) (CR.CovR.fs (CR.CovCp.rd CB)) j (xN ∷ upTo xN)
                                            (CR.CopyCode.is (CR.CovCp.cc CB) , CR.CopyCode.fr (CR.CovCp.cc CB)))) where
    R = CR.CovCp.rd CB
    fG = CR.CovR.fG R
    wC = wCT G
    ps = xN ∷ upTo xN
    open Once.LinCore.VCode.Arm.TreeWrite.CopyCore.CA fmt ans bw U ncty R M nA (Once.LinCore.VCode.Arm.TreeWrite.RelabP.keepN fmt ans bw) using (ansOf; LS)
    open Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ fmt ans bw {FS} U ncty wordOf ldConst fr Pv {G} using (treeW; kid-word)
    open TCs fG using (cs; csL; css)
    open SM fG using (sz)

    -- ★ the function at its call
    module CFm = Once.LinCore.VCode.Arm.TreeWrite.CopyFn.CF fmt ans bw {FS} U ncty wordOf ldConst fr Pv CB M nA
    module FN = CFm.Fn lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) j ps fF

    runAt : ∀ frm₀ bl₀ cK st₀ e₀ m₀ as c (wl we : List W) (θ θ° : Id → ℕ) (v° w : MV (μt (Kone ⊕f G))) n
          → gets e₀ as ≡ just (wl ++ we)
          → VV (θ° , LocState.heapMem (Mem.loc m₀) , Mem.alloc m₀) v° wl
          → Ctr (Mem.alloc m₀)
          → (∀ i → cnt v° i ≡ cnt w i) → (∀ i → cnt w i ≤ 1) → (∀ i → cnt w i ≡ 0 → θ° i ≡ θ i)
          → LocState.halted (Mem.loc m₀) ≡ false
          → ansOf (v° , n) ≡ w
          → Σ ℕ λ N → Σ Mem λ m′ → Σ W λ wR → stepsS Pv N (vstate frm₀ bl₀ (vcall (nameOf j) as (c ∷ []) ⨾ cK) e₀ m₀ st₀)
               ≡ vstate frm₀ bl₀ cK (set e₀ c wR) m′ st₀
               × ListEnd m₀ m′ θ mone n w wR
               × Tr N (vstate frm₀ bl₀ (vcall (nameOf j) as (c ∷ []) ⨾ cK) e₀ m₀ st₀)
    runAt frm₀ bl₀ cK st₀ e₀ m₀ as c wl we θ θ° v° w n eg vT° CT CNT U1 ρθ hm ANS =
      listEnd CALL ANS keep injW plc
      where
        hp₀ = LocState.heapMem (Mem.loc m₀)
        al₀ = Mem.alloc m₀
        nx = AllocState.next-heap-ref al₀
        stF = susp frm₀ bl₀ e₀ cK (c ∷ []) ∷ st₀
        KW : wl ≡ treeW θ° v° ∷ []
        KW = kid-word vT°
        TV° : VV (θ° , hp₀ , al₀) v° (treeW θ° v° ∷ [])
        TV° = subst (VV (θ° , hp₀ , al₀) v°) KW vT°

        -- ★ the copies' order: φ
        k = sz v°
        csK : ∀ pv nv → csL fG pv ≡ css (SM.LayerSem.kidsN LS pv nv)
        csK pv nv = Once.LinCore.VCode.Arm.TreeWalk.Visited.KC.csL-kids fmt ans bw fG noAns (MapCore.cnt M) e fG pv nv
        kc : ∀ pv nv → ¬ (SM.LayerSem.kidsN LS pv nv ≡ [])
        kc pv nv z = no-kids (length (kidsOf G 0)) (trans (SM.LayerSem.kids-len LS pv nv) (cong length z)) (CR.CovR.kids R)
        module OR = CO.Ord {FS} U ncty wordOf ldConst fr Pv (FN.SC stF) θ° hp₀ al₀ csK kc (λ _ _ _ → refl)
        φ = OR.K.φOf θ° nx (v° , n)

        open Place fG θ θ° φ v° w nx k TV° CNT U1 ρθ
               (OR.φ-off θ° nx (v° , n)) (OR.φ-in θ° nx (v° , n)) (OR.φ-inj θ° nx (v° , n))
          using (U1°; φ0; φ1; keep; injW; plc)

        -- ★ what the copy's writes mean
        alF = bumpN wC k al₀
        MN = CN.At′.mnode {FS} U ncty wordOf ldConst fr Pv CB M nA (Once.LinCore.VCode.Arm.TreeWrite.RelabP.keepN fmt ans bw)
               lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) (CMap.args {FS} U ncty wordOf ldConst fr Pv CB M nA CFm.K.popL CFm.K.takeL CFm.K.endL) plW
               (FN.SC stF) θ° hp₀ al₀ φ alF φ0 φ1 (λ i pv nv _ → nmt i pv nv)
        Mn = CMap.At.Mean.meaning {FS} U ncty wordOf ldConst fr Pv CB M nA lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) CFm.K.popL CFm.K.takeL CFm.K.endL plW
               (FN.SC stF) θ° hp₀ al₀ φ alF φ0 φ1 nmt csK MN

        -- ★ the call's words: the view's tree's the parameter `xN`'s
        UP : All (λ d → ¬ xN ≡ d) (upTo xN)
        UP = Data.List.Relation.Unary.All.map (λ lt e′ → Data.Nat.Properties.<-irrefl (sym e′) lt) (Data.List.Relation.Unary.All.Properties.all-upTo xN)
        EX : sets ∅ ps (wl ++ we) xN ≡ just (treeW θ° v°)
        EX = trans (cong (λ ws → sets ∅ ps (ws ++ we) xN) KW) (trans (sets-miss (set ∅ xN (treeW θ° v°)) (upTo xN) we xN UP) (set-hit ∅ xN (treeW θ° v°)))

        IN : FN.CL.ND.In frm₀ bl₀ cK st₀ e₀ m₀ as c θ° (v° , n)
        IN = record { aw = wl ++ we ; eg = eg ; ex = EX ; tv = TV° ; hm = hm ; c1 = proj₁ CT ; cf = proj₂ CT }

        CALL₀ = FN.CL.callRun frm₀ bl₀ cK st₀ e₀ m₀ as c θ° (v° , n) IN k φ ansOf (Once.LinCore.VCode.Arm.TreeWalk.NodeFacts.NF.TV fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG LS θ° hp₀ al₀)
                 Mn TV° (OR.aoT θ° nx (v° , n) U1°) csK
        -- (every node kept: the answer's word the tree's)
        CALL = subst (λ w → Once.LinCore.VCode.Arm.TreeWrite.CopyCallEnd.CCE.Res fmt ans bw {FS} U ncty wordOf ldConst fr Pv frm₀ bl₀ cK st₀ e₀ m₀ (nameOf j) as c w wC k
                              (λ h → VV (φ , h , alF) (ansOf (v° , n)) (w ∷ [])))
                 (CSU.Loop.ansW-all {FS} U ncty wordOf ldConst fr Pv (FN.SC stF) θ° hp₀ al₀ (λ _ _ _ → refl) φ (v° , n)) CALL₀
