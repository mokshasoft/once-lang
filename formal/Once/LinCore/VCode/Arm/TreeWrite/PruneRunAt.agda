-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.PruneRunAt — plan 0.159, the other tree walks, lent prune L6: ★★ THE LENT PRUNE'S
-- FUNCTION RUN AT ITS NAME, OVER A VIEW AND A CORE (`CopyRunAt.CRA.At`'s at a test). The prune's function
-- (`Lowering.TreeWrite.PruneB.pruneBFun`) walks a view `v°` of the walked tree, its ids each once, read at `θ°`; a core
-- run (`CopyCore.MapCore`) whose answer at the view (cut nodes their leftmost nils, `PruneNil.NL.cutP`) is `w`; the call
-- leaves `w` at the kept nodes' copies, in the order they are allocated (`CopyOrder.CO.KOrd`), the heap as it was off the
-- fresh blocks (`WalkSiteL.ListEnd`, `CopyListEnd`): the lent copy's call (`CopyCall.CC.Call`) at the prune's blocks
-- (`PruneBCode.PBC.At`), its visit and root test (`PruneBVisit.PBV.V`), its meaning (`PruneBMeaning.PBM`). The lent
-- prune's run (`FnRunPruneB`) its instance.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_; _≤_; _<_; z≤n; s≤s; _<ᵇ_)
import Data.Nat
import Data.Nat.Properties
open import Data.List using (List; []; _∷_; _++_; length; upTo)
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
open import Once.Memory.HeapAddress using (HeapLocation)

module Once.LinCore.VCode.Arm.TreeWrite.PruneRunAt (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (LTy; One; Defs; LTm; Tm; LF∙; μt; Kone; _⊕f_; _⊗t_)
open import Once.LinCore.Image.Universe fmt bw using (univ; module ProgramW)
open import Once.LinCore.Core.Values fmt bw using (MV; Id; mone; mmu; minr)
open import Once.LinCore.Events.Semantics fmt ans bw using (cnt)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VCode; module VFun; vcall; vblock; _⨾_; ret; module Step; module Machine)
open import Once.LinCore.Lower fmt bw using (nameOf)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (kidsOf)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.VCode.Arm.Walk.CoreRun fmt ans bw using (NotFn)
open import Once.LinCore.VCode.Arm.Walk.Assign fmt ans bw using (occ)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat)
open import Once.LinCore.VCode.Arm.TreeWalk.CoverSum fmt ans bw using (wCT)
open import Once.LinCore.VCode.Arm.TreeWalk.SumSem fmt ans bw using (module SM)
open import Once.LinCore.VCode.Arm.TreeWalk.Visited fmt ans bw using (module TCs)
open import Once.LinCore.VCode.Arm.TreeWrite.MapSem fmt ans bw using (noAns)
open import Once.LinCore.VCode.Arm.TreeWrite.RenTree fmt ans bw using (in-occ)
open import Once.LinCore.VCode.Arm.TreeWrite.PruneView fmt ans bw using (occ-uniq)
open import Once.LinCore.VCode.Arm.TreeWrite.CopyOrder fmt ans bw using (module CO)
open import Once.LinCore.CoreOpt.NormaliseSound fmt ans bw using (Mt)
open import Once.LinCore.VCode.Arm.TreeWrite.CoreRun fmt ans bw using (σT; layInT)
open import Once.LinCore.VCode.Arm.TreeWrite.CopyCore fmt ans bw using (MapCore; module MapCore)
open import Once.LinCore.VCode.Arm.TreeWrite.CoverRead fmt ans bw using (module CR)
open import Once.LinCore.VCode.Arm.TreeWrite.CopySetup fmt ans bw using (module CSU)
open import Once.LinCore.VCode.Arm.TreeWrite.PruneNil fmt ans bw using (module NL)
import Once.LinCore.VCode.Arm.TreeWrite.CoverPrune
import Once.LinCore.VCode.Arm.TreeWrite.PruneCore
import Once.LinCore.VCode.Arm.TreeWrite.PruneBCode
import Once.LinCore.VCode.Arm.TreeWrite.PruneBVisit
import Once.LinCore.VCode.Arm.TreeWrite.PruneBMeaning
import Once.LinCore.VCode.Arm.TreeWrite.CopyAlloc
import Once.LinCore.VCode.Arm.TreeWrite.CopyCall
import Once.LinCore.VCode.Arm.TreeWrite.CopyOut
import Once.LinCore.VCode.Arm.TreeWrite.CopyCallNode
import Once.LinCore.VCode.Arm.TreeWrite.CopyListEnd
import Once.LinCore.VCode.Arm.TreeWalk.Visited
import Once.LinCore.VCode.Arm.TreeWalk.Pushes
import Once.LinCore.VCode.Arm.Recursion.Expr
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Sim.Words
import Once.LinCore.VCode.Sim.Step.WalkSiteL
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Trace.Residue
import Once.LinCore.Words

private
  -- (a layer of no children where the node has more than one)
  no-kids : ∀ k → k ≡ 0 → (1 <ᵇ k) ≡ true → ⊥
  no-kids .0 refl ()

module PRA {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
           (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
           (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
           (Pv : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Once.LinCore.Words fmt ans bw using (module Rel)
  open Rel {FS} U wordOf using (W)
  open Lowering U ncty using (module TreeWrite)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; module Mem; set; sets; gets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (findFn; ∅; susp; blockAt; stepsS; vstate)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr Pv using (Tr)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-hit; sets-miss)
  open Once.LinCore.VCode.Sim.Words.VRelW fmt ans bw {FS} U wordOf using (VV)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf using (Ctr)
  open Once.LinCore.VCode.Sim.Step.WalkSiteL.WSL fmt ans bw {FS} ds f ldConst fr wordOf Pv using (ListEnd)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (LitOK)
  open Once.LinCore.VCode.Arm.Recursion.Expr.EX fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (OpC; plainE)
  open Once.LinCore.VCode.Arm.TreeWrite.CopyAlloc.CA fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (bumpN)
  open Once.LinCore.VCode.Arm.TreeWrite.CopyListEnd.CLE fmt ans bw {FS} ds f ldConst fr wordOf Pv using (module Place; listEnd)
  module CovP = Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.CP.CovP
  open CSU {FS} U ncty wordOf ldConst fr Pv using (CCode; CSetup)

  -- ★★ THE PRUNE'S FUNCTION'S RUN at its name, over a view and a core
  module At (lok : LitOK) (oV : OpC) {Γ′} {ds′ : Defs Γ′} {E X G} {alg : Tm Γ′ E X (μt (Kone ⊕f G))} (x : ℕ)
            (CP : Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.CP.CovP fmt ans bw U ncty ds′ G alg x false)
            (nA : NotFn (μt (Kone ⊕f G))) {E′} {e : MV E′}
            (M : MapCore (CovP.fG CP) e (CR.CovR.c (Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.CP.ofP fmt ans bw U ncty CP)))
            (nodeC : ∀ i pv nv → Mt (σT (layInT (CovP.fG CP) 0 (MapCore.yOf M pv nv))) (CovP.c CP) (μt (Kone ⊕f G))
                                    (MapCore.run M (mmu i (minr pv)) nv))
            (j : ℕ)
            (plWB : all (λ w → plainE (proj₂ w)) (TreeWrite.words x (wCT G) (CovP.p CP) (CovP.qs CP) (CovP.fs CP)) ≡ true)
            (tpl : plainE (CovP.t CP) ≡ true)
            (fF : findFn Pv (e-fn (nameOf j))
                  ≡ just (TreeWrite.PruneB.pruneBFun x (wCT G) (CovP.p CP) (CovP.qs CP) (CovP.fs CP) (CovP.t CP) (CovP.inr CP)
                            j (x ∷ upTo x) (CovP.rs CP) (CovP.rg CP) (CovP.ts CP) (CovP.g CP) (CovP.is CP , CovP.fr CP))) where
    T : LTy
    T = μt (Kone ⊕f G)
    C : CR.CovR U ncty G x
    C = Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.CP.ofP fmt ans bw U ncty CP
    fG : Flat G
    fG = CovP.fG CP
    wC : ℕ
    wC = wCT G
    ps : List ℕ
    ps = x ∷ upTo x
    -- (the prune's blocks, meaning and visit named through their modules, never applied here: a module applied copies
    -- every module it applies in turn, and the copies' types are what the interface instantiates)
    F : VFun ℕ
    F = Once.LinCore.VCode.Arm.TreeWrite.PruneBCode.PBC.At.F fmt ans bw {FS} U ncty wordOf ldConst fr Pv x CP nA M nodeC lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) j ps
    Cd : CCode
    Cd = Once.LinCore.VCode.Arm.TreeWrite.PruneBCode.PBC.At.Cd fmt ans bw {FS} U ncty wordOf ldConst fr Pv x CP nA M nodeC lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) j ps
    SC : ∀ st → CSetup Cd (fr F) (VFun.blocks F) st
    SC = Once.LinCore.VCode.Arm.TreeWrite.PruneBCode.PBC.At.SC fmt ans bw {FS} U ncty wordOf ldConst fr Pv x CP nA M nodeC lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) j ps
    afterL : ℕ
    afterL = Once.LinCore.VCode.Arm.TreeWrite.PruneBCode.PBC.At.K.afterL fmt ans bw {FS} U ncty wordOf ldConst fr Pv x CP nA M nodeC lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) j ps
    LS = Once.LinCore.VCode.Arm.TreeWrite.PruneBMeaning.PBM.CAp.LS fmt ans bw {FS} U ncty wordOf ldConst fr Pv x CP nA M nodeC
    ansOf : MV T × ℕ → MV T
    ansOf = Once.LinCore.VCode.Arm.TreeWrite.PruneBMeaning.PBM.CAp.ansOf fmt ans bw {FS} U ncty wordOf ldConst fr Pv x CP nA M nodeC
    open TCs fG using (cs)
    open Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ fmt ans bw {FS} U ncty wordOf ldConst fr Pv {G} using (treeW; kid-word)

    csK : ∀ pv nv → TCs.csL fG fG pv ≡ TCs.css fG (SM.LayerSem.kidsN LS pv nv)
    csK pv nv = Once.LinCore.VCode.Arm.TreeWalk.Visited.KC.csL-kids fmt ans bw fG noAns (MapCore.cnt M) e fG pv nv
    kc : ∀ pv nv → ¬ (SM.LayerSem.kidsN LS pv nv ≡ [])
    kc pv nv z = no-kids (length (kidsOf G 0)) (trans (SM.LayerSem.kids-len LS pv nv) (cong length z)) (CR.CovR.kids C)

    -- ★ the call: the lent copy's at the prune's blocks, its visit and its root the test's
    rtestL : ℕ
    rtestL = TreeWrite.PruneB.rtestL x (wCT G) (CovP.p CP) (CovP.qs CP) (CovP.fs CP) (CovP.t CP) (CovP.inr CP)
    rootC : VCode ℕ
    rootC = TreeWrite.PruneB.test x (wCT G) (CovP.p CP) (CovP.qs CP) (CovP.fs CP) (CovP.t CP) (CovP.inr CP) (CovP.rs CP) (CovP.rg CP) 0 (TreeWrite.PruneB.rcutL x (wCT G) (CovP.p CP) (CovP.qs CP) (CovP.fs CP) (CovP.t CP) (CovP.inr CP))
    br : blockAt (VFun.blocks F) rtestL ≡ just (vblock [] rootC)
    br = trans (cong (blockAt (VFun.blocks F)) (sym (Data.Nat.Properties.+-identityʳ (suc afterL)))) (Once.LinCore.VCode.Arm.TreeWrite.PruneBCode.PBC.At.B.bmore fmt ans bw {FS} U ncty wordOf ldConst fr Pv x CP nA M nodeC lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) j ps [] 0)
    -- (the visit and the root test, named: a lambda as a module argument is compared by eta-expanding it)
    vrF : ∀ st θ hp₀ al₀ {B} φ ansOf Good alF Mn csK M N₀ NF
        → Once.LinCore.VCode.Arm.TreeWrite.CopyOut.CO.Run.At.VRun fmt ans bw {FS} U ncty wordOf ldConst fr Pv (SC st) θ hp₀ al₀ {B} φ ansOf Good alF Mn csK M N₀ NF
    vrF st θ₁ hp₁ al₁ φ₁ ansOf₁ Good₁ alF₁ Mn₁ csK₁ M₁ N₀ NF = Once.LinCore.VCode.Arm.TreeWrite.PruneBVisit.PBV.V.visit fmt ans bw {FS} U ncty wordOf ldConst fr Pv x CP nA M nodeC lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) j ps st tpl θ₁ hp₁ al₁ φ₁ ansOf₁ Good₁ alF₁ Mn₁ csK₁ M₁ N₀ NF
    rrF : ∀ st θ hp₀ al₀ {B} φ ansOf Good alF Mn csK M N₀ NF
        → Once.LinCore.VCode.Arm.TreeWrite.CopyOut.CO.Run.At.VRunAt fmt ans bw {FS} U ncty wordOf ldConst fr Pv (SC st) θ hp₀ al₀ {B} φ ansOf Good alF Mn csK M N₀ NF
                             rootC (Once.LinCore.VCode.Arm.TreeWrite.CopyCallNode.CCN.startOf fmt ans bw {FS} U ncty wordOf ldConst fr Pv Cd) (ret (CCode.x Cd ∷ []))
    rrF st θ₁ hp₁ al₁ φ₁ ansOf₁ Good₁ alF₁ Mn₁ csK₁ M₁ N₀ NF = Once.LinCore.VCode.Arm.TreeWrite.PruneBVisit.PBV.V.root fmt ans bw {FS} U ncty wordOf ldConst fr Pv x CP nA M nodeC lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) j ps st tpl θ₁ hp₁ al₁ φ₁ ansOf₁ Good₁ alF₁ Mn₁ csK₁ M₁ N₀ NF

    -- (the parameter `x` none of the names below it)
    UP : All (λ d → ¬ x ≡ d) (upTo x)
    UP = Data.List.Relation.Unary.All.map (λ lt′ e′ → Data.Nat.Properties.<-irrefl (sym e′) lt′) (Data.List.Relation.Unary.All.Properties.all-upTo x)

    runAt : ∀ frm₀ bl₀ cK st₀ e₀ m₀ as c (wl we : List W) (θ θ° : Id → ℕ) (v° w : MV T) n
          → gets e₀ as ≡ just (wl ++ we)
          → VV (θ° , LocState.heapMem (Mem.loc m₀) , Mem.alloc m₀) v° wl
          → Ctr (Mem.alloc m₀)
          → (∀ i → cnt v° i ≤ 1)
          → LocState.halted (Mem.loc m₀) ≡ false
          → ansOf (v° , n) ≡ w
          → Σ ℕ λ N → Σ Mem λ m′ → Σ W λ wR → stepsS Pv N (vstate frm₀ bl₀ (vcall (nameOf j) as (c ∷ []) ⨾ cK) e₀ m₀ st₀)
               ≡ vstate frm₀ bl₀ cK (set e₀ c wR) m′ st₀
               × ListEnd m₀ m′ θ mone n w wR
               × Tr N (vstate frm₀ bl₀ (vcall (nameOf j) as (c ∷ []) ⨾ cK) e₀ m₀ st₀)
    runAt frm₀ bl₀ cK st₀ e₀ m₀ as c wl we θ θ° v° w n eg vT° CT U1v hm ANS =
      listEnd (Once.LinCore.VCode.Arm.TreeWrite.CopyCall.CC.Call.callRun fmt ans bw {FS} U ncty wordOf ldConst fr Pv Cd F (nameOf j) fF afterL rtestL refl (Once.LinCore.VCode.Arm.TreeWrite.PruneBCode.PBC.At.B.b0 fmt ans bw {FS} U ncty wordOf ldConst fr Pv x CP nA M nodeC lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) j ps []) (Once.LinCore.VCode.Arm.TreeWrite.PruneBCode.PBC.At.B.ba fmt ans bw {FS} U ncty wordOf ldConst fr Pv x CP nA M nodeC lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) j ps []) (Once.LinCore.VCode.Arm.TreeWrite.PruneBCode.PBC.At.B.be fmt ans bw {FS} U ncty wordOf ldConst fr Pv x CP nA M nodeC lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) j ps []) SC rootC br vrF rrF frm₀ bl₀ cK st₀ e₀ m₀ as c θ° (v° , n) IN k φ ansOf Good Mn gd ((CO.KOrd.aoT {FS} U ncty wordOf ldConst fr Pv (SC stF) θ° hp₀ al₀ csK kc) θ° nx (v° , n) (Place.U1° fG θ θ° φ v° w nx k ((CO.KOrd.ord {FS} U ncty wordOf ldConst fr Pv (SC stF) θ° hp₀ al₀ csK kc) (v° , n)) TV° U1v ((CO.KOrd.occ-ord≤ {FS} U ncty wordOf ldConst fr Pv (SC stF) θ° hp₀ al₀ csK kc) (v° , n)) ((CO.KOrd.φ-off {FS} U ncty wordOf ldConst fr Pv (SC stF) θ° hp₀ al₀ csK kc) θ° nx (v° , n)) ((CO.KOrd.φ-in {FS} U ncty wordOf ldConst fr Pv (SC stF) θ° hp₀ al₀ csK kc) θ° nx (v° , n)) ((CO.KOrd.φ-inj {FS} U ncty wordOf ldConst fr Pv (SC stF) θ° hp₀ al₀ csK kc) θ° nx (v° , n)))) csK)
              ANS (Place.Copied.injW fG θ θ° φ v° w nx k ((CO.KOrd.ord {FS} U ncty wordOf ldConst fr Pv (SC stF) θ° hp₀ al₀ csK kc) (v° , n)) TV° U1v ((CO.KOrd.occ-ord≤ {FS} U ncty wordOf ldConst fr Pv (SC stF) θ° hp₀ al₀ csK kc) (v° , n)) ((CO.KOrd.φ-off {FS} U ncty wordOf ldConst fr Pv (SC stF) θ° hp₀ al₀ csK kc) θ° nx (v° , n)) ((CO.KOrd.φ-in {FS} U ncty wordOf ldConst fr Pv (SC stF) θ° hp₀ al₀ csK kc) θ° nx (v° , n)) ((CO.KOrd.φ-inj {FS} U ncty wordOf ldConst fr Pv (SC stF) θ° hp₀ al₀ csK kc) θ° nx (v° , n)) copied) (Place.Copied.plc fG θ θ° φ v° w nx k ((CO.KOrd.ord {FS} U ncty wordOf ldConst fr Pv (SC stF) θ° hp₀ al₀ csK kc) (v° , n)) TV° U1v ((CO.KOrd.occ-ord≤ {FS} U ncty wordOf ldConst fr Pv (SC stF) θ° hp₀ al₀ csK kc) (v° , n)) ((CO.KOrd.φ-off {FS} U ncty wordOf ldConst fr Pv (SC stF) θ° hp₀ al₀ csK kc) θ° nx (v° , n)) ((CO.KOrd.φ-in {FS} U ncty wordOf ldConst fr Pv (SC stF) θ° hp₀ al₀ csK kc) θ° nx (v° , n)) ((CO.KOrd.φ-inj {FS} U ncty wordOf ldConst fr Pv (SC stF) θ° hp₀ al₀ csK kc) θ° nx (v° , n)) copied)
      where
        hp₀ : HeapLocation → Maybe W
        hp₀ = LocState.heapMem (Mem.loc m₀)
        al₀ : AllocState {FS}
        al₀ = Mem.alloc m₀
        nx : ℕ
        nx = AllocState.next-heap-ref al₀
        stF : List (Machine.Susp {FS} {ℕ} Data.Nat._≟_ ldConst fr)
        stF = susp frm₀ bl₀ e₀ cK (c ∷ []) ∷ st₀
        KW : wl ≡ treeW θ° v° ∷ []
        KW = kid-word vT°
        TV° : VV (θ° , hp₀ , al₀) v° (treeW θ° v° ∷ [])
        TV° = subst (VV (θ° , hp₀ , al₀) v°) KW vT°

        -- ★ the kept nodes' copies: their order
        φ : Id → ℕ
        φ = (CO.KOrd.φOf {FS} U ncty wordOf ldConst fr Pv (SC stF) θ° hp₀ al₀ csK kc) θ° nx (v° , n)
        k : ℕ
        k = (CO.KOrd.kN {FS} U ncty wordOf ldConst fr Pv (SC stF) θ° hp₀ al₀ csK kc) (v° , n)


        -- ★ what the copy's writes mean
        alF : AllocState {FS}
        alF = bumpN wC k al₀
        Good : MV T × ℕ → Set
        Good = Once.LinCore.VCode.Arm.TreeWrite.PruneBMeaning.PBM.At.Good fmt ans bw {FS} U ncty wordOf ldConst fr Pv x CP nA M nodeC lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) j ps plWB stF θ° hp₀ al₀
        Mn : CSU.Loop.CMeaning {FS} U ncty wordOf ldConst fr Pv (SC stF) θ° hp₀ al₀ φ ansOf Good alF
        Mn = Once.LinCore.VCode.Arm.TreeWrite.PruneBMeaning.PBM.At.Mean.meaningN fmt ans bw {FS} U ncty wordOf ldConst fr Pv x CP nA M nodeC lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) j ps plWB stF θ° hp₀ al₀ φ alF (Place.φ0 fG θ θ° φ v° w nx k ((CO.KOrd.ord {FS} U ncty wordOf ldConst fr Pv (SC stF) θ° hp₀ al₀ csK kc) (v° , n)) TV° U1v ((CO.KOrd.occ-ord≤ {FS} U ncty wordOf ldConst fr Pv (SC stF) θ° hp₀ al₀ csK kc) (v° , n)) ((CO.KOrd.φ-off {FS} U ncty wordOf ldConst fr Pv (SC stF) θ° hp₀ al₀ csK kc) θ° nx (v° , n)) ((CO.KOrd.φ-in {FS} U ncty wordOf ldConst fr Pv (SC stF) θ° hp₀ al₀ csK kc) θ° nx (v° , n)) ((CO.KOrd.φ-inj {FS} U ncty wordOf ldConst fr Pv (SC stF) θ° hp₀ al₀ csK kc) θ° nx (v° , n))) (Place.φ1 fG θ θ° φ v° w nx k ((CO.KOrd.ord {FS} U ncty wordOf ldConst fr Pv (SC stF) θ° hp₀ al₀ csK kc) (v° , n)) TV° U1v ((CO.KOrd.occ-ord≤ {FS} U ncty wordOf ldConst fr Pv (SC stF) θ° hp₀ al₀ csK kc) (v° , n)) ((CO.KOrd.φ-off {FS} U ncty wordOf ldConst fr Pv (SC stF) θ° hp₀ al₀ csK kc) θ° nx (v° , n)) ((CO.KOrd.φ-in {FS} U ncty wordOf ldConst fr Pv (SC stF) θ° hp₀ al₀ csK kc) θ° nx (v° , n)) ((CO.KOrd.φ-inj {FS} U ncty wordOf ldConst fr Pv (SC stF) θ° hp₀ al₀ csK kc) θ° nx (v° , n))) csK
        gd : Good (v° , n)
        gd = TV° , occ-uniq (cs v°) (Place.U1° fG θ θ° φ v° w nx k ((CO.KOrd.ord {FS} U ncty wordOf ldConst fr Pv (SC stF) θ° hp₀ al₀ csK kc) (v° , n)) TV° U1v ((CO.KOrd.occ-ord≤ {FS} U ncty wordOf ldConst fr Pv (SC stF) θ° hp₀ al₀ csK kc) (v° , n)) ((CO.KOrd.φ-off {FS} U ncty wordOf ldConst fr Pv (SC stF) θ° hp₀ al₀ csK kc) θ° nx (v° , n)) ((CO.KOrd.φ-in {FS} U ncty wordOf ldConst fr Pv (SC stF) θ° hp₀ al₀ csK kc) θ° nx (v° , n)) ((CO.KOrd.φ-inj {FS} U ncty wordOf ldConst fr Pv (SC stF) θ° hp₀ al₀ csK kc) θ° nx (v° , n)))

        -- ★ an answer's id placed live: a kept node's, copied
        copied : ∀ i → 1 ≤ cnt w i → 1 ≤ φ i → 1 ≤ occ i ((CO.KOrd.ord {FS} U ncty wordOf ldConst fr Pv (SC stF) θ° hp₀ al₀ csK kc) (v° , n))
        copied i hi q = in-occ ((CO.KOrd.ord {FS} U ncty wordOf ldConst fr Pv (SC stF) θ° hp₀ al₀ csK kc) (v° , n))
                          ((CO.kin-ord {FS} U ncty wordOf ldConst fr Pv (SC stF) θ° hp₀ al₀) (suc (SM.sz fG v°)) (v° , n) ((CO.KOrd.fu {FS} U ncty wordOf ldConst fr Pv (SC stF) θ° hp₀ al₀ csK kc) (v° , n)) (Once.LinCore.VCode.Arm.TreeWrite.PruneBMeaning.PBM.At.Mean.cells fmt ans bw {FS} U ncty wordOf ldConst fr Pv x CP nA M nodeC lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) j ps plWB stF θ° hp₀ al₀ φ alF (Place.φ0 fG θ θ° φ v° w nx k ((CO.KOrd.ord {FS} U ncty wordOf ldConst fr Pv (SC stF) θ° hp₀ al₀ csK kc) (v° , n)) TV° U1v ((CO.KOrd.occ-ord≤ {FS} U ncty wordOf ldConst fr Pv (SC stF) θ° hp₀ al₀ csK kc) (v° , n)) ((CO.KOrd.φ-off {FS} U ncty wordOf ldConst fr Pv (SC stF) θ° hp₀ al₀ csK kc) θ° nx (v° , n)) ((CO.KOrd.φ-in {FS} U ncty wordOf ldConst fr Pv (SC stF) θ° hp₀ al₀ csK kc) θ° nx (v° , n)) ((CO.KOrd.φ-inj {FS} U ncty wordOf ldConst fr Pv (SC stF) θ° hp₀ al₀ csK kc) θ° nx (v° , n))) (Place.φ1 fG θ θ° φ v° w nx k ((CO.KOrd.ord {FS} U ncty wordOf ldConst fr Pv (SC stF) θ° hp₀ al₀ csK kc) (v° , n)) TV° U1v ((CO.KOrd.occ-ord≤ {FS} U ncty wordOf ldConst fr Pv (SC stF) θ° hp₀ al₀ csK kc) (v° , n)) ((CO.KOrd.φ-off {FS} U ncty wordOf ldConst fr Pv (SC stF) θ° hp₀ al₀ csK kc) θ° nx (v° , n)) ((CO.KOrd.φ-in {FS} U ncty wordOf ldConst fr Pv (SC stF) θ° hp₀ al₀ csK kc) θ° nx (v° , n)) ((CO.KOrd.φ-inj {FS} U ncty wordOf ldConst fr Pv (SC stF) θ° hp₀ al₀ csK kc) θ° nx (v° , n))) (v° , n) gd i (subst (λ z → 1 ≤ cnt z i) (sym ANS) hi) q))

        -- ★ the call's words: the view's tree's the parameter `x`'s
        EX : sets ∅ ps (wl ++ we) x ≡ just (treeW θ° v°)
        EX = trans (cong (λ ws → sets ∅ ps (ws ++ we) x) KW) (trans (sets-miss (set ∅ x (treeW θ° v°)) (upTo x) we x UP) (set-hit ∅ x (treeW θ° v°)))
        IN : Once.LinCore.VCode.Arm.TreeWrite.CopyCall.CC.Call.ND.In fmt ans bw {FS} U ncty wordOf ldConst fr Pv Cd F (nameOf j) fF afterL rtestL refl (Once.LinCore.VCode.Arm.TreeWrite.PruneBCode.PBC.At.B.b0 fmt ans bw {FS} U ncty wordOf ldConst fr Pv x CP nA M nodeC lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) j ps []) (Once.LinCore.VCode.Arm.TreeWrite.PruneBCode.PBC.At.B.ba fmt ans bw {FS} U ncty wordOf ldConst fr Pv x CP nA M nodeC lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) j ps []) (Once.LinCore.VCode.Arm.TreeWrite.PruneBCode.PBC.At.B.be fmt ans bw {FS} U ncty wordOf ldConst fr Pv x CP nA M nodeC lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) j ps []) SC rootC br vrF rrF frm₀ bl₀ cK st₀ e₀ m₀ as c θ° (v° , n)
        IN = record { aw = wl ++ we ; eg = eg ; ex = EX ; tv = TV° ; hm = hm ; c1 = proj₁ CT ; cf = proj₂ CT }
