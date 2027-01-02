-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.CallAnswer — plan 0.159, 4c: ★★ A LENT WALK'S CALL, ITS ANSWER THE CALLER'S. The call
-- (`CopyCall.CC.Call`) over any code, setup, visit and root, at any meaning of the kept nodes' copies
-- (`CopySetup.CMeaning`): the copies placed in the order they are allocated (`CopyOrder.CO.KOrd`), the answer related
-- at them, every other id where the caller has it (`CopyListEnd.CLE.Place`, `WalkSiteL.ListEnd`). Stated at VARIABLES:
-- the copy's (`CopyRunAt`) and the prune's (`PruneRunAt`) runs are its instances, their blocks met here never.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _≤_)
import Data.Nat
import Data.Nat.Properties
import Data.Bool.Base
open import Data.List using (List; []; _∷_; _++_; upTo)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All
import Data.List.Relation.Unary.All.Properties
open import Data.Maybe.Base using (Maybe; just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary.Negation.Core using (¬_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.Spec.Name using (CanonicalName)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState; AllocState; module AllocState)
open import Once.CCC.Label using (e-fn)
open import Once.Memory.HeapAddress using (HeapLocation)

module Once.LinCore.VCode.Arm.TreeWrite.CallAnswer (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; μt; Kone; _⊕f_)
open import Once.LinCore.Image.Universe fmt bw using (univ; module ProgramW)
open import Once.LinCore.Core.Values fmt bw using (MV; Id; mone)
open import Once.LinCore.Events.Semantics fmt ans bw using (cnt)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VCode; module VFun; vcall; vblock; vpop; vfits; brt; _⨾_; ret; module Step; module Machine)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.VCode.Arm.Walk.Assign fmt ans bw using (occ)
open import Once.LinCore.VCode.Arm.TreeWalk.SumSem fmt ans bw using (module SM)
open import Once.LinCore.VCode.Arm.TreeWalk.Visited fmt ans bw using (module TCs)
open import Once.LinCore.VCode.Arm.TreeWrite.RenTree fmt ans bw using (in-occ)
open import Once.LinCore.VCode.Arm.TreeWrite.CopyOrder fmt ans bw using (module CO)
open import Once.LinCore.VCode.Arm.TreeWrite.CopySetup fmt ans bw using (module CSU)
import Once.LinCore.VCode.Arm.TreeWrite.CopyAlloc
import Once.LinCore.VCode.Arm.TreeWrite.CopyCall
import Once.LinCore.VCode.Arm.TreeWrite.CopyOut
import Once.LinCore.VCode.Arm.TreeWrite.CopyCallNode
import Once.LinCore.VCode.Arm.TreeWrite.CopyListEnd
import Once.LinCore.VCode.Arm.TreeWalk.Pushes
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Sim.Words
import Once.LinCore.VCode.Sim.Step.WalkSiteL
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Trace.Residue
import Once.LinCore.Words

module CAN {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
           (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
           (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
           (Pv : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Once.LinCore.Words fmt ans bw using (module Rel)
  open Rel {FS} U wordOf using (W)
  open Lowering U ncty using (module TreeNames)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; module Mem; set; sets; gets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (Susp; findFn; ∅; susp; blockAt; stepsS; vstate)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr Pv using (Tr)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-hit; sets-miss)
  open Once.LinCore.VCode.Sim.Words.VRelW fmt ans bw {FS} U wordOf using (VV)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf using (Ctr)
  open Once.LinCore.VCode.Sim.Step.WalkSiteL.WSL fmt ans bw {FS} ds f ldConst fr wordOf Pv using (ListEnd)
  open Once.LinCore.VCode.Arm.TreeWrite.CopyAlloc.CA fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (bumpN)
  open Once.LinCore.VCode.Arm.TreeWrite.CopyListEnd.CLE fmt ans bw {FS} ds f ldConst fr wordOf Pv using (module Place; listEnd)
  open Once.LinCore.VCode.Arm.TreeWrite.CopyCallNode.CCN fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (startOf)
  open CSU {FS} U ncty wordOf ldConst fr Pv using (CCode; module CCode; CSetup; module Loop)

  module At (C : CCode) (F : VFun ℕ) (g : CanonicalName) (fF : findFn Pv (e-fn g) ≡ just F) (afterL rootL : ℕ)
            (eF : VFun.entry F ≡ brt (CCode.x C) afterL [] rootL [])
            (b0 : blockAt (VFun.blocks F) 0 ≡ just (vblock [] (startOf C)))
            (ba : blockAt (VFun.blocks F) afterL ≡ just (vblock [] (ret (CCode.x C ∷ []))))
            (be : blockAt (VFun.blocks F) (CCode.endL C) ≡ just (vblock [] (vpop (TreeNames.acc (CCode.x C)) ⨾ vfits ⨾ ret (TreeNames.acc (CCode.x C) ∷ []))))
            (SC : ∀ st → CSetup C (fr F) (VFun.blocks F) st)
            (rootC : VCode ℕ) (br : blockAt (VFun.blocks F) rootL ≡ just (vblock [] rootC))
            (vr : ∀ st θ hp₀ al₀ {B} φ ansOf Good alF Mn csK M N₀ NF
                  → Once.LinCore.VCode.Arm.TreeWrite.CopyOut.CO.Run.At.VRun fmt ans bw {FS} U ncty wordOf ldConst fr Pv (SC st) θ hp₀ al₀ {B} φ ansOf Good alF Mn csK M N₀ NF)
            (rr : ∀ st θ hp₀ al₀ {B} φ ansOf Good alF Mn csK M N₀ NF
                  → Once.LinCore.VCode.Arm.TreeWrite.CopyOut.CO.Run.At.VRunAt fmt ans bw {FS} U ncty wordOf ldConst fr Pv (SC st) θ hp₀ al₀ {B} φ ansOf Good alF Mn csK M N₀ NF
                      rootC (startOf C) (ret (CCode.x C ∷ [])))
            (eP : VFun.params F ≡ CCode.x C ∷ upTo (CCode.x C)) where
    open CCode C using (x; G; fG; wC; LS)
    open TCs fG using (cs; csL; css)
    open Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ fmt ans bw {FS} U ncty wordOf ldConst fr Pv {G} using (treeW; kid-word)

    T = μt (Kone ⊕f G)

    private
      -- (the parameter `x` none of the names below it)
      UP : All (λ d → ¬ x ≡ d) (upTo x)
      UP = Data.List.Relation.Unary.All.map (λ lt e′ → Data.Nat.Properties.<-irrefl (sym e′) lt) (Data.List.Relation.Unary.All.Properties.all-upTo x)

    -- ★★ THE RUN at its name, over a view `v°` of the walked tree, its answer the caller's
    runAt : (csK : ∀ pv nv → csL fG pv ≡ css (SM.LayerSem.kidsN LS pv nv)) (kc : ∀ pv nv → ¬ (SM.LayerSem.kidsN LS pv nv ≡ []))
            (ansOf : MV T × ℕ → MV T) (Good : ∀ st θ hp₀ al₀ → MV T × ℕ → Set)
            (good : ∀ st θ hp₀ al₀ vn → VV (θ , hp₀ , al₀) (proj₁ vn) (treeW θ (proj₁ vn) ∷ []) → (∀ i → occ i (cs (proj₁ vn)) ≤ 1) → Good st θ hp₀ al₀ vn)
            (mean : ∀ st θ hp₀ al₀ φ alF → (∀ i → θ i ≡ 0 → φ i ≡ 0) → (∀ i → 1 ≤ φ i → 1 ≤ θ i)
                  → Loop.CMeaning (SC st) θ hp₀ al₀ φ ansOf (Good st θ hp₀ al₀) alF)
          → ∀ frm₀ bl₀ cK st₀ e₀ m₀ as c (wl we : List W) (θ θ° : Id → ℕ) (v° w : MV T) n
          → gets e₀ as ≡ just (wl ++ we)
          → VV (θ° , LocState.heapMem (Mem.loc m₀) , Mem.alloc m₀) v° wl
          → Ctr (Mem.alloc m₀)
          → (∀ i → cnt v° i ≤ 1)
          → LocState.halted (Mem.loc m₀) ≡ Data.Bool.Base.false
          → ansOf (v° , n) ≡ w
          → Σ ℕ λ N → Σ Mem λ m′ → Σ W λ wR → stepsS Pv N (vstate frm₀ bl₀ (vcall g as (c ∷ []) ⨾ cK) e₀ m₀ st₀)
               ≡ vstate frm₀ bl₀ cK (set e₀ c wR) m′ st₀
               × ListEnd m₀ m′ θ mone n w wR
               × Tr N (vstate frm₀ bl₀ (vcall g as (c ∷ []) ⨾ cK) e₀ m₀ st₀)
    runAt csK kc ansOf Good good mean frm₀ bl₀ cK st₀ e₀ m₀ as c wl we θ θ° v° w n eg vT° CT U1v hm ANS =
      listEnd (CL.callRun frm₀ bl₀ cK st₀ e₀ m₀ as c θ° vn IN k φ ansOf (Good stF θ° hp₀ al₀) Mn gd (K.aoT θ° nx vn U1°) csK) ANS injW plc
      where
        vn : MV T × ℕ
        vn = v° , n
        hp₀ : HeapLocation → Maybe W
        hp₀ = LocState.heapMem (Mem.loc m₀)
        al₀ : AllocState {FS}
        al₀ = Mem.alloc m₀
        nx : ℕ
        nx = AllocState.next-heap-ref al₀
        stF : List Susp
        stF = susp frm₀ bl₀ e₀ cK (c ∷ []) ∷ st₀
        KW : wl ≡ treeW θ° v° ∷ []
        KW = kid-word vT°
        TV° : VV (θ° , hp₀ , al₀) v° (treeW θ° v° ∷ [])
        TV° = subst (VV (θ° , hp₀ , al₀) v°) KW vT°

        -- ★ the kept nodes' copies: their order
        module OR = CO {FS} U ncty wordOf ldConst fr Pv (SC stF) θ° hp₀ al₀ using (kin-ord; module KOrd)
        module K = OR.KOrd csK kc using (aoT; φOf; kN; ord; occ-ord≤; φ-off; φ-in; φ-inj; fu)
        φ : Id → ℕ
        φ = K.φOf θ° nx vn
        k : ℕ
        k = K.kN vn
        module PL = Place fG θ θ° φ v° w nx k (K.ord vn) TV° U1v (K.occ-ord≤ vn) (K.φ-off θ° nx vn) (K.φ-in θ° nx vn) (K.φ-inj θ° nx vn)
          using (U1°; φ0; φ1; module Copied)
        open PL using (U1°)

        -- ★ what the copies' writes mean
        alF : AllocState {FS}
        alF = bumpN wC k al₀
        gd : Good stF θ° hp₀ al₀ vn
        gd = good stF θ° hp₀ al₀ vn TV° U1°
        Mn : Loop.CMeaning (SC stF) θ° hp₀ al₀ φ ansOf (Good stF θ° hp₀ al₀) alF
        Mn = mean stF θ° hp₀ al₀ φ alF PL.φ0 PL.φ1

        -- ★ an answer's id placed live: a kept node's, copied
        copied : ∀ i → 1 ≤ cnt w i → 1 ≤ φ i → 1 ≤ occ i (K.ord vn)
        copied i hi q = in-occ (K.ord vn) (OR.kin-ord (suc (SM.sz fG v°)) vn (K.fu vn)
                          (Loop.CMeaning.mc-cells Mn vn gd i (subst (λ z → 1 ≤ cnt z i) (sym ANS) hi) q))
        open PL.Copied copied using (injW; plc)

        -- ★ the call's words: the view's tree's the parameter `x`'s
        EX : sets ∅ (VFun.params F) (wl ++ we) x ≡ just (treeW θ° v°)
        EX = trans (cong (λ ps → sets ∅ ps (wl ++ we) x) eP)
               (trans (cong (λ ws → sets ∅ (x ∷ upTo x) (ws ++ we) x) KW)
                 (trans (sets-miss (set ∅ x (treeW θ° v°)) (upTo x) we x UP) (set-hit ∅ x (treeW θ° v°))))
        module CL = Once.LinCore.VCode.Arm.TreeWrite.CopyCall.CC.Call fmt ans bw {FS} U ncty wordOf ldConst fr Pv C F g fF afterL rootL eF b0 ba be SC rootC br vr rr
          using (callRun; module ND)
        IN : CL.ND.In frm₀ bl₀ cK st₀ e₀ m₀ as c θ° vn
        IN = record { aw = wl ++ we ; eg = eg ; ex = EX ; tv = TV° ; hm = hm ; c1 = proj₁ CT ; cf = proj₂ CT }
