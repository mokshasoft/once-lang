-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.FnPrune — plan 0.159, the other tree walks, prune B P4: ★★ THE OWNED PRUNE'S RUN AT
-- ITS NAME (`FnRunPrune.FRP.PruneFnRun`), `FnRunMap`'s form. The call (`PruneCall.PCl.Run`: a nil root's `nilRun`, a
-- node root's `NodeCall.nodeRun`) leaves the answer at the walked names related (`PruneMeaning.PMI.ansOf`: the kept
-- nodes, a cut node's place its leftmost nil), the marks moved at the tree's blocks only. That answer has the core's
-- shape (`MapAgree.MA.Cut.run-agC` at `cutP`: kept nodes the map's node form, cut ones the cut's nil), its nodes some of
-- the walked tree's (`RelabP.RP.Ids.Count`), each at its own block (`Walk.UniqueSub.uniq-sub`); the core's answer is
-- placed at those blocks (`AnsPlace.AP`) and related there (`MapRen.MR.vv-ren`). The heap written and the marks moved
-- at the walked blocks only, the allocator otherwise as it was (`WalkSiteL.ListEnd`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _<_; z≤n; s≤s)
import Data.Nat
import Data.Nat.Properties
import Data.Empty
open import Data.Bool.Base using (Bool; true; false; not)
import Data.Bool.Base
import Data.Bool.Properties
open import Data.Bool.ListAction using (all)
open import Data.List using (List; []; _∷_; _++_; length; map; upTo)
import Data.List.Properties
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
import Data.List.Relation.Unary.All.Properties
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Membership.Propositional using (_∈_)
import Data.List.Membership.Propositional.Properties
import Data.List.Relation.Binary.Permutation.Propositional
open import Data.Maybe.Base using (Maybe; just)
open import Once.Memory.HeapAddress using (HeapLocation)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (¬_; yes; no; Dec)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; AllocState; module AllocState; LocState; module LocState)
open import Once.CCC.Label using (e-fn)
open import Once.CCC.Machine.SavedFrames using (savedOf)

module Once.LinCore.VCode.Arm.TreeWrite.FnPrune (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Lower fmt bw using (nameOf)
open import Once.LinCore.Image.Universe fmt bw using (univ; module ProgramW)
open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LTm; One; LF∙; μt; Kone; _⊕f_; owns)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mmu; minl; minr; mone; wsz)
open import Once.LinCore.Events.Semantics fmt ans bw using (cnt; er; δ)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; vcall; _⨾_; module Step; module Machine)
open import Once.LinCore.VCode.Arm.TreeWalk.Visited fmt ans bw using (module TCs)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.VCode.Arm.Recursion.Step fmt ans bw using (RecOutW; module RecOutW)
open import Once.LinCore.VCode.Arm.Walk.CoreRun fmt ans bw using (NotFn)
open import Once.LinCore.VCode.Arm.TreeWalk.CoverSum fmt ans bw using (wCT)
open import Once.LinCore.VCode.Arm.TreeWrite.CoverPrune fmt ans bw using (module CP)
open import Once.LinCore.VCode.Arm.TreeWrite.Relab fmt ans bw using (module RL)
open import Once.LinCore.VCode.Arm.TreeWrite.PruneSplit fmt ans bw using (side; keptOf; cutOf)
open import Once.LinCore.VCode.Arm.Walk.Assign fmt ans bw using (occ)
open import Once.LinCore.VCode.Arm.Walk.UniqueSub fmt ans bw using (uniq-sub; occ-in; occ-∈)
import Once.LinCore.VCode.Arm.TreeWrite.FnRunPrune
import Once.LinCore.VCode.Arm.TreeWrite.PruneCall
import Once.LinCore.VCode.Arm.TreeWrite.PruneMeaning
import Once.LinCore.VCode.Arm.TreeWrite.PruneNil
import Once.LinCore.VCode.Arm.TreeWrite.MapAgree
import Once.LinCore.VCode.Arm.TreeWrite.MapMeaning
import Once.LinCore.VCode.Arm.TreeWrite.MapRen
import Once.LinCore.VCode.Arm.TreeWrite.RelabP
import Once.LinCore.VCode.Arm.TreeWrite.Moved
import Once.LinCore.VCode.Arm.TreeWrite.AnsPlace
import Once.LinCore.VCode.Arm.Recursion.Cells
import Once.LinCore.VCode.Arm.TreeWalk.ChainFree
import Once.LinCore.VCode.Arm.TreeWalk.Pushes
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Arm.Recursion.Expr
import Once.LinCore.VCode.Sim.Step.TreeCall
import Once.LinCore.VCode.Sim.Step.WalkSiteL
import Once.LinCore.VCode.Sim.FreeKeepsWords
import Once.LinCore.VCode.Sim.AllocKeepsWords
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Trace.Residue

module FPr {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
           (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
           (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
           (Pv : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; module Mem; set; sets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (findFn; stepsS; vstate; ∅)
  open Rel {FS} U wordOf using (W)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr Pv using (Tr)
  open VRelW {FS} U wordOf using (VV; vv-len; place; vcons; vmuC)
  open Once.LinCore.VCode.Sim.Step.TreeCall.TCall fmt ans bw {FS} ds f ldConst fr wordOf Pv using (TreeFnRun)
  open Once.LinCore.VCode.Sim.Step.WalkSiteL.WSL fmt ans bw {FS} ds f ldConst fr wordOf Pv using (ListEnd; OldOrNew; nxt)
  open Once.LinCore.VCode.Sim.FreeKeepsWords.F fmt ans bw {FS} U wordOf using (Frm)
  open Once.LinCore.VCode.Sim.AllocKeepsWords.F fmt ans bw {FS} U wordOf using (Grow)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (sets-last)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (Cells; module Cells)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (LitOK)
  open Once.LinCore.VCode.Arm.Recursion.Expr.EX fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (OpC)
  open Once.LinCore.VCode.Arm.TreeWrite.FnRunPrune.FRP fmt ans bw {FS} ds f ldConst fr wordOf Pv using (orunP; PruneFnRun)
  open CP U ncty using (CovP; module CovP)

  -- ★★ THE OWNED PRUNE'S RUN at its name
  module Owned (lok : LitOK) (oV : OpC) where

    fnRunPrune : PruneFnRun
    fnRunPrune {ds′ = ds′} {E} {G} {pa} {alg} C nA j (plW , tpl) offP fF frm₀ bl₀ cK st₀ e₀ m₀ as c wsE xw θ e v n wd eg vE vX CLv U1 hm =
      End.res (call v EX TVv UQc MF)
      where
        fG = CovP.fG C
        x = wsz E
        CC = CP.ofP U ncty C
        open Once.LinCore.VCode.Arm.Recursion.Cells.TC fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG using (tids; tids-cnt)
        open Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ fmt ans bw {FS} U ncty wordOf ldConst fr Pv {G} using (treeW; kid-word)
        open Once.LinCore.VCode.Arm.TreeWrite.Moved.MD fmt ans bw U ncty CC using (src; mvs; permK)
        open Once.LinCore.VCode.Arm.TreeWrite.PruneNil.NL fmt ans bw fG using (cutP)
        open Once.LinCore.VCode.Arm.TreeWrite.PruneMeaning.PMI fmt ans bw {FS} U ncty wordOf ldConst fr Pv ds′ pa alg x C nA e
          using (ansOf; ansWAt; module PCm)
        open PCm using (SPL)
        open Once.LinCore.VCode.Arm.TreeWrite.MapRen.MR fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG using (vv-ren)
        open Once.LinCore.VCode.Arm.TreeWrite.PruneCall.PCl fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (Res; module Res)
        open TCs fG using (cs)
        module RunP = Once.LinCore.VCode.Arm.TreeWrite.PruneCall.PCl.Run fmt ans bw {FS} U ncty wordOf ldConst fr Pv ds′ pa alg x C nA e
                        lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) j (upTo x ++ x ∷ []) fF plW tpl offP

        hp₀ = LocState.heapMem (Mem.loc m₀)
        al₀ = Mem.alloc m₀
        ws = wsE ++ xw ∷ []
        w = RecOutW.w (orunP C nA e v n)
        KW : xw ∷ [] ≡ treeW θ v ∷ []
        KW = kid-word vX
        EX : sets ∅ (upTo x ++ x ∷ []) ws x ≡ just (treeW θ v)
        EX = trans (sets-last ∅ (upTo x) wsE x xw (trans (Data.List.Properties.length-upTo x) (sym (vv-len vE))))
                   (cong just (Data.List.Properties.∷-injectiveˡ KW))
        TVv : VV (θ , hp₀ , al₀) v (treeW θ v ∷ [])
        TVv = subst (VV (θ , hp₀ , al₀) v) KW vX

        CS = Once.LinCore.VCode.Arm.TreeWalk.ChainFree.CF.cs-tids fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG v
        SER = Once.LinCore.VCode.Arm.TreeWalk.ChainFree.CF.ser-map fmt ans bw {FS} U ncty wordOf ldConst fr Pv θ (tids v)
        UQv : Unique (map θ (tids v))
        UQv = subst Unique SER (Cells.c-uniq CLv)
        UQc : Unique (map θ (cs v))
        UQc = subst (λ X → Unique (map θ X)) (sym CS) UQv
        MF : All (λ b → AllocState.freed al₀ b ≡ false) (map θ (cs v))
        MF = subst (λ X → All (λ b → AllocState.freed al₀ b ≡ false) (map θ X)) (sym CS)
               (subst (All (λ b → AllocState.freed al₀ b ≡ false)) SER (Data.List.Relation.Unary.All.map proj₂ (Cells.c-live CLv)))
        BELOW : ∀ {b} → b ∈ map θ (cs v) → b < AllocState.next-heap-ref al₀
        BELOW {b} bm = Data.List.Relation.Unary.All.lookup (subst (All (_< AllocState.next-heap-ref al₀)) SER (Cells.c-below CLv))
                         (subst (λ X → b ∈ map θ X) CS bm)

        -- the result's answer, at the walked names
        Qat : MV (μt (Kone ⊕f G)) → (HeapLocation → Maybe W) → (ℕ → Bool) → Set
        Qat v′ h M′ = VV (θ , h , record al₀ { freed = M′ }) (ansOf (v′ , n)) (ansWAt θ (v′ , n) ∷ [])

        -- ★ the call, by the root: a nil returned, a node by its run
        call : ∀ v′ → sets ∅ (upTo x ++ x ∷ []) ws x ≡ just (treeW θ v′) → VV (θ , hp₀ , al₀) v′ (treeW θ v′ ∷ [])
             → Unique (map θ (cs v′)) → All (λ b → AllocState.freed al₀ b ≡ false) (map θ (cs v′))
             → Res frm₀ bl₀ cK st₀ e₀ m₀ (nameOf j) as c (ansWAt θ (v′ , n)) (map θ (cs v′)) (Qat v′)
        call (mmu i₀ (minl mone)) ex tv uq mf = RunP.nilRun frm₀ bl₀ cK st₀ e₀ m₀ as c ws θ i₀ eg ex hm tv
        call (mmu i (minr pv)) ex (vcons {wp = wp} vvp at lb) uq mf =
          RunP.NodeCall.nodeRun frm₀ bl₀ cK st₀ e₀ m₀ as c ws θ eg hm i pv n wp vvp at lb ex uq mf
        call (mmu i (minr pv)) ex (vmuC () _ _ _) uq mf

        -- ★ the answer has the core's shape: kept nodes the map's node form, cut ones the cut's nil
        open Once.LinCore.VCode.Arm.TreeWrite.MapAgree.MA fmt ans bw {FS} U ncty wordOf ldConst fr Pv ds′ pa alg x CC (CovP.nilS C) (CovP.nodeT C) nA e
          using (module Cut)
        open Cut cutP using (run-agC; module ARc)
        open Once.LinCore.VCode.Arm.TreeWrite.MapMeaning.MM fmt ans bw {FS} U ncty wordOf ldConst fr Pv ds′ pa alg x CC (CovP.nilS C) (CovP.nodeT C) nA e
          using (KMt)

        byS : ∀ i pv n′ → Dec (side (SPL i pv n′) ≡ CovP.inr C) → KMt i pv n′ ⊎ ARc.CutF i pv n′
        byS i pv n′ (yes sk) = inj₁ (keptOf (SPL i pv n′) sk)
        byS i pv n′ (no sc)  = inj₂ (_ , cong er (proj₂ (cutOf (SPL i pv n′) sc)) , refl)

        AGP = run-agC (λ i pv n′ → byS i pv n′ (Data.Bool.Properties._≟_ (side (SPL i pv n′)) (CovP.inr C))) v n
        open Once.LinCore.VCode.Arm.TreeWrite.MapRen.MR.Cut fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG src cutP using (ag-relabP; relab-relabP)
        open Once.LinCore.VCode.Arm.TreeWrite.MapRen.MR.P fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG src using (tidsL-layF)

        -- ★ the kept nodes at the answer's names: some of the walked tree's, each at its own block
        u = Once.LinCore.VCode.Arm.TreeWrite.RelabP.RP.relabP fmt ans bw fG src cutP v (er w)
        AGu = ag-relabP v (er w) AGP
        open Once.LinCore.VCode.Arm.TreeWrite.RelabP.RP.Ids fmt ans bw fG src cutP tids (λ i xs → i ∷ xs) (λ i p → cong (i ∷_) (tidsL-layF fG p))
               (λ i q → Data.List.Relation.Binary.Permutation.Propositional.prep i q) mvs permK using (module Count)
        CNT : ∀ k → occ k (tids u) ≤ occ k (tids v)
        CNT = Count.F-relabP≤ (λ i f k → Data.Nat.Properties.+-monoʳ-≤ (δ i k) (f k)) (λ i p k → z≤n) v (er w)
        SUB : ∀ {k} → k ∈ tids u → k ∈ tids v
        SUB {k} m = occ-∈ (tids v) (Data.Nat.Properties.≤-trans (occ-in (tids u) m) (CNT k))
        UQ : Unique (map θ (tids u))
        UQ = uniq-sub θ (tids v) (tids u) UQv CNT

        -- ★ the answer's placement (`AnsPlace`)
        open Once.LinCore.VCode.Arm.TreeWrite.AnsPlace.AP fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG θ v u w AGu SUB UQ U1 using (θ′; MAP; nz0; keep; injW)
        plc : ∀ i → 1 ≤ cnt w i → 1 ≤ θ′ i → OldOrNew θ v (nxt m₀) (θ′ i)
        plc i hh q = let (k , mk , ek) = Once.LinCore.VCode.Arm.TreeWrite.AnsPlace.AP.plc fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG θ v u w AGu SUB UQ U1 i hh q
                     in inj₁ (k , tids-cnt v mk , ek)
        held : ∀ {k} → k ∈ cs v → OldOrNew θ v (nxt m₀) (θ k)
        held {k} mk = inj₁ (k , tids-cnt v (subst (k ∈_) CS mk) , refl)

        module End (R : Res frm₀ bl₀ cK st₀ e₀ m₀ (nameOf j) as c (ansWAt θ (v , n)) (map θ (cs v)) (Qat v)) where
          mF = Res.m′ R
          AL : Mem.alloc mF ≡ record al₀ { freed = Res.M′ R }
          AL = Res.al R

          -- the answer related at its own names, where the call leaves the heap
          VVw : VV (θ′ , LocState.heapMem (Mem.loc mF) , Mem.alloc mF) w (ansWAt θ (v , n) ∷ [])
          VVw = subst (λ al → VV (θ′ , LocState.heapMem (Mem.loc mF) , al) w (ansWAt θ (v , n) ∷ [])) (sym AL)
                  (vv-ren u w AGu MAP nz0
                    (subst (λ z → VV (θ , LocState.heapMem (Mem.loc mF) , record al₀ { freed = Res.M′ R }) z (ansWAt θ (v , n) ∷ []))
                           (sym (relab-relabP v (er w) AGP)) (Res.got R)))

          GR : Grow al₀ al₀
          GR = record { g-next = Data.Nat.Properties.≤-refl ; g-size = λ _ _ → refl ; g-free = λ _ _ → refl }

          FMr : Frm hp₀ (LocState.heapMem (Mem.loc mF)) al₀ (Mem.alloc mF) (map θ (cs v))
          FMr = record { h-miss = λ hl d → Res.off R hl (Data.List.Relation.Unary.All.Properties.All¬⇒¬Any d)
                       ; a-size = λ y → cong (λ al → AllocState.block-size al y) AL
                       ; a-next = cong AllocState.next-heap-ref AL
                       ; a-free = λ y d → trans (cong (λ al → AllocState.freed al y) AL) (Res.mM R y (Data.List.Relation.Unary.All.Properties.All¬⇒¬Any d)) }

          WRT : All (OldOrNew θ v (nxt m₀)) (map θ (cs v))
          WRT = Data.List.Relation.Unary.All.Properties.map⁺ {f = θ} (Data.List.Relation.Unary.All.tabulate {P = λ k → OldOrNew θ v (nxt m₀) (θ k)} held)

          -- past the allocator's counter no walked block: the marks there as they were
          KF : ∀ y → nxt mF ≤ y → AllocState.freed (Mem.alloc mF) y ≡ AllocState.freed al₀ y
          KF y le = trans (cong (λ al → AllocState.freed al y) AL)
                      (Res.mM R y (λ ym → Data.Nat.Properties.<-irrefl refl
                                    (Data.Nat.Properties.≤-trans (BELOW ym) (subst (_≤ y) (cong AllocState.next-heap-ref AL) le))))

          LE : ListEnd m₀ mF θ v n w (ansWAt θ (v , n))
          LE = record { θ′ = θ′ ; al₁ = al₀ ; L = map θ (cs v) ; vv = VVw
                      ; keepθ = keep ; injW = injW ; plc = plc ; gr = GR ; fm = FMr ; wrt = WRT
                      ; hlt = Res.hlt R ; log = Res.log R
                      ; slots = cong AllocState.frame-slots AL ; saved = cong savedOf AL
                      ; kfree′ = KF }

          res : Σ ℕ λ N → Σ Mem λ m′ → Σ W λ wR → stepsS Pv N (vstate frm₀ bl₀ (vcall (nameOf j) as (c ∷ []) ⨾ cK) e₀ m₀ st₀)
                  ≡ vstate frm₀ bl₀ cK (set e₀ c wR) m′ st₀
                  × ListEnd m₀ m′ θ v n w wR
                  × Tr N (vstate frm₀ bl₀ (vcall (nameOf j) as (c ∷ []) ⨾ cK) e₀ m₀ st₀)
          res = Res.N R , Res.m′ R , ansWAt θ (v , n) , Res.run R , LE , Res.tr R
