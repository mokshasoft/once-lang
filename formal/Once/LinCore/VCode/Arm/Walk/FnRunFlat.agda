-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson
------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Walk.FnRunFlat — plan 0.159, FLATTEN B F3(d) O6: ★★ THE OWNED TREE ACCUMULATOR WALK'S RUN AT
-- ITS NAME (`Sim.Step.WalkSiteL.WalkFnRunG` at `G = TREE int`, its cells `tids`), the owned flatten. Its entry is
-- `AccWalkCode.fn`'s tree walk, owned (`CoverTree.CT.walkTO`, `accTO′`). Its call is
-- `Arm.Walk.TreeCall.TC.CallO.CGO.callRunG`: each node freed when taken, a fresh cell for it, in the walk's order, the
-- tree's words right to left (`TreeTake.TT.wordsT`, `wordsT-map`); the tree's cells apart (`TreeBody.TB.STo`, from
-- the cells' facts: `st-eq`). The core's run is `Arm.Walk.CoreRunT.InductionT.siteRun`. The end is the lent
-- flatten's with the freed nodes (`Arm.Walk.EndFresh.EF.endFreshF` at `revIn v`, `L₀` the walk's frees: the old top's
-- blocks, below the counter, off the accumulator's cells).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; z≤n; s≤s)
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
open import Data.Bool.Base using (true; false)
open import Data.Sum.Base using (inj₁)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
import Data.List.Membership.Propositional.Properties
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary.Negation.Core using (¬_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit; int)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState; AllocState; module AllocState)
open import Once.CCC.Label using (e-fn)

module Once.LinCore.VCode.Arm.Walk.FnRunFlat (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; Tm; LF∙; μt; Fn; many; owns; _⊗f_; Kb; Idf)
open import Once.LinCore.CoreOpt.Recognise.MonoidInversion fmt using (LIST)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Image.Machine fmt bw
open import Once.LinCore.Image.Universe fmt bw using (allK; univ; module ProgramW)
open import Once.LinCore.Core.Values fmt bw using (MV; mpair; mone; mmu; minl; minr; Id; wsz)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; module Step; module Machine)
open import Once.LinCore.Events.Semantics fmt ans bw using (cnt)
open import Once.LinCore.VCode.Arm.Monoid.Segment fmt ans bw using (ids)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (f-id; f-b; f-pair)
open import Once.LinCore.Lower fmt bw using (nameA; idx)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.VCode.Arm.Walk.Step fmt ans bw using (WalkOut)
open import Once.LinCore.VCode.Arm.Walk.CoreRunT fmt ans bw using (module InductionT; walk-pushT; revIn)
open import Once.LinCore.VCode.Arm.Walk.CoverRev fmt bw using (module PushReadAt)
open import Once.LinCore.VCode.Arm.Walk.CoverTree fmt bw using (TREE; PushReadT; module CT)
import Once.LinCore.VCode.Arm.Walk.CoverFacts
import Once.LinCore.VCode.Arm.Walk.LoopLent
import Once.LinCore.VCode.Arm.Walk.TreeTake
import Once.LinCore.VCode.Arm.Walk.TreeCall
import Once.LinCore.VCode.Arm.Walk.TreeBody
import Once.LinCore.VCode.Arm.Recursion.Cells
import Once.LinCore.VCode.Arm.Monoid.Segment
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Arm.TreeWalk.Pushes
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Sim.Words
import Once.LinCore.VCode.Sim.Step.WalkSiteL
import Once.LinCore.VCode.Arm.Walk.EndFresh

module FO {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
          (Pv : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Lowering U ncty using (accFn₀; accNamed)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; set; sets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (findFn; ∅; susp)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-hit; set-miss; sets-++)
  open Once.LinCore.VCode.Sim.Words.VRelW fmt ans bw {FS} U wordOf using (VV; vv-len; place)
  open Once.LinCore.VCode.Sim.Step.WalkSiteL.WSL fmt ans bw {FS} ds f ldConst fr wordOf Pv using (WalkFnRunG; ListEnd; OldOrNew)
  open Once.LinCore.VCode.Arm.Walk.LoopLent.LL fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (pushH; lastF; alK)
  open Once.LinCore.VCode.Arm.Walk.TreeTake.TT fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (T; wordsT; wordsT-map)
  open Once.LinCore.VCode.Arm.Walk.TreeBody.TB fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (STo)
  open Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ fmt ans bw {FS} U ncty wordOf ldConst fr Pv {Idf ⊗f (Kb int ⊗f Idf)} using (treeW; kid-word)
  open Once.LinCore.VCode.Arm.Recursion.Cells.TC fmt ans bw {FS} U ncty wordOf ldConst fr Pv (f-pair f-id (f-pair (f-b {int}) f-id)) using (tids; tids-cnt; wC)
  open Once.LinCore.VCode.Arm.Monoid.Segment.S fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (ids-cnt; vv-live)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (Cells; module Cells; serials)
  open Once.LinCore.VCode.Arm.Walk.CoverFacts.CF fmt ans bw {FS} U ncty ldConst using (dist; lift; x0)
  open CT U ncty using (CovT; module CovT; module CodeT; walkTO; accTO′)

  -- ★ the owned tree walk's core run: the site's (`InductionT.siteRun`)
  orunT : ∀ {Γ′} {ds′ : Defs Γ′} {E g} {pa : SrcPath}
            {alg : Tm Γ′ E (LF∙ (TREE int) (Fn many g (μt (LIST int)) (μt (LIST int)))) (Fn many g (μt (LIST int)) (μt (LIST int)))}
        → PushReadT ds′ alg → ∀ e v a n → WalkOut ds′ pa owns alg e v a n
  orunT {ds′ = ds′} {pa = pa} {alg = alg} R e v a n =
    InductionT.SiteOut.wo (InductionT.siteRun ds′ pa alg nilA nilL nilO consA consL consO e v a n)
    where open PushReadAt R

  private
    ∷-inj : ∀ {A : Set} {a b : A} → a ∷ [] ≡ b ∷ [] → a ≡ b
    ∷-inj refl = refl

  -- the blocks of cells, at θ
  ser-map : ∀ (θ : Id → ℕ) l → serials (map (place θ) l) ≡ map θ l
  ser-map θ []      = refl
  ser-map θ (k ∷ l) = cong (θ k ∷_) (ser-map θ l)

  -- the tree's cells' blocks in their ids' order
  st-eq : ∀ (θ : Id → ℕ) (v : MV T) → STo θ v ≡ map θ (tids v)
  st-eq θ (mmu i (minl _))                      = refl
  st-eq θ (mmu i (minr (mpair l (mpair _ r)))) =
    cong (θ i ∷_) (trans (cong₂ _++_ (st-eq θ l) (st-eq θ r)) (sym (Data.List.Properties.map-++ θ (tids l) (tids r))))

  -- ★★ THE OWNED TREE WALK'S RUN at its name
  module Owned (fPa : ∀ {σ} {κ : Key σ} (p : (σ , κ) ∈ allK U) {g} → accFn₀ κ ≡ just g
                    → findFn Pv (e-fn (nameA (idx p))) ≡ just (accNamed (idx p) g)) where

    walkFnRunT : ∀ {Γ′} {ds′ : Defs Γ′} {E g} {pa : SrcPath}
                   {alg : Tm Γ′ E (LF∙ (TREE int) (Fn many g (μt (LIST int)) (μt (LIST int)))) (Fn many g (μt (LIST int)) (μt (LIST int)))}
                   (q : (bsig (just E) (μt (TREE int)) (Fn many g (μt (LIST int)) (μt (LIST int))) , kfold {at = pa} ds′ (TREE int) alg) ∈ allK U)
                   (C : CovT ds′ alg)
               → WalkFnRunG ds′ wC tids pa alg (orunT (CovT.R C)) (nameA (idx q))
    walkFnRunT {ds′ = ds′} {E = E} {g = g} {pa = pa} {alg = alg} q C
               frm₀ bl₀ cK st₀ e₀ m₀ as c wsE xw wa θ e v a n eg vE vX vA CLv CLa OFF IA CT U1 hm =
      N , mF , wR , RUN , LE , TR
      where
        open PushReadAt (CovT.R C)
        xN = wsz E
        module K = CodeT true xN using (module AW)
        acc = K.AW.acc
        h = K.AW.flds + 1
        pac : acc ≡ xN + 6
        pac = lift 3 xN 3
        ph : h ≡ xN + 4
        ph = lift 3 xN 1
        pt : suc xN ≡ xN + 1
        pt = sym (Data.Nat.Properties.+-comm xN 1)
        pm : 2 + xN ≡ xN + 2
        pm = sym (Data.Nat.Properties.+-comm xN 2)
        SO = InductionT.siteRun ds′ pa alg nilA nilL nilO consA consL consO e v a n
        w = WalkOut.w (InductionT.SiteOut.wo SO)
        EP = walk-pushT (InductionT.SiteOut.wr SO)
        rdm = LocState.heapMem (Mem.loc m₀)
        al₀ = Mem.alloc m₀
        nx = AllocState.next-heap-ref al₀

        -- the parameters' words: the view's, then the tree's and the accumulator's
        XW : xw ≡ treeW θ v
        XW = ∷-inj (kid-word vX)
        WS3 = sets-++ ∅ (upTo xN) (xN ∷ acc ∷ []) wsE (xw ∷ wa ∷ []) (trans (Data.List.Properties.length-upTo xN) (sym (vv-len vE)))
        PS : (upTo xN ++ xN ∷ []) ++ acc ∷ [] ≡ upTo xN ++ xN ∷ acc ∷ []
        PS = Data.List.Properties.++-assoc (upTo xN) (xN ∷ []) (acc ∷ [])
        e₁ = sets ∅ (upTo xN) wsE
        SETS : sets ∅ ((upTo xN ++ xN ∷ []) ++ acc ∷ []) (wsE ++ xw ∷ wa ∷ []) ≡ set (set e₁ xN xw) acc wa
        SETS = trans (cong (λ qs → sets ∅ qs (wsE ++ xw ∷ wa ∷ [])) PS) WS3
        EX = trans (cong (λ en → en xN) SETS)
               (trans (set-miss (set e₁ xN xw) acc wa xN (dist xN (x0 xN) pac (λ ()))) (trans (set-hit e₁ xN xw) (cong just XW)))
        EA = trans (cong (λ en → en acc) SETS) (set-hit (set e₁ xN xw) acc wa)

        -- the tree's cells apart
        SP : Unique (STo θ v)
        SP = subst Unique (sym (trans (st-eq θ v) (sym (ser-map θ (tids v))))) (Cells.c-uniq CLv)

        -- ★ the call
        F = accNamed (idx q) (walkTO xN)
        module TCm = Once.LinCore.VCode.Arm.Walk.TreeCall.TC fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (module CallO)
        module CO = TCm.CallO F (nameA (idx q)) xN (suc xN) (2 + xN) h acc
                      (dist xN (x0 xN) pm (λ ())) (dist xN pm ph (λ ())) (dist xN pac ph (λ ())) (dist xN pac pm (λ ()))
                      (dist xN (x0 xN) pac (λ ())) (dist xN (x0 xN) ph (λ ())) (dist xN pac (x0 xN) (λ ())) (dist xN pac pt (λ ()))
                      (dist xN (x0 xN) pt (λ ())) (s≤s z≤n)
                      (fPa q (accTO′ {pa = pa} C)) refl refl refl refl refl refl using (FBO; fb-inO; module CGO)
        O : CO.CGO.COut θ frm₀ bl₀ cK st₀ e₀ m₀ as c wa v
        O = CO.CGO.callRunG θ frm₀ bl₀ cK st₀ e₀ m₀ as c (wsE ++ xw ∷ wa ∷ []) v eg EX EA vX SP (proj₂ CT) hm
        N = CO.CGO.COut.N O
        mF = CO.CGO.COut.m′ O
        RUN = CO.CGO.COut.run O
        HL = CO.CGO.COut.hlt O
        LG = CO.CGO.COut.log O
        TR = CO.CGO.COut.tr O
        wR = lastF nx wa (wordsT v)
        WM = wordsT-map v

        -- the walk's frees: the tree's cells
        stF = susp frm₀ bl₀ e₀ cK (c ∷ []) ∷ st₀
        L₀ = CO.FBO stF θ m₀ v
        inL : ∀ {b} → b ∈ L₀ → b ∈ map θ (tids v)
        inL {b} mb = subst (b ∈_) (st-eq θ v)
                       (CO.fb-inO stF θ m₀ v b mb)
        wrt₀ : All (OldOrNew θ (mpair v a) nx) L₀
        wrt₀ = Data.List.Relation.Unary.All.tabulate λ mb →
                 let (k , mk , ek) = Data.List.Membership.Propositional.Properties.∈-map⁻ θ (inL mb)
                 in inj₁ (k , Data.Nat.Properties.≤-trans (tids-cnt v mk) (Data.Nat.Properties.m≤m+n (cnt v k) (cnt a k)) , ek)
        lo₀ : All (Data.Nat._< nx) L₀
        lo₀ = Data.List.Relation.Unary.All.tabulate λ mb →
                Data.List.Relation.Unary.All.lookup (Cells.c-below CLv) (subst (_ ∈_) (sym (ser-map θ (tids v))) (inL mb))
        offA : All (λ b′ → All (λ b″ → ¬ b′ ≡ b″) L₀) (serials (map (place θ) (ids a)))
        offA = subst (All (λ b′ → All (λ b″ → ¬ b′ ≡ b″) L₀)) (sym (ser-map θ (ids a)))
                 (Data.List.Relation.Unary.All.Properties.map⁺ (Data.List.Relation.Unary.All.tabulate λ {i} mi →
                    Data.List.Relation.Unary.All.tabulate λ mb →
                      Data.List.Relation.Unary.All.lookup (OFF i (ids-cnt a mi)
                        (proj₂ (proj₂ (proj₂ (Data.List.Relation.Unary.All.lookup (vv-live vA) mi))))) (inL mb)))

        -- ★ the end: the fresh cells consed in the walk's order onto the accumulator's, the tree's nodes freed
        LE : ListEnd m₀ mF θ (mpair v a) n w wR
        LE = subst (λ hs′ → ListEnd m₀ mF θ (mpair v a) n w (lastF nx wa hs′)) (sym WM)
               (Once.LinCore.VCode.Arm.Walk.EndFresh.EF.endFreshF fmt ans bw {FS} ds f ldConst fr wordOf Pv m₀ mF θ (mpair v a) n (revIn v) a w wa
                  vA CLa CT U1 EP (λ k h′ → Data.Nat.Properties.≤-trans h′ (Data.Nat.Properties.m≤n+m (cnt a k) (cnt v k)))
                  L₀ (CO.CGO.COut.M′ O) wrt₀ lo₀ offA
                  (λ l d → trans (CO.CGO.COut.heap O l d) (cong (λ hs′ → pushH rdm nx wa hs′ l) WM))
                  (trans (CO.CGO.COut.al O) (cong (λ hs′ → record (alK hs′ al₀) { freed = CO.CGO.COut.M′ O }) WM))
                  (CO.CGO.COut.mOff O) HL LG)
