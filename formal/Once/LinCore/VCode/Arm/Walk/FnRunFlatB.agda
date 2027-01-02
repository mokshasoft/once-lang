-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson
------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Walk.FnRunFlatB — plan 0.159, FLATTEN B F4(b): ★★ THE LENT TREE ACCUMULATOR WALK'S RUN AT ITS
-- NAME (`Sim.Step.WalkSiteL.WalkFnRunBL` at `G = TREE int`), the lent flatten. Its entry is `AccWalkCode.fn`'s tree
-- walk, lent (`CoverTree.CT.walkTB`, `accTB′`). Its call is `Arm.Walk.TreeCall.TC.CallT.callRunT`: a fresh cell
-- for each node, in the walk's order, the tree's words right to left (`TreeTake.TT.wordsT`, `wordsT-map`). The core's
-- run is `Arm.Walk.CoreRunT.InductionBT.siteRunB`: the words right to left reversed onto the accumulator's
-- (`walk-pushT`). The end is the lent rev's (`Arm.Walk.EndFresh.EF.endFresh` at `revIn v`): `Arm.Walk.FnRunRevB` is the
-- list instance, this the tree's.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_)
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
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary.Negation.Core using (¬_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit; int)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState; AllocState; module AllocState)
open import Once.CCC.Label using (e-fn)

module Once.LinCore.VCode.Arm.Walk.FnRunFlatB (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; Tm; LF∙; μt; Fn; many; borrows; lentOn; shapeF; _⊗t_; _⊗f_; Kb; Idf)
open import Once.LinCore.CoreOpt.Recognise.MonoidInversion fmt using (LIST)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Image.Machine fmt bw
open import Once.LinCore.Image.Universe fmt bw using (allK; univ; module ProgramW)
open import Once.LinCore.Core.Values fmt bw using (MV; mpair; mone; Id; wsz)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module Step; module Machine)
open import Once.LinCore.Lower fmt bw using (nameA; idx)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.VCode.Arm.Walk.Step fmt ans bw using (WalkOut)
open import Once.LinCore.VCode.Arm.Walk.CoreRunT fmt ans bw using (module InductionBT; walk-pushT; revIn)
open import Once.LinCore.VCode.Arm.Walk.CoverRev fmt bw using (module PushReadAt)
open import Once.LinCore.VCode.Arm.Walk.CoverTree fmt bw using (TREE; PushReadT; module CT)
import Once.LinCore.VCode.Arm.Walk.CoverFacts
import Once.LinCore.VCode.Arm.Walk.LoopLent
import Once.LinCore.VCode.Arm.Walk.TreeTake
import Once.LinCore.VCode.Arm.Walk.TreeCall
import Once.LinCore.VCode.Arm.TreeWalk.Pushes
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Sim.Words
import Once.LinCore.VCode.Sim.Step.WalkSiteL
import Once.LinCore.VCode.Arm.Walk.EndFresh

module FT {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
          (Pv : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Lowering U ncty using (accFn₀; accNamed)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; set; sets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (findFn; ∅)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-hit; set-miss; sets-miss; sets-last; sets-snoc)
  open Once.LinCore.VCode.Sim.Words.VRelW fmt ans bw {FS} U wordOf using (VV; vv-len; vpair)
  open Once.LinCore.VCode.Sim.Step.WalkSiteL.WSL fmt ans bw {FS} ds f ldConst fr wordOf Pv using (WalkFnRunBL; ListEnd)
  open Once.LinCore.VCode.Arm.Walk.LoopLent.LL fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (pushH; lastF; alK)
  open Once.LinCore.VCode.Arm.Walk.TreeTake.TT fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (wordsT; wordsT-map)
  open Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ fmt ans bw {FS} U ncty wordOf ldConst fr Pv {Idf ⊗f (Kb int ⊗f Idf)} using (treeW; kid-word)
  open Once.LinCore.VCode.Arm.Walk.CoverFacts.CF fmt ans bw {FS} U ncty ldConst using (dist; lift; x0)
  open CT U ncty using (CovT; module CovT; module CodeT; walkTB; accTB′)

  -- ★ the lent tree walk's core run: the site's (`InductionBT.siteRunB`)
  orunTB : ∀ {Γ′} {ds′ : Defs Γ′} {E g} {pa : SrcPath} {p : lentOn ≡ true}
             {alg : Tm Γ′ (LF∙ (TREE int) (μt (TREE int)) ⊗t E) (LF∙ (shapeF (TREE int)) (Fn many g (μt (LIST int)) (μt (LIST int)))) (Fn many g (μt (LIST int)) (μt (LIST int)))}
         → PushReadT ds′ alg → ∀ ev v a n → WalkOut ds′ pa (borrows p) alg ev v a n
  orunTB {ds′ = ds′} {pa = pa} {p = p} {alg = alg} R (mpair v e) mone a n =
    InductionBT.SiteOutB.wo (InductionBT.siteRunB ds′ pa {p} alg nilA nilL nilO consA consL consO e v a n)
    where open PushReadAt R

  -- ★★ THE LENT TREE WALK'S RUN at its name
  module Lent (fPa : ∀ {σ} {κ : Key σ} (p : (σ , κ) ∈ allK U) {g} → accFn₀ κ ≡ just g
                   → findFn Pv (e-fn (nameA (idx p))) ≡ just (accNamed (idx p) g)) where

    walkFnRunTB : ∀ {Γ′} {ds′ : Defs Γ′} {E g} {pa : SrcPath} {p : lentOn ≡ true}
                    {alg : Tm Γ′ (LF∙ (TREE int) (μt (TREE int)) ⊗t E) (LF∙ (shapeF (TREE int)) (Fn many g (μt (LIST int)) (μt (LIST int)))) (Fn many g (μt (LIST int)) (μt (LIST int)))}
                    (q : (bsig (just (μt (TREE int) ⊗t E)) One (Fn many g (μt (LIST int)) (μt (LIST int))) , kbfold {at = pa} ds′ (TREE int) p alg) ∈ allK U)
                    (C : CovT ds′ alg)
                → WalkFnRunBL ds′ {G = TREE int} pa p alg (orunTB (CovT.R C)) (nameA (idx q))
    walkFnRunTB {ds′ = ds′} {E = E} {g = g} {pa = pa} {p = p} {alg = alg} q C
                frm₀ bl₀ cK st₀ e₀ m₀ as c .(wl ++ we) wa θ (mpair v e) a n eg (vpair {wa = wl} {we} vT vE) vA CLa IA CT U1 hm =
      N , mF , wR , RUN , LE , TR
      where
        open PushReadAt (CovT.R C)
        xN = wsz E
        module K = CodeT false xN using (module AW)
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
        SO = InductionBT.siteRunB ds′ pa {p} alg nilA nilL nilO consA consL consO e v a n
        w = WalkOut.w (InductionBT.SiteOutB.wo SO)
        EP = walk-pushT (InductionBT.SiteOutB.wr SO)
        rdm = LocState.heapMem (Mem.loc m₀)
        al₀ = Mem.alloc m₀
        nx = AllocState.next-heap-ref al₀

        -- the parameters' words: the tree's, the view's, then the accumulator's
        xw = treeW θ v
        WL : wl ≡ xw ∷ []
        WL = kid-word vT
        prm = (xN ∷ upTo xN) ++ acc ∷ []
        LENp : length (xN ∷ upTo xN) ≡ length (xw ∷ we)
        LENp = cong suc (trans (Data.List.Properties.length-upTo xN) (sym (vv-len vE)))
        WSq : (wl ++ we) ++ wa ∷ [] ≡ (xw ∷ we) ++ wa ∷ []
        WSq = cong (λ z → (z ++ we) ++ wa ∷ []) WL
        EA = trans (cong (λ ws → sets ∅ prm ws acc) WSq) (sets-last ∅ (xN ∷ upTo xN) (xw ∷ we) acc wa LENp)
        UP : All (λ d → ¬ xN ≡ d) (upTo xN)
        UP = Data.List.Relation.Unary.All.map (λ lt e′ → Data.Nat.Properties.<-irrefl (sym e′) lt) (Data.List.Relation.Unary.All.Properties.all-upTo xN)
        EX = trans (cong (λ ws → sets ∅ prm ws xN) WSq)
               (trans (cong (λ en → en xN) (sets-snoc ∅ (xN ∷ upTo xN) (xw ∷ we) acc wa LENp))
                 (trans (set-miss (sets ∅ (xN ∷ upTo xN) (xw ∷ we)) acc wa xN (dist xN (x0 xN) pac (λ ())))
                   (trans (sets-miss (set ∅ xN xw) (upTo xN) we xN UP) (set-hit ∅ xN xw))))

        -- ★ the call
        F = accNamed (idx q) (walkTB xN)
        module TCm = Once.LinCore.VCode.Arm.Walk.TreeCall.TC fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (module CallT)
        module CL = TCm.CallT F (nameA (idx q)) xN (suc xN) (2 + xN) h acc
                      (dist xN (x0 xN) pm (λ ())) (dist xN pm ph (λ ())) (dist xN pac ph (λ ())) (dist xN pac pm (λ ()))
                      (dist xN (x0 xN) pac (λ ())) (dist xN (x0 xN) ph (λ ())) (dist xN pac (x0 xN) (λ ())) (dist xN pac pt (λ ()))
                      (dist xN (x0 xN) pt (λ ()))
                      (fPa q (accTB′ {pa = pa} {p = p} C)) refl refl refl refl refl refl using (callRunT)
        CALL = CL.callRunT θ frm₀ bl₀ cK st₀ e₀ m₀ as c ((wl ++ we) ++ wa ∷ []) v eg EX EA vT (proj₂ CT) hm
        N = proj₁ CALL
        mF = proj₁ (proj₂ CALL)
        RUN = proj₁ (proj₂ (proj₂ CALL))
        HP = proj₁ (proj₂ (proj₂ (proj₂ CALL)))
        AL : Mem.alloc mF ≡ alK (wordsT v) al₀
        AL = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ CALL))))
        HL = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ CALL)))))
        LG = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ CALL))))))
        TR = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ CALL))))))
        wR = lastF nx wa (wordsT v)
        WM = wordsT-map v

        -- ★ the end: the fresh cells consed in the walk's order onto the accumulator's (`EndFresh.endFresh`)
        LE : ListEnd m₀ mF θ (mpair mone a) n w wR
        LE = subst (λ hs′ → ListEnd m₀ mF θ (mpair mone a) n w (lastF nx wa hs′)) (sym WM)
               (Once.LinCore.VCode.Arm.Walk.EndFresh.EF.endFresh fmt ans bw {FS} ds f ldConst fr wordOf Pv m₀ mF θ (mpair mone a) n (revIn v) a w wa
                  vA CLa CT U1 EP (λ k h′ → h′)
                  (λ l → trans (HP l) (cong (λ hs′ → pushH rdm nx wa hs′ l) WM))
                  (trans AL (cong (λ hs′ → alK hs′ al₀) WM)) HL LG)
