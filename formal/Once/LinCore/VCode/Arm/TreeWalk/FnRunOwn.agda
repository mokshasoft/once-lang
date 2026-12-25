-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWalk.FnRunOwn — plan 0.159, the other tree walks W7: ★★ A COVERED OWNED TREE SUM'S
-- FUNCTION RUNS AS ITS CORE RUN SAYS, at its name (`Arm.Recursion.Call.RC.FnRunAt` at `CoreRun.walk-run`): the call
-- (`TreeWalk.Call.TWC.callAt`) of the body's run (`FnOwn.FO.Fn.own-body`), at the walk's meaning as the loop reads it
-- (`SumOwned.SO.sumO`), the parameter `x` (after the environment's words) the tree's word, the tree's cells the
-- caller's (`Monoid.Function.C.cells-enter`), all freed. As `FnRunLent.FRL.Lent.fnRunL`; the first child's offset kept
-- off the link word (`offP`) the caller's, decided at the landing.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _+_; suc; _<ᵇ_)
import Data.Nat
import Data.Nat.Properties
open import Data.List using (List; []; _∷_; _++_; upTo; length)
open import Data.Bool.ListAction using (all)
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All
import Data.List.Relation.Unary.All.Properties
open import Data.Maybe.Base using (just)
import Data.Maybe.Properties
import Data.List.Properties
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Bool.Base using (true; false; T)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary.Negation.Core using (¬_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit; int)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState; AllocState; module AllocState)
open import Once.CCC.Label using (e-fn)

module Once.LinCore.VCode.Arm.TreeWalk.FnRunOwn (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; Tm; LF; LF∙; μt; Bt; Kone; _⊕f_; Sig)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Image.Universe fmt bw using (univ; module ProgramW)
open import Once.LinCore.Core.Values fmt bw using (MV; Id; wsz)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module Step; module Machine)
open import Once.LinCore.Lower fmt bw using (nameOf)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; normal; envOf; sv-inl; sv-inr; sv-unit)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (layIn; kidsOf)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat; f-id; f-one; f-b; f-pair)
open import Once.LinCore.VCode.Arm.TreeWalk.CoreRun fmt ans bw using (walk-run)
open import Once.LinCore.VCode.Arm.TreeWalk.CoverSum fmt ans bw using (module CS; wCT; kidIdx; kidAdds)
open import Once.LinCore.VCode.Arm.TreeWalk.NodeSum fmt ans bw using (SumInv; module SumInv; sum-inv)
open import Once.LinCore.VCode.Arm.TreeWalk.SumOwned fmt ans bw using (module SO)
open import Once.LinCore.VCode.Arm.TreeWalk.NodeSum fmt ans bw using (module WS)
open import Once.LinCore.VCode.Arm.TreeWalk.Visited fmt ans bw using (module KC)
open import Once.LinCore.VCode.Arm.TreeWalk.FnRunLent fmt ans bw using (wsz-layIn)
open import Once.LinCore.CoreOpt.Rewrite fmt using (isAdd)
import Once.LinCore.VCode.Arm.Recursion.Call
import Once.LinCore.VCode.Arm.Monoid.Function
import Once.LinCore.VCode.Arm.Recursion.Expr
import Once.LinCore.VCode.Arm.TreeWalk.Call
import Once.LinCore.VCode.Arm.TreeWalk.FnOwn
import Once.LinCore.VCode.Arm.TreeWalk.Pushes
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Sim.Words

module FRO {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
           (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
           (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
           (Pv : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; set; sets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (findFn; ∅; susp; enterM)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (sets-last)
  open Once.LinCore.VCode.Sim.Words.VRelW fmt ans bw {FS} U wordOf using (VV; vv-len)
  open Once.LinCore.VCode.Arm.TreeWalk.Call.TWC fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (callAt)
  open Once.LinCore.VCode.Arm.Recursion.Call.RC fmt ans bw {FS} ds f ldConst fr wordOf Pv using (FnRunAt)
  open Once.LinCore.VCode.Arm.Recursion.Expr.EX fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (plainE; OpC)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (LitOK)
  open Once.LinCore.VCode.Arm.Monoid.Function.C fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (cells-enter)
  open Lowering U ncty using (module TreeNames; cellOff)
  open CS U ncty using (CovT; module CovT; sumF)

  private
    -- the cover's normal forms are the walk's
    moved : ∀ {ks n z₀ c₀ z c s es} → z₀ ≡ z → c₀ ≡ c → SumInv ks n z₀ c₀ s es → kidIdx (kidAdds ks c₀) ≡ just ks
          → SumInv ks n z c s es × kidIdx (kidAdds ks c) ≡ just ks
    moved refl refl a b = a , b

  -- ★★ THE OWNED TREE SUM'S RUN at its name
  module Own (lok : LitOK) (oV : OpC) where

    fnRunO : ∀ {Γ′} {ds′ : Defs Γ′} {G E} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (Bt int)) (Bt int)}
               (fG : Flat G) (kids : (1 <ᵇ length (kidsOf G 0)) ≡ true) {z c : SV}
               (nilS : normal ds′ alg (envOf E) (sv-inl sv-unit) ≡ just z)
               (nodeT : normal ds′ alg (envOf E) (sv-inr (proj₁ (layIn G 0))) ≡ just c)
               (C : CovT ds′ G alg (wsz E) true) (addA : isAdd (CovT.s C) ≡ true) (plE : all plainE (CovT.es C) ≡ true)
               (offP : cellOff (wCT G) (CovT.p C) ≡ suc (CovT.p C)) (j : ℕ)
           → findFn Pv (e-fn (nameOf j))
             ≡ just (sumF true (wsz E) (wCT G) (CovT.p C) (CovT.qs C) (CovT.s C) j (upTo (wsz E) ++ wsz E ∷ []) (CovT.tc C) (CovT.fr′ C))
           → FnRunAt ds′ fG pa alg (walk-run ds′ pa alg fG kids nilS nodeT) (nameOf j)
    fnRunO {ds′ = ds′} {G} {E} {pa} {alg} fG kids {z} {c} nilS nodeT C addA plE offP j fF
           frm₀ bl₀ cK st₀ e₀ m₀ as c′ wsE xw θ e v n wd eg vvE vvV CE hm =
      callAt Fw (nameOf j) (TreeNames.acc x) fF frm₀ bl₀ cK st₀ e₀ m₀ as c′ (wsE ++ xw ∷ []) eg hm BODY
      where
        x = wsz E
        ps = upTo x ++ x ∷ []
        Fw = sumF true x (wCT G) (CovT.p C) (CovT.qs C) (CovT.s C) j ps (CovT.tc C) (CovT.fr′ C)
        MV′ = moved (Data.Maybe.Properties.just-injective (trans (sym (CovT.nilS C)) nilS))
                    (Data.Maybe.Properties.just-injective (trans (sym (CovT.nodeT C)) nodeT))
                    (sum-inv (kidsOf G 0) (proj₂ (layIn G 0)) (CovT.z C) (CovT.c C) (CovT.sumE C)) (CovT.kidV C)
        SI = proj₁ MV′
        nE : proj₂ (layIn G 0) ≡ wCT G
        nE = Data.Nat.Properties.≡ᵇ⇒≡ (proj₂ (layIn G 0)) (wCT G) (subst T (sym (CovT.wE C)) tt)
        wlen : wsz (LF∙ G (μt (Kone ⊕f G))) ≡ wCT G
        wlen = trans (sym (wsz-layIn {G} fG 0)) nE
        mE = enterM (fr Fw) m₀
        eP = sets ∅ ps (wsE ++ xw ∷ [])
        KW = Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ.kid-word fmt ans bw {FS} U ncty wordOf ldConst fr Pv {G} vvV
        EX : eP x ≡ just (Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ.treeW fmt ans bw {FS} U ncty wordOf ldConst fr Pv {G} θ v)
        EX = trans (sets-last ∅ (upTo x) wsE x xw (trans (Data.List.Properties.length-upTo x) (sym (vv-len vvE))))
                   (cong just (Data.List.Properties.∷-injectiveˡ KW))
        open WS ds′ pa alg fG kids nilS nodeT e using (ansF; cntF)
        open Once.LinCore.VCode.Arm.TreeWalk.FnOwn.FO.Fn fmt ans bw {FS} U ncty wordOf ldConst fr Pv lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) fG
               (SO.sumO ds′ pa alg fG kids nilS nodeT e SI (proj₂ MV′)) (SumInv.owns SI) addA plE x (wCT G) (CovT.p C) (CovT.qs C) (CovT.kE C)
               nE wlen offP (CovT.tc C) (CovT.tcE C) j ps θ (LocState.heapMem (Mem.loc m₀)) (Mem.alloc m₀)
               (susp frm₀ bl₀ e₀ cK (c′ ∷ []) ∷ st₀) (Mem.alloc mE) (AllocState.freed (Mem.alloc mE))
               (λ y q → q) (λ y → refl) (λ pv nv → KC.csL-kids fG ansF cntF e fG pv nv) using (own-body)
        BODY = own-body (v , n) (subst (VV (θ , LocState.heapMem (Mem.loc m₀) , Mem.alloc m₀) v) KW vvV) eP mE EX (λ _ → refl)
                 (record { al = refl ; sf = tt ; hlt = hm }) refl (cells-enter CE)
