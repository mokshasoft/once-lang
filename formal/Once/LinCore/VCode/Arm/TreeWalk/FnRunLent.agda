-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWalk.FnRunLent — plan 0.159, the other tree walks W6: ★★ A COVERED LENT TREE SUM'S
-- FUNCTION RUNS AS ITS CORE RUN SAYS, at its name (`Arm.Recursion.CallB.RCB.FnRunBAt` at `CoreRun.walk-runB`): the
-- call (`TreeWalk.Call.TWC.callAt`) of the body's run (`FnLent.FL.Fn.lent-body`), at the walk's meaning as the loop
-- reads it (`SumLent.SL.sumL`), the parameter `x` the tree's word (`Pushes.PZ.kid-word`), the entered frame's stack
-- empty (`Stk` at its own allocation). The key's facts are the cover's (`CoverSum.CS.CovT`, lent at the inner
-- environment's words), its `z`, `c` the walk's; the name finds the tree sum's function (`fF`, the caller's).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _+_)
import Data.Nat
import Data.Nat.Properties
open import Data.List using (List; []; _∷_; upTo)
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

module Once.LinCore.VCode.Arm.TreeWalk.FnRunLent (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; Tm; LF; LF∙; μt; Bt; Kone; _⊕f_; _⊗t_; shapeF; lentOn; Sig)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Image.Universe fmt bw using (univ; module ProgramW)
open import Once.LinCore.Core.Values fmt bw using (MV; Id; wsz)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module Step; module Machine)
open import Once.LinCore.Lower fmt bw using (nameOf)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; normal; envOf; sv-inl; sv-inr; sv-unit)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (layIn; kidsOf)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat; f-id; f-one; f-b; f-pair)
open import Once.LinCore.VCode.Arm.TreeWalk.CoreRun fmt ans bw using (walk-runB)
open import Once.LinCore.VCode.Arm.TreeWalk.CoverSum fmt ans bw using (module CS; wCT; kidIdx; kidAdds)
open import Once.LinCore.VCode.Arm.TreeWalk.NodeSum fmt ans bw using (SumInv; module SumInv; sum-inv)
open import Once.LinCore.VCode.Arm.TreeWalk.SumLent fmt ans bw using (module SL)
open import Once.LinCore.CoreOpt.Rewrite fmt using (isAdd)
import Once.LinCore.VCode.Arm.Recursion.CallB
import Once.LinCore.VCode.Arm.Recursion.Expr
import Once.LinCore.VCode.Arm.TreeWalk.Call
import Once.LinCore.VCode.Arm.TreeWalk.FnLent
import Once.LinCore.VCode.Arm.TreeWalk.Pushes
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Sim.Words

-- ★ a flat layer's words: its fields', one each
wsz-layIn : ∀ {G H} (fH : Flat H) i → proj₂ (layIn H i) ≡ i + wsz (LF∙ H (μt (Kone ⊕f G)))
wsz-layIn f-id i = sym (Data.Nat.Properties.+-comm i 1)
wsz-layIn f-one i = sym (Data.Nat.Properties.+-identityʳ i)
wsz-layIn f-b i = sym (Data.Nat.Properties.+-comm i 1)
wsz-layIn {G} (f-pair {A} {B} fa fb) i =
  trans (wsz-layIn {G} fb (proj₂ (layIn A i)))
        (trans (cong (_+ wsz (LF∙ B (μt (Kone ⊕f G)))) (wsz-layIn {G} fa i))
               (Data.Nat.Properties.+-assoc i (wsz (LF∙ A (μt (Kone ⊕f G)))) (wsz (LF∙ B (μt (Kone ⊕f G))))))

module FRL {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
           (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
           (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
           (Pv : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; set; sets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (findFn; ∅; susp; enterM)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-hit; sets-miss)
  open Once.LinCore.VCode.Sim.Words.VRelW fmt ans bw {FS} U wordOf using (VV)
  open Once.LinCore.VCode.Arm.TreeWalk.Call.TWC fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (callAt)
  open Once.LinCore.VCode.Arm.Recursion.CallB.RCB fmt ans bw {FS} ds f ldConst fr wordOf Pv using (FnRunBAt)
  open Once.LinCore.VCode.Arm.Recursion.Expr.EX fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (plainE; OpC)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (LitOK)
  open Lowering U ncty using (module TreeNames)
  open CS U ncty using (CovT; module CovT; sumF)

  private
    -- the cover's normal forms are the walk's
    moved : ∀ {ks n z₀ c₀ z c s es} → z₀ ≡ z → c₀ ≡ c → SumInv ks n z₀ c₀ s es → kidIdx (kidAdds ks c₀) ≡ just ks
          → SumInv ks n z c s es × kidIdx (kidAdds ks c) ≡ just ks
    moved refl refl a b = a , b

    -- the call's words: the tree's the parameter `x`'s
    up-miss : ∀ x → All (λ d → ¬ x ≡ d) (upTo x)
    up-miss x = Data.List.Relation.Unary.All.map (λ lt e′ → Data.Nat.Properties.<-irrefl (sym e′) lt) (Data.List.Relation.Unary.All.Properties.all-upTo x)

  -- ★★ THE LENT TREE SUM'S RUN at its name
  module Lent (lok : LitOK) (oV : OpC) where

    fnRunL : ∀ {Γ′} {ds′ : Defs Γ′} {G E} {pa : SrcPath} {p : lentOn ≡ true}
               {alg : Tm Γ′ (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E) (LF∙ (shapeF (Kone ⊕f G)) (Bt int)) (Bt int)}
               (fG : Flat G) {z c : SV}
               (nilS : normal ds′ alg (envOf (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E)) (sv-inl sv-unit) ≡ just z)
               (nodeT : normal ds′ alg (envOf (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E)) (sv-inr (proj₁ (layIn G 0))) ≡ just c)
               (C : CovT ds′ G alg (wsz E) false) (addA : isAdd (CovT.s C) ≡ true) (plE : all plainE (CovT.es C) ≡ true) (j : ℕ)
           → findFn Pv (e-fn (nameOf j))
             ≡ just (sumF false (wsz E) (wCT G) (CovT.p C) (CovT.qs C) (CovT.s C) j (wsz E ∷ upTo (wsz E)) (CovT.tc C) (CovT.fr′ C))
           → FnRunBAt ds′ fG pa {p} alg (walk-runB ds′ pa {p} alg fG nilS nodeT) (nameOf j)
    fnRunL {ds′ = ds′} {G} {E} {pa} {p} {alg} fG {z} {c} nilS nodeT C addA plE j fF
           frm₀ bl₀ cK st₀ e₀ m₀ as c′ xw wsE θ e v n wv eg vvV vvE hm =
      callAt Fw (nameOf j) (TreeNames.acc x) fF frm₀ bl₀ cK st₀ e₀ m₀ as c′ (xw ∷ wsE) eg hm BODY
      where
        x = wsz E
        ps = x ∷ upTo x
        Fw = sumF false x (wCT G) (CovT.p C) (CovT.qs C) (CovT.s C) j ps (CovT.tc C) (CovT.fr′ C)
        MV′ = moved (Data.Maybe.Properties.just-injective (trans (sym (CovT.nilS C)) nilS))
                    (Data.Maybe.Properties.just-injective (trans (sym (CovT.nodeT C)) nodeT))
                    (sum-inv (kidsOf G 0) (proj₂ (layIn G 0)) (CovT.z C) (CovT.c C) (CovT.sumE C)) (CovT.kidV C)
        SI = proj₁ MV′
        nE : proj₂ (layIn G 0) ≡ wCT G
        nE = Data.Nat.Properties.≡ᵇ⇒≡ (proj₂ (layIn G 0)) (wCT G) (subst T (sym (CovT.wE C)) tt)
        wlen : wsz (LF∙ G (μt (Kone ⊕f G))) ≡ wCT G
        wlen = trans (sym (wsz-layIn {G} fG 0)) nE
        mE = enterM (fr Fw) m₀
        eP = sets ∅ ps (xw ∷ wsE)
        KW = Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ.kid-word fmt ans bw {FS} U ncty wordOf ldConst fr Pv {G} vvV
        EX : eP x ≡ just (Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ.treeW fmt ans bw {FS} U ncty wordOf ldConst fr Pv {G} θ v)
        EX = trans (sets-miss (set ∅ x xw) (upTo x) wsE x (up-miss x)) (trans (set-hit ∅ x xw) (cong just (Data.List.Properties.∷-injectiveˡ KW)))
        open Once.LinCore.VCode.Arm.TreeWalk.FnLent.FL.Fn fmt ans bw {FS} U ncty wordOf ldConst fr Pv lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) fG
               (SL.sumL ds′ pa {p} alg fG nilS nodeT e SI (proj₂ MV′)) (SumInv.owns SI) addA plE x (wCT G) (CovT.p C) (CovT.qs C) (CovT.kE C)
               nE wlen (CovT.tc C) (CovT.tcE C) j ps θ (LocState.heapMem (Mem.loc m₀)) (Mem.alloc m₀)
               (susp frm₀ bl₀ e₀ cK (c′ ∷ []) ∷ st₀) (Mem.alloc mE) (AllocState.freed (Mem.alloc mE)) using (lent-body)
        BODY = lent-body (v , n) (subst (VV (θ , LocState.heapMem (Mem.loc m₀) , Mem.alloc m₀) v) KW vvV) eP mE EX (λ _ → refl) (record { al = refl ; sf = tt ; hlt = hm }) refl
