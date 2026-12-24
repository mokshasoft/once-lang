-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWalk.BlockWalk — plan 0.159, the other tree walks W7: ★★ A COVERED OWNED WALK'S BLOCK IS
-- THE TREE SUM'S FUNCTION, owned (`Lowering.armOr`'s `general` case: no recursion's form, the owned walk's arm,
-- `walkArm?`, rebuilt under the block's name, the same). As `CoverSum.CS.block-walkB` for the lent walk.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ)
open import Data.List using (List; []; _∷_; _++_; upTo)
open import Data.Maybe.Base using (Maybe; just; nothing; map; is-just; is-nothing)
open import Data.Bool.Base using (Bool; true; false; if_then_else_; _∧_)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; int)

module Once.LinCore.VCode.Arm.TreeWalk.BlockWalk (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF; LF∙; μt; Bt; Kone; _⊕f_)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (treeFold?; tsum)
open import Once.LinCore.Image.Universe fmt bw using (Univ; module Univ; cty; module In)
open import Once.LinCore.Core.Values fmt bw using (wsz)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; walkOn; genOf; verdictOf; recGate)
open import Once.LinCore.CoreOpt.Recognise.Verdict fmt using (general; forward-monoid; store-map)
open import Once.LinCore.CoreOpt.Recognise.Recursion fmt using (recursion?)
open import Once.LinCore.CoreOpt.Recognise.ListWrite fmt using (listWrite?)
open import Once.LinCore.Image.Machine fmt bw using (kfold; blockᴵ)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.VCode.Arm.TreeWalk.CoverSum fmt ans bw using (module CS; tf-sum; wCT)
open import Data.List.Membership.Propositional using (_∈_)

module BW (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) where
  open Lowering U ncty using (named; blockFun; armOr; recWrap; recForm-off; listOr; lowBlock; walkArm?; listArm?; treeFoldLoop)
  open In U using (CIn)
  open CS U ncty using (CovT; module CovT; sumF; loop-sum)

  private
    ∧-l : ∀ a {b} → a ∧ b ≡ true → a ≡ true
    ∧-l true  _ = refl
    ∧-l false ()

  block-walk : ∀ j {Γ′} {ds′ : Defs Γ′} {E G} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (Bt int)) (Bt int)}
                 (ev : CIn (blockᴵ (kfold {at = pa} ds′ (Kone ⊕f G) alg))) (C : CovT ds′ G alg (wsz E) true)
             → walkOn (kfold {at = pa} ds′ (Kone ⊕f G) alg) ≡ true
             → blockFun j (kfold {at = pa} ds′ (Kone ⊕f G) alg) ev
               ≡ sumF true (wsz E) (wCT G) (CovT.p C) (CovT.qs C) (CovT.s C) j (upTo (wsz E) ++ wsz E ∷ []) (CovT.tc C) (CovT.fr′ C)
  block-walk j {ds′ = ds′} {E} {G} {pa} {alg} ev C w = go (verdictOf κ) refl (∧-l (genOf (verdictOf κ)) w)
    where
      κ = kfold {at = pa} ds′ (Kone ⊕f G) alg
      ps = upTo (wsz E) ++ wsz E ∷ []
      F′ = sumF true (wsz E) (wCT G) (CovT.p C) (CovT.qs C) (CovT.s C) j ps (CovT.tc C) (CovT.fr′ C)
      TF : treeFold? ds′ (Kone ⊕f G) alg ≡ just (tsum (CovT.s C) (CovT.es C))
      TF = tf-sum {E = E} {G = G} {ds = ds′} {alg = alg} (CovT.fG C) (CovT.kids C) (CovT.nilS C) (CovT.nodeT C) (CovT.sumE C)
      shut : recGate ds′ (Kone ⊕f G) alg ≡ false
      shut = cong (λ t → is-nothing t ∧ (is-nothing (listWrite? ds′ (Kone ⊕f G) alg) ∧ is-just (recursion? ds′ (Kone ⊕f G) alg))) TF
      WA : walkArm? ds′ j (Kone ⊕f G) alg ≡ just F′
      WA = trans (cong (λ b → if b then map (named j) (treeFoldLoop true j (wsz E) ps (Kone ⊕f G) (treeFold? ds′ (Kone ⊕f G) alg)) else nothing)
                       (cong is-just TF))
                 (cong (map (named j)) (loop-sum C j ps))
      go : ∀ m → verdictOf κ ≡ m → genOf m ≡ true → armOr ds′ j (Kone ⊕f G) {pa = pa} alg ev (verdictOf κ) ≡ F′
      go (just (general r)) q _ =
        trans (cong (armOr ds′ j (Kone ⊕f G) {pa = pa} alg ev) q)
              (cong₂ (λ m g → recWrap j m (listOr j g (listOr j (listArm? ds′ j (Kone ⊕f G) alg) (lowBlock j κ ev))))
                     (recForm-off true j (wsz E) ps ds′ (Kone ⊕f G) (Bt int) alg shut) WA)
      go (just (forward-monoid r)) q ()
      go (just (store-map r))      q ()
      go nothing                   q ()
