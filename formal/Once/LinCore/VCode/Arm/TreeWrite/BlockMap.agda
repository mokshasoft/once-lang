-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.BlockMap — plan 0.159, the other tree walks, map B16: ★★ A COVERED OWNED TREE MAP'S
-- BLOCK IS THE MAP'S FUNCTION (`Lowering.armOr`'s `general` case: no recursion's form, the owned walk's arm `walkArm?`
-- at the reader's written node, `Lowering.TreeWrite.mapFun` at the cover's in-place writes, `CN.loop-map`), as
-- `TreeWalk.BlockWalk.BW.block-walk` for the tree sum.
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

module Once.LinCore.VCode.Arm.TreeWrite.BlockMap (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF; LF∙; μt; Bt; Kone; _⊕f_)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (TreeFold; treeFold?; tnode)
open import Once.LinCore.Image.Universe fmt bw using (Univ; module Univ; cty; module In)
open import Once.LinCore.VCode.Syntax fmt using (VFun)
open import Once.LinCore.Core.Values fmt bw using (wsz)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; walkOn; genOf; verdictOf; recGate)
open import Once.LinCore.CoreOpt.Recognise.Verdict fmt using (general; forward-monoid; store-map)
open import Once.LinCore.CoreOpt.Recognise.Recursion fmt using (recursion?)
open import Once.LinCore.CoreOpt.Recognise.ListWrite fmt using (listWrite?)
open import Once.LinCore.Image.Machine fmt bw using (kfold; blockᴵ)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.VCode.Arm.TreeWalk.CoverSum fmt ans bw using (wCT)
open import Once.LinCore.VCode.Arm.TreeWrite.Cover fmt ans bw using (module CN; tf-node)
open import Data.List.Membership.Propositional using (_∈_)

module BM (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) where
  open Lowering U ncty using (blockFun; armOr; recWrap; recForm-off; listOr; lowBlock; walkArm?; listArm?; treeFoldLoop; module TreeWrite)
  open In U using (CIn)
  open CN U ncty using (CovN; module CovN; loop-map)

  private
    ∧-l : ∀ a {b} → a ∧ b ≡ true → a ≡ true
    ∧-l true  _ = refl
    ∧-l false ()

  -- ★ a tree walk's block: where the reader reads the key's node (`TF`) and the walk lowering gives `F′` there (`LP`),
  -- the block is `F′` named at its index (the map's and the prune's, `block-map`, `CoverPrune.block-prune`)
  block-walk : ∀ j {Γ′} {ds′ : Defs Γ′} {E G} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G))) (μt (Kone ⊕f G))}
                 (ev : CIn (blockᴵ (kfold {at = pa} ds′ (Kone ⊕f G) alg))) {t : TreeFold} {F′ : VFun ℕ}
             → treeFold? ds′ (Kone ⊕f G) alg ≡ just t
             → treeFoldLoop true j (wsz E) (upTo (wsz E) ++ wsz E ∷ []) (Kone ⊕f G) (treeFold? ds′ (Kone ⊕f G) alg) ≡ just F′
             → walkOn (kfold {at = pa} ds′ (Kone ⊕f G) alg) ≡ true
             → blockFun j (kfold {at = pa} ds′ (Kone ⊕f G) alg) ev ≡ Lowering.named U ncty j F′
  block-walk j {ds′ = ds′} {E} {G} {pa} {alg} ev {t} {F′} TF LP w = go (verdictOf κ) refl (∧-l (genOf (verdictOf κ)) w)
    where
      κ = kfold {at = pa} ds′ (Kone ⊕f G) alg
      ps = upTo (wsz E) ++ wsz E ∷ []
      shut : recGate ds′ (Kone ⊕f G) alg ≡ false
      shut = cong (λ t → is-nothing t ∧ (is-nothing (listWrite? ds′ (Kone ⊕f G) alg) ∧ is-just (recursion? ds′ (Kone ⊕f G) alg))) TF
      WA : walkArm? ds′ j (Kone ⊕f G) alg ≡ just (Lowering.named U ncty j F′)
      WA = trans (cong (λ b → if b then map (Lowering.named U ncty j) (treeFoldLoop true j (wsz E) ps (Kone ⊕f G) (treeFold? ds′ (Kone ⊕f G) alg)) else nothing)
                       (cong is-just TF))
                 (cong (map (Lowering.named U ncty j)) LP)
      go : ∀ m → verdictOf κ ≡ m → genOf m ≡ true → armOr ds′ j (Kone ⊕f G) {pa = pa} alg ev (verdictOf κ) ≡ Lowering.named U ncty j F′
      go (just (general r)) q _ =
        trans (cong (armOr ds′ j (Kone ⊕f G) {pa = pa} alg ev) q)
              (cong₂ (λ m g → recWrap j m (listOr j g (listOr j (listArm? ds′ j (Kone ⊕f G) alg) (lowBlock j κ ev))))
                     (recForm-off true j (wsz E) ps ds′ (Kone ⊕f G) (μt (Kone ⊕f G)) alg shut) WA)
      go (just (forward-monoid r)) q ()
      go (just (store-map r))      q ()
      go nothing                   q ()

  block-map : ∀ j {Γ′} {ds′ : Defs Γ′} {E G} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G))) (μt (Kone ⊕f G))}
                (ev : CIn (blockᴵ (kfold {at = pa} ds′ (Kone ⊕f G) alg))) (C : CovN ds′ G alg (wsz E))
            → walkOn (kfold {at = pa} ds′ (Kone ⊕f G) alg) ≡ true
            → blockFun j (kfold {at = pa} ds′ (Kone ⊕f G) alg) ev
              ≡ TreeWrite.mapFun (wsz E) (wCT G) (CovN.p C) (CovN.qs C) (CovN.fs C) j (upTo (wsz E) ++ wsz E ∷ []) (CovN.is C , CovN.fr C)
  block-map j {ds′ = ds′} {E} {G} {pa} {alg} ev C w =
    block-walk j ev (tf-node {E = E} {G = G} {ds = ds′} {alg = alg} (CovN.fG C) (CovN.kids C) (CovN.nilS C) (CovN.nodeT C) (CovN.sl C) (CovN.nodeE C))
               (loop-map C j (upTo (wsz E) ++ wsz E ∷ [])) w
