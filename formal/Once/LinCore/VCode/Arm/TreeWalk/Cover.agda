-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWalk.Cover — plan 0.159, the other tree walks W6: ★ A WALK KEY'S BLOCK IS ITS WALK. Where
-- a fold's verdict is `general` and the walk reader read it (`walkOn`), the recursion's gate is shut (`recGate` asks the
-- walk reader for nothing), so the key's block (`blockFun`, through `armOr` / `lentArmOr`) is the walk's loop
-- (`treeFoldLoop`), rebuilt under the block's name (`named`): `block-walk`, `block-walkB`. Stated for any loop `W` the
-- walk's lowering gave, so each walk (sum, height, …) reads its own off it.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ)
open import Data.List using (List; []; _∷_; _++_; upTo)
open import Data.Product.Base using (_,_)
open import Data.Maybe.Base using (Maybe; just; nothing; map; is-just; is-nothing)
open import Data.Bool.Base using (Bool; true; false; if_then_else_; _∧_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; trans; cong; cong₂)
open import Once.Spec.Numerics using (TargetNum)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.VCode.Arm.TreeWalk.Cover (fmt : TargetNum) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF; LF∙; μt; _⊗t_; shapeF; lentOn)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (TreeFold; treeFold?)
open import Once.LinCore.Image.Universe fmt bw using (Univ; module Univ; cty; module In)
open import Once.LinCore.Image.Machine fmt bw using (kfold; kbfold; blockᴵ)
open import Once.LinCore.Core.Values fmt bw using (wsz)
open import Once.LinCore.VCode.Syntax fmt using (VFun)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; genOf; verdictOf; recGate; walkGate; walkOn)
open import Once.LinCore.CoreOpt.Recognise.Verdict fmt using (general; forward-monoid; store-map)
open import Once.SourcePath using (SrcPath)
open import Data.List.Membership.Propositional using (_∈_)

private
  ∧-l : ∀ a {b} → a ∧ b ≡ true → a ≡ true
  ∧-l true  e = refl
  ∧-l false ()

  ∧-r : ∀ a {b} → a ∧ b ≡ true → b ≡ true
  ∧-r true  e = e
  ∧-r false ()

  -- the walk reader read it: the recursion's gate is shut
  shut-of : ∀ (t : Maybe TreeFold) {l : Bool} → is-just t ≡ true → is-nothing t ∧ l ≡ false
  shut-of (just _) e = refl
  shut-of nothing  ()

module CW (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) where
  open Lowering U ncty using (named; blockFun; armOr; lentArmOr; recWrap; recForm; recForm-off; listOr; lowBlock; walkArm?; lentWalkArm?; listArm?; lentListArm?; treeFoldLoop)
  open In U using (CIn)

  -- ★★ an owned walk key's block: the walk's loop, under the block's name
  block-walk : ∀ j {Γ′} {ds′ : Defs Γ′} {F E A} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ F A) A}
                 (ev : CIn (blockᴵ (kfold {at = pa} ds′ F alg))) → walkOn (kfold {at = pa} ds′ F alg) ≡ true
             → ∀ {W} → treeFoldLoop true j (wsz E) (upTo (wsz E) ++ wsz E ∷ []) F (treeFold? ds′ F alg) ≡ just W
             → blockFun j (kfold {at = pa} ds′ F alg) ev ≡ named j W
  block-walk j {ds′ = ds′} {F} {E} {A} {pa} {alg} ev w {W} L = go (verdictOf (kfold {at = pa} ds′ F alg)) refl (∧-l (genOf (verdictOf (kfold {at = pa} ds′ F alg))) w)
    where
      ps = upTo (wsz E) ++ wsz E ∷ []
      g : walkGate ds′ F alg ≡ true
      g = ∧-r (genOf (verdictOf (kfold {at = pa} ds′ F alg))) w
      shut : recGate ds′ F alg ≡ false
      shut = shut-of (treeFold? ds′ F alg) g
      arm : walkArm? ds′ j F alg ≡ just (named j W)
      arm = trans (cong (λ b → if b then map (named j) (treeFoldLoop true j (wsz E) ps F (treeFold? ds′ F alg)) else nothing) g) (cong (map (named j)) L)
      go : ∀ m → verdictOf (kfold {at = pa} ds′ F alg) ≡ m → genOf m ≡ true → armOr ds′ j F {pa = pa} alg ev (verdictOf (kfold {at = pa} ds′ F alg)) ≡ named j W
      go (just (general r)) q _ =
        trans (cong (armOr ds′ j F {pa = pa} alg ev) q)
              (cong₂ (λ m a → recWrap j m (listOr j a (listOr j (listArm? ds′ j F alg) (lowBlock j (kfold {at = pa} ds′ F alg) ev))))
                     (recForm-off true j (wsz E) ps ds′ F A alg shut) arm)
      go (just (forward-monoid r)) q ()
      go (just (store-map r))      q ()
      go nothing                   q ()

  -- ★★ a lent walk key's block: the lent walk's loop, under the block's name
  block-walkB : ∀ j {Γ′} {ds′ : Defs Γ′} {F E A} {pa : SrcPath} {p : lentOn ≡ true} {alg : Tm Γ′ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A}
                  (ev : CIn (blockᴵ (kbfold {at = pa} ds′ F p alg))) → walkOn (kbfold {at = pa} ds′ F p alg) ≡ true
              → ∀ {W} → treeFoldLoop false j (wsz E) (wsz E ∷ upTo (wsz E)) F (treeFold? ds′ F alg) ≡ just W
              → blockFun j (kbfold {at = pa} ds′ F p alg) ev ≡ named j W
  block-walkB j {ds′ = ds′} {F} {E} {A} {pa} {p} {alg} ev w {W} L = go (verdictOf (kbfold {at = pa} ds′ F p alg)) refl (∧-l (genOf (verdictOf (kbfold {at = pa} ds′ F p alg))) w)
    where
      ps = wsz E ∷ upTo (wsz E)
      g : walkGate ds′ F alg ≡ true
      g = ∧-r (genOf (verdictOf (kbfold {at = pa} ds′ F p alg))) w
      shut : recGate ds′ F alg ≡ false
      shut = shut-of (treeFold? ds′ F alg) g
      arm : lentWalkArm? ds′ j F alg ≡ just (named j W)
      arm = trans (cong (λ b → if b then map (named j) (treeFoldLoop false j (wsz E) ps F (treeFold? ds′ F alg)) else nothing) g) (cong (map (named j)) L)
      go : ∀ m → verdictOf (kbfold {at = pa} ds′ F p alg) ≡ m → genOf m ≡ true → lentArmOr ds′ j F {pa = pa} p alg ev (verdictOf (kbfold {at = pa} ds′ F p alg)) ≡ named j W
      go (just (general r)) q _ =
        trans (cong (lentArmOr ds′ j F {pa = pa} p alg ev) q)
              (cong₂ (λ m a → recWrap j m (listOr j a (listOr j (lentListArm? ds′ j F alg) (lowBlock j (kbfold {at = pa} ds′ F p alg) ev))))
                     (recForm-off false j (wsz E) ps ds′ F A alg shut) arm)
      go (just (forward-monoid r)) q ()
      go (just (store-map r))      q ()
      go nothing                   q ()
