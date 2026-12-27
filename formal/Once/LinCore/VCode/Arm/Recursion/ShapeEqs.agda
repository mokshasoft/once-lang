------------------------------------------------------------------------
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson
--
-- A recursion's code's nil and node normal forms are the fold's (plan 0.159): the shape the recogniser read
-- (`Form.FM.ShapeT`, at either answer form and mode) holds the normal forms `normal` gives, so they are the ones
-- the fold's invariant (`CoreRun.RecInv`) holds. Read by the arms' landings (`Shape.OwedArmLands`) and by the
-- decisions (`Passes.NodeDecided`), at the same equations.
------------------------------------------------------------------------

open import Data.Nat.Base using (ℕ)
open import Data.List.Base using (List; []; _∷_)
open import Data.Maybe.Base using (just)
import Data.Maybe.Properties
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.List.Membership.Propositional using (_∈_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; int)

module Once.LinCore.VCode.Arm.Recursion.ShapeEqs (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF; Bt; Kone; _⊕f_)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; normal; envOf; sv-inl; sv-inr; sv-unit)
open import Once.LinCore.CoreOpt.Recognise.Recursion fmt using (module Layer)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (layIn)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (nodeIn)
import Once.LinCore.VCode.Arm.Recursion.Form
import Once.LinCore.VCode.Arm.Recursion.NodeStep

module SE (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) where

  -- nil's normal form
  zS-eq : ∀ {Γ′} {ds′ : Defs Γ′} {G E X} {alg : Tm Γ′ E X (Bt int)} {tl own wE ps j fs}
          (S : Once.LinCore.VCode.Arm.Recursion.Form.FM.ShapeT fmt bw U ncty tl own wE ps ds′ (Kone ⊕f G) alg j fs) {z : SV}
        → normal ds′ alg (envOf E) (sv-inl sv-unit) ≡ just z
        → Once.LinCore.VCode.Arm.Recursion.Form.FM.Shape.zS S ∷ [] ≡ z ∷ []
  zS-eq S nilS =
    cong (_∷ []) (Data.Maybe.Properties.just-injective (trans (sym (Once.LinCore.VCode.Arm.Recursion.Form.FM.Shape.zN S)) nilS))

  -- the node's normal form, at the layer the code's
  cS-eq : ∀ {Γ′} {ds′ : Defs Γ′} {G E X} {alg : Tm Γ′ E X (Bt int)} {tl own wE ps j fs}
          (S : Once.LinCore.VCode.Arm.Recursion.Form.FM.ShapeT fmt bw U ncty tl own wE ps ds′ (Kone ⊕f G) alg j fs) {c : SV}
        → normal ds′ alg (envOf E) (sv-inr (nodeIn (Bt int) G)) ≡ just c
        → Once.LinCore.VCode.Arm.Recursion.Form.FM.Shape.cS S ∷ [] ≡ c ∷ []
  cS-eq {ds′ = ds′} {G} {E} {alg = alg} S {c} nodeS =
    go (Once.LinCore.VCode.Arm.Recursion.Form.FM.Shape.G′ S)
       (Once.LinCore.VCode.Arm.Recursion.NodeStep.lay-of fmt ans bw (Once.LinCore.VCode.Arm.Recursion.Form.FM.Shape.eG S))
       (Once.LinCore.VCode.Arm.Recursion.Form.FM.Shape.cN S)
    where
      go : ∀ G′ → G ≡ G′
         → normal ds′ alg (envOf E) (sv-inr (proj₁ (Layer.layer (Bt int) G′ 0 (proj₂ (layIn G′ 0))))) ≡ just (Once.LinCore.VCode.Arm.Recursion.Form.FM.Shape.cS S)
         → Once.LinCore.VCode.Arm.Recursion.Form.FM.Shape.cS S ∷ [] ≡ c ∷ []
      go .G refl cN = cong (_∷ []) (Data.Maybe.Properties.just-injective (trans (sym cN) nodeS))
