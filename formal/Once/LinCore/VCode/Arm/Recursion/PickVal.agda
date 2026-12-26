-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Recursion.PickVal — plan 0.159, the other tree walks, height B, H4: ★ A PICK'S VALUES at a
-- node. The node's normal form `sv-cond c a b` stands for the answer by its test's value and the taken side's
-- (`m-condˡ`, `m-condʳ`); the untaken side's value is made by `Straight.straight-mt`, its type inferred over the
-- layer's static bases (`τL`, numbered as `Layer.layer`: the fields from `i` at their bases, the children's answers
-- from `a` at `int`), every one of them a symbol of the node (`layer-def`). So the node's three expressions a, b, c
-- have values (`pick-mts`), as Body2Val's `At` asks, the taken one the answer.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; _≡ᵇ_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; int; ⟦_⟧b; FTy)

module Once.LinCore.VCode.Arm.Recursion.PickVal (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

import Data.Nat.Properties
open import Data.Bool.Base using (Bool; true; false; if_then_else_; T)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Relation.Unary.Any using (here)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; subst)
open import Once.LinCore.Core.Syntax fmt using (LTy; LF; LF∙; Bt; _⊕t_; ⌜_⌝)
open import Once.LinCore.Core.Values fmt bw using (MV; mbase; mpair; minl; minr)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; sv-cond)
open import Once.LinCore.CoreOpt.NormaliseSound fmt ans bw using (Mt; m-condˡ; m-condʳ)
open import Once.LinCore.CoreOpt.Recognise.Recursion fmt using (module Layer)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat; f-id; f-one; f-b; f-pair; w-bt; layerSyms; Syms; σS)
open import Once.LinCore.VCode.Arm.Recursion.Cut fmt ans bw using (Mts)
open import Once.LinCore.VCode.Arm.Recursion.Straight fmt ans bw using (infer; Def; straight-mt)

private
  orM : Maybe Base → Maybe Base → Maybe Base
  orM (just b) _ = just b
  orM nothing  m = m

  ≡ᵇ-eq : ∀ k a → (k ≡ᵇ a) ≡ true → k ≡ a
  ≡ᵇ-eq k a q = Data.Nat.Properties.≡ᵇ⇒≡ k a (subst T (sym q) _)

-- ★ the layer's static bases, at symbol `k` (the fields from `i`, the children's answers from `a`)
τL : ∀ {G} → Flat G → ℕ → ℕ → ℕ → Maybe Base
τL f-id      i a k = if k ≡ᵇ a then just int else nothing
τL f-one     i a k = nothing
τL (f-b {b}) i a k = if k ≡ᵇ i then just b else nothing
τL (f-pair {G} {H} fg fh) i a k =
  orM (τL fg i a k) (τL fh (proj₁ (proj₂ (Layer.layer (Bt int) G i a))) (proj₂ (proj₂ (Layer.layer (Bt int) G i a))) k)

-- ★ each is a symbol of the layer, whatever its words
layer-def : ∀ {G} (fG : Flat G) i a (y : MV (LF∙ G (Bt int))) → Def (layerSyms w-bt fG i a y) (τL fG i a)
layer-def f-id i a (mbase h) k b q = byE (k ≡ᵇ a) refl q
  where
    byE : ∀ t → (k ≡ᵇ a) ≡ t → (if t then just int else nothing) ≡ just b → Σ ⟦ b ⟧b λ h′ → (k , (b , h′)) ∈ ((a , (int , h)) ∷ [])
    byE true  e refl = h , subst (λ k′ → (k′ , (int , h)) ∈ ((a , (int , h)) ∷ [])) (sym (≡ᵇ-eq k a e)) (here refl)
    byE false e ()
layer-def f-one i a y k b ()
layer-def (f-b {b₀}) i a (mbase h) k b q = byE (k ≡ᵇ i) refl q
  where
    byE : ∀ t → (k ≡ᵇ i) ≡ t → (if t then just b₀ else nothing) ≡ just b → Σ ⟦ b ⟧b λ h′ → (k , (b , h′)) ∈ ((i , (b₀ , h)) ∷ [])
    byE true  e refl = h , subst (λ k′ → (k′ , (b₀ , h)) ∈ ((i , (b₀ , h)) ∷ [])) (sym (≡ᵇ-eq k i e)) (here refl)
    byE false e ()
layer-def (f-pair {G} {H} fg fh) i a (mpair x y) k b q = byO (τL fg i a k) refl q
  where
    i′ = proj₁ (proj₂ (Layer.layer (Bt int) G i a))
    a′ = proj₂ (proj₂ (Layer.layer (Bt int) G i a))
    byO : ∀ m → τL fg i a k ≡ m → orM m (τL fh i′ a′ k) ≡ just b
        → Σ ⟦ b ⟧b λ h′ → (k , (b , h′)) ∈ (layerSyms w-bt fg i a x Data.List.Base.++ layerSyms w-bt fh i′ a′ y)
    byO (just b′) e refl = proj₁ (layer-def fg i a x k b e) , ∈-++⁺ˡ (proj₂ (layer-def fg i a x k b e))
    byO nothing   e q′   = proj₁ (layer-def fh i′ a′ y k b q′) , ∈-++⁺ʳ (layerSyms w-bt fg i a x) (proj₂ (layer-def fh i′ a′ y k b q′))

-- ★ a pick's values: its test's and the taken side's the meaning's, the other side's made
data PickV (ss : Syms) (a b c : SV) (v : MV (Bt int)) : Set where
  pv-l : ∀ {C D B} (u : MV C) (vb : MV B) → Mt (σS ss) c (C ⊕t D) (minl u) → Mt (σS ss) a (Bt int) v → Mt (σS ss) b B vb
       → PickV ss a b c v
  pv-r : ∀ {C D A} (u : MV D) (va : MV A) → Mt (σS ss) c (C ⊕t D) (minr u) → Mt (σS ss) a A va → Mt (σS ss) b (Bt int) v
       → PickV ss a b c v

pickV : ∀ ss τ → Def ss τ → ∀ {a b c v A B} → infer τ a ≡ just A → infer τ b ≡ just B
      → Mt (σS ss) (sv-cond c a b) (Bt int) v → PickV ss a b c v
pickV ss τ D {a} {b} {A = A} {B} ea eb (m-condˡ mc ma) =
  pv-l _ (proj₁ (straight-mt ss τ D b B eb)) mc ma (proj₂ (straight-mt ss τ D b B eb))
pickV ss τ D {a} {b} {A = A} {B} ea eb (m-condʳ mc mb) =
  pv-r _ (proj₁ (straight-mt ss τ D a A ea)) mc (proj₂ (straight-mt ss τ D a A ea)) mb

-- ★★ the node's three expressions' values (`nodes = a ∷ b ∷ c ∷ []`, `pickParts`'s order)
pick-mts : ∀ {ss a b c v} → PickV ss a b c v → Σ (List (Σ LTy MV)) λ avs → Mts ss (a ∷ b ∷ c ∷ []) avs
pick-mts (pv-l u vb mc ma mb) = _ , (ma Mts.∷ (mb Mts.∷ (mc Mts.∷ Mts.[])))
pick-mts (pv-r u va mc ma mb) = _ , (ma Mts.∷ (mb Mts.∷ (mc Mts.∷ Mts.[])))
