-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Recursion.NodeKeys — plan 0.159 arm 2 B (R4c): ★ A LAYER'S SYMBOLS ARE KEYED.
-- `CoreRun.layerSyms` numbers a layer's fields from `i` and its children's answers from `a` (`Layer.layer`'s counters
-- `I′`, `A′`): each key lies in one of the two ranges (`keys-in`), the ranges grow (`mono`), so where the fields end
-- before the children's answers begin (`I′ ≤ a`) no key repeats (`keyed`). At a node the fields end at `a₀`
-- (`NodeVal.layer-i`, `layIn-n`): `Cut.Keyed (nodeSyms p n)` (`keyed-node`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _<_; _≤_; _<ᵇ_; s≤s; z≤n)
import Data.Nat.Properties
open import Data.Bool.Base using (true)
open import Data.List.Base using (List; []; _∷_; _++_; map; length)
import Data.List.Properties
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁻; ∈-map⁻)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
import Data.List.Relation.Unary.Unique.Propositional.Properties
import Data.List.Relation.Unary.AllPairs
import Data.List.Relation.Unary.All
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; int)

module Once.LinCore.VCode.Arm.Recursion.NodeKeys (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF; LF∙; μt; Bt; Kone; _⊕f_)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; sv-inl; sv-inr; sv-unit; envOf; normal)
open import Once.LinCore.Core.Values fmt bw using (MV; mpair; mbase)
open import Once.LinCore.CoreOpt.Recognise.Recursion fmt using (module Layer)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (layIn; kidsOf)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw
  using (Flat; f-id; f-one; f-b; f-pair; w-bt; Syms; layerSyms; nodeIn)
open import Once.LinCore.VCode.Arm.Recursion.Cut fmt ans bw using (Keyed)
import Once.LinCore.VCode.Arm.Recursion.NodeVal

-- the counters past a layer
I′ : LF → ℕ → ℕ → ℕ
I′ G i a = proj₁ (proj₂ (Layer.layer (Bt int) G i a))

A′ : LF → ℕ → ℕ → ℕ
A′ G i a = proj₂ (proj₂ (Layer.layer (Bt int) G i a))

private
  n≤1+n : ∀ n → n ≤ suc n
  n≤1+n = Data.Nat.Properties.n≤1+n

  ≤-t = Data.Nat.Properties.≤-trans

-- ★ the counters grow
mono : ∀ {G} (fG : Flat G) i a → (i ≤ I′ G i a) × (a ≤ A′ G i a)
mono f-id i a = n≤1+n i , n≤1+n a
mono f-one i a = Data.Nat.Properties.≤-refl , Data.Nat.Properties.≤-refl
mono f-b i a = n≤1+n i , Data.Nat.Properties.≤-refl
mono (f-pair {G} {H} fg fh) i a =
  let (gi , ga) = mono fg i a
      (hi , ha) = mono fh (I′ G i a) (A′ G i a)
  in ≤-t gi hi , ≤-t ga ha

-- ★ each key a field's (in `[i , I′)`) or a child's answer's (in `[a , A′)`)
keys-in : ∀ {G} (fG : Flat G) i a (y : MV (LF∙ G (Bt int))) {k bh} → (k , bh) ∈ layerSyms w-bt fG i a y
        → ((i ≤ k) × (k < I′ G i a)) ⊎ ((a ≤ k) × (k < A′ G i a))
keys-in f-id i a (mbase h) (here refl) = inj₂ (Data.Nat.Properties.≤-refl , Data.Nat.Properties.≤-refl)
keys-in f-id i a (mbase h) (there ())
keys-in f-one i a y ()
keys-in f-b i a (mbase h) (here refl) = inj₁ (Data.Nat.Properties.≤-refl , Data.Nat.Properties.≤-refl)
keys-in f-b i a (mbase h) (there ())
keys-in (f-pair {G} {H} fg fh) i a (mpair x y) {k} m = by (∈-++⁻ (layerSyms w-bt fg i a x) m)
  where
    i₁ = I′ G i a
    a₁ = A′ G i a
    hm = mono fh i₁ a₁
    gm = mono fg i a
    by : ((k , _) ∈ layerSyms w-bt fg i a x) ⊎ ((k , _) ∈ layerSyms w-bt fh i₁ a₁ y)
       → ((i ≤ k) × (k < I′ H i₁ a₁)) ⊎ ((a ≤ k) × (k < A′ H i₁ a₁))
    by (inj₁ ml) = Data.Sum.Base.map (λ (l , u) → l , ≤-t u (proj₁ hm)) (λ (l , u) → l , ≤-t u (proj₂ hm)) (keys-in fg i a x ml)
    by (inj₂ mr) = Data.Sum.Base.map (λ (l , u) → ≤-t (proj₁ gm) l , u) (λ (l , u) → ≤-t (proj₂ gm) l , u) (keys-in fh i₁ a₁ y mr)

-- a key's place among the keys
private
  key-of : ∀ {ss : Syms} {v} → v ∈ map proj₁ ss → Σ _ λ bh → (v , bh) ∈ ss
  key-of {ss} m = let (e , me , q) = ∈-map⁻ proj₁ m in proj₂ e , subst (λ v′ → (v′ , proj₂ e) ∈ ss) (sym q) me

  -- (a key below a bound is no key past it)
  apart : ∀ {x y b} → x < b → b ≤ y → x ≡ y → ⊥
  apart {x} lt le refl = Data.Nat.Properties.<-irrefl refl (Data.Nat.Properties.<-≤-trans lt le)

-- ★ the fields end before the children's answers begin: no key repeats
keyed : ∀ {G} (fG : Flat G) i a (y : MV (LF∙ G (Bt int))) → I′ G i a ≤ a → Unique (map proj₁ (layerSyms w-bt fG i a y))
keyed f-id i a (mbase h) le = Data.List.Relation.Unary.All.[] Data.List.Relation.Unary.AllPairs.∷ Data.List.Relation.Unary.AllPairs.[]
keyed f-one i a y le = Data.List.Relation.Unary.AllPairs.[]
keyed f-b i a (mbase h) le = Data.List.Relation.Unary.All.[] Data.List.Relation.Unary.AllPairs.∷ Data.List.Relation.Unary.AllPairs.[]
keyed (f-pair {G} {H} fg fh) i a (mpair x y) le =
  subst Unique (sym (Data.List.Properties.map-++ proj₁ (layerSyms w-bt fg i a x) (layerSyms w-bt fh i₁ a₁ y)))
    (Data.List.Relation.Unary.Unique.Propositional.Properties.++⁺ ux uy dj)
  where
    i₁ = I′ G i a
    a₁ = A′ G i a
    hm = mono fh i₁ a₁
    i₁≤a : i₁ ≤ a
    i₁≤a = ≤-t (proj₁ hm) le
    ux = keyed fg i a x i₁≤a
    uy = keyed fh i₁ a₁ y (≤-t le (proj₂ (mono fg i a)))
    dj : ∀ {v} → (v ∈ map proj₁ (layerSyms w-bt fg i a x)) × (v ∈ map proj₁ (layerSyms w-bt fh i₁ a₁ y)) → ⊥
    dj {v} (mx , my) = go (keys-in fg i a x (proj₂ (key-of mx))) (keys-in fh i₁ a₁ y (proj₂ (key-of my)))
      where
        go : ((i ≤ v) × (v < i₁)) ⊎ ((a ≤ v) × (v < a₁)) → ((i₁ ≤ v) × (v < I′ H i₁ a₁)) ⊎ ((a₁ ≤ v) × (v < A′ H i₁ a₁)) → ⊥
        go (inj₁ (_ , u)) (inj₁ (l , _)) = apart u l refl
        go (inj₁ (_ , u)) (inj₂ (l , _)) = apart u (≤-t i₁≤a (≤-t (proj₂ (mono fg i a)) l)) refl
        go (inj₂ (l , _)) (inj₁ (_ , u)) = apart u (≤-t le l) refl
        go (inj₂ (_ , u)) (inj₂ (l , _)) = apart u l refl

-- ★ at a node: the layer's fields end at `a₀`
module _ {Γ} (ds : Defs Γ) {E G} (pa : SrcPath) (alg : Tm Γ E (LF∙ (Kone ⊕f G) (Bt int)) (Bt int))
         (fG : Flat G) (kids : (1 <ᵇ length (kidsOf G 0)) ≡ true) {z c : SV}
         (nilS : normal ds alg (envOf E) (sv-inl sv-unit) ≡ just z)
         (nodeS : normal ds alg (envOf E) (sv-inr (nodeIn (Bt int) G)) ≡ just c) (e : MV E) where
  open Once.LinCore.VCode.Arm.Recursion.NodeVal.NV fmt ans bw ds pa alg fG kids nilS nodeS e using (nodeSyms; layer-i; layIn-n)

  keyed-node : ∀ p n → Keyed (nodeSyms p n)
  keyed-node p n = keyed fG 0 (proj₂ (layIn G 0)) _
                     (Data.Nat.Properties.≤-reflexive (trans (layer-i fG 0 (proj₂ (layIn G 0)) p) (sym (layIn-n fG 0 p))))
