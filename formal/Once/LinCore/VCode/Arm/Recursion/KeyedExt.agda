-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Recursion.KeyedExt — plan 0.159, the other tree walks, height B, H5: ★ THE NODE'S SYMBOLS
-- WITH ITS CUTS, KEYED. A cut's symbols are numbered from its base on (`cutSyms bs`), one each; a node's lie below
-- `a₀ + #children` (`NodeKeys.keys-in`, `NodeVal.layer-a`), the cut base `b₀` of a node with its fields at `a₀`
-- and two children. So the node's symbols with the held words' cuts are keyed (`keyed-ext`, `keyed-held`): the
-- premise `Cut.CX` asks of the symbols it cuts over (a pick's last cuts, `cutsX`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _<_; _≤_; s≤s; z≤n)
import Data.Nat.Properties
open import Data.List.Base using (List; []; _∷_; _++_; map; length)
import Data.List.Properties
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁻; ∈-map⁻)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
import Data.List.Relation.Unary.Unique.Propositional.Properties
import Data.List.Relation.Unary.AllPairs
import Data.List.Relation.Unary.All
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; int)

module Once.LinCore.VCode.Arm.Recursion.KeyedExt (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (LF; LF∙; μt; Bt; Kone; _⊕f_)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (layIn; kidsOf)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat; Syms; w-bt)
open import Once.LinCore.VCode.Arm.Recursion.Cut fmt ans bw using (Keyed; BH; cutSyms)
open import Once.LinCore.VCode.Arm.Recursion.NodeKeys fmt ans bw using (keys-in; I′; A′; mono)
import Once.LinCore.VCode.Arm.Recursion.NodeVal

private
  ≤-t = Data.Nat.Properties.≤-trans

  key-of : ∀ {ss : Syms} {v} → v ∈ map proj₁ ss → Σ _ λ bh → (v , bh) ∈ ss
  key-of {ss} m = let (e , me , q) = ∈-map⁻ proj₁ m in proj₂ e , subst (λ v′ → (v′ , proj₂ e) ∈ ss) (sym q) me

  apart : ∀ {x y b} → x < b → b ≤ y → x ≡ y → ⊥
  apart {x} lt le refl = Data.Nat.Properties.<-irrefl refl (Data.Nat.Properties.<-≤-trans lt le)

-- ★ a cut's symbols: from its base on
cut-ge : ∀ bs (us : List BH) {k bh} → (k , bh) ∈ cutSyms bs us → bs ≤ k
cut-ge bs (u ∷ us) (here refl) = Data.Nat.Properties.≤-refl
cut-ge bs (u ∷ us) (there m) = Data.Nat.Properties.<⇒≤ (cut-ge (suc bs) us m)

-- ★ each once
cut-keyed : ∀ bs (us : List BH) → Keyed (cutSyms bs us)
cut-keyed bs [] = Data.List.Relation.Unary.AllPairs.[]
cut-keyed bs (u ∷ us) = all-ne Data.List.Relation.Unary.AllPairs.∷ cut-keyed (suc bs) us
  where
    all-ne : Data.List.Relation.Unary.All.All (λ v → bs ≡ v → ⊥) (map proj₁ (cutSyms (suc bs) us))
    all-ne = Data.List.Relation.Unary.All.tabulate λ {v} mv q →
               apart (Data.Nat.Properties.≤-refl {suc bs}) (cut-ge (suc bs) us (proj₂ (key-of mv))) q

-- ★★ symbols below a base, with a cut from it: keyed
keyed-ext : ∀ (ss : Syms) bs us → Keyed ss → (∀ {k bh} → (k , bh) ∈ ss → k < bs) → Keyed (ss ++ cutSyms bs us)
keyed-ext ss bs us ky lt =
  subst Unique (sym (Data.List.Properties.map-++ proj₁ ss (cutSyms bs us)))
    (Data.List.Relation.Unary.Unique.Propositional.Properties.++⁺ ky (cut-keyed bs us)
      λ (mx , my) → apart (lt (proj₂ (key-of mx))) (cut-ge bs us (proj₂ (key-of my))) refl)

-- (a node's symbols below its fields' end and its children's answers')
module _ {E G} (fG : Flat G) (FI : Once.LinCore.VCode.Arm.Recursion.NodeVal.FoldI fmt ans bw fG E) (e : _) where
  open Once.LinCore.VCode.Arm.Recursion.NodeVal.NVG fmt ans bw fG (Once.LinCore.VCode.Arm.Recursion.NodeVal.FoldI.ansF FI)
    (Once.LinCore.VCode.Arm.Recursion.NodeVal.FoldI.cntF FI) e using (nodeSyms; layer-i; layer-a; layIn-n; kids-len; mapY)

  -- ★ below `a₀ + #children` (the fields end at `a₀`)
  node-lt : ∀ p n {k bh} → (k , bh) ∈ nodeSyms p n → k < proj₂ (layIn G 0) + length (kidsOf G 0)
  node-lt p n {k} m = by (keys-in fG 0 a₀ (mapY fG p n) m)
    where
      a₀ = proj₂ (layIn G 0)
      top : A′ G 0 a₀ ≡ a₀ + length (kidsOf G 0)
      top = trans (layer-a fG 0 a₀ p n) (cong (a₀ +_) (sym (kids-len fG 0 p n)))
      fend : I′ G 0 a₀ ≡ a₀
      fend = trans (layer-i fG 0 a₀ p) (sym (layIn-n fG 0 p))
      by : ((0 ≤ k) × (k < I′ G 0 a₀)) ⊎ ((a₀ ≤ k) × (k < A′ G 0 a₀)) → k < a₀ + length (kidsOf G 0)
      by (inj₁ (_ , u)) = Data.Nat.Properties.<-≤-trans (subst (k <_) fend u) (Data.Nat.Properties.m≤m+n a₀ _)
      by (inj₂ (_ , u)) = subst (k <_) top u
