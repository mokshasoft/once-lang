-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.LabelsI — plan 0.146 B1.4b (D436, step 3): block names are injective.
--
-- Block `j`'s labels are `jl j k` (owner `nameOf j`); `nameOf` is injective (postulate-free:
-- `showNat` is `fromList ∘ charsInBase 10`, and the builtin `primStringFromListInjective` is
-- `--safe`), so the labels of distinct blocks are distinct. (The slot image's label search,
-- `Find` and `Img`, went with the slot lowering, plan 0.159 T5.)
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; suc)
open import Data.Nat.Properties using (suc-injective)
open import Data.Nat.Show.Properties using (charsInBase-injective)
open import Data.Nat.Show using (charsInBase)
open import Data.List using (List; []; _∷_)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.String.Base using (String)
open import Data.Char using (Char)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong)
open import Agda.Builtin.String.Properties using (primStringFromListInjective)
open import Once.Spec.Numerics using (TargetNum)
open import Once.Spec.Name using (CanonicalName; canonical)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base)
open import Once.CCC.Label using (LabelId; mkLabelId; module LabelId)

module Once.LinCore.LabelsI
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Lower fmt bw using (nameOf; jl)

------------------------------------------------------------------------
-- 1. NAMES ARE INJECTIVE.
------------------------------------------------------------------------

private
  part₂ : CanonicalName → String
  part₂ (canonical [])            = ""
  part₂ (canonical (_ ∷ []))      = ""
  part₂ (canonical (_ ∷ s ∷ _))   = s

opaque
  unfolding nameOf

  nameOf-inj : ∀ {i j} → nameOf i ≡ nameOf j → i ≡ j
  nameOf-inj {i} {j} e = charsInBase-injective 10 i j (cong tail′ (primStringFromListInjective ('b' ∷ charsInBase 10 i) ('b' ∷ charsInBase 10 j) (cong part₂ e)))
    where tail′ : List Char → List Char
          tail′ []       = []
          tail′ (_ ∷ cs) = cs

jl-inj : ∀ {j j′ m m′} → jl j m ≡ jl j′ m′ → j ≡ j′ × m ≡ m′
jl-inj e = nameOf-inj (cong LabelId.owner e) , suc-injective (cong LabelId.idx e)

------------------------------------------------------------------------
-- 2. ★ AN IMAGE'S LABELS: a block's (`jl`), or its trampoline's own (the block's name, the path `0`:
-- `Emit.labOf` at `e-thunk (tl j)`; a null-nil list's copy and free trampolines branch).
------------------------------------------------------------------------

data ImgLab : LabelId → Set where
  i-jl : ∀ j k → ImgLab (jl j k)
  i-tr : ∀ j k → ImgLab (mkLabelId (nameOf j) (0 ∷ []) (suc k))

-- either is owned by a block's name
img-owner : ∀ {l} → ImgLab l → Σ ℕ λ j → LabelId.owner l ≡ nameOf j
img-owner (i-jl j k) = j , refl
img-owner (i-tr j k) = j , refl
