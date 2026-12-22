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

open import Once.LinCore.Lower fmt bw using (nameOf; jl; Fam; fam-b; fam-r; fam-a; famC; nameF)

------------------------------------------------------------------------
-- 1. NAMES ARE INJECTIVE.
------------------------------------------------------------------------

private
  part₂ : CanonicalName → String
  part₂ (canonical [])            = ""
  part₂ (canonical (_ ∷ []))      = ""
  part₂ (canonical (_ ∷ s ∷ _))   = s

  famC-inj : ∀ {φ ψ} → famC φ ≡ famC ψ → φ ≡ ψ
  famC-inj {fam-b} {fam-b} _ = refl
  famC-inj {fam-r} {fam-r} _ = refl
  famC-inj {fam-a} {fam-a} _ = refl
  famC-inj {fam-b} {fam-r} ()
  famC-inj {fam-r} {fam-b} ()
  famC-inj {fam-b} {fam-a} ()
  famC-inj {fam-a} {fam-b} ()
  famC-inj {fam-r} {fam-a} ()
  famC-inj {fam-a} {fam-r} ()

  head′ : List Char → Char
  head′ []      = 'x'
  head′ (c ∷ _) = c

  tail′ : List Char → List Char
  tail′ []       = []
  tail′ (_ ∷ cs) = cs

opaque
  unfolding nameF

  -- (plan 0.159 arm 2 B) a name is its family and its index
  nameF-inj : ∀ {φ ψ i j} → nameF φ i ≡ nameF ψ j → φ ≡ ψ × i ≡ j
  nameF-inj {φ} {ψ} {i} {j} e = famC-inj (cong head′ l) , charsInBase-injective 10 i j (cong tail′ l)
    where l : famC φ ∷ charsInBase 10 i ≡ famC ψ ∷ charsInBase 10 j
          l = primStringFromListInjective (famC φ ∷ charsInBase 10 i) (famC ψ ∷ charsInBase 10 j) (cong part₂ e)

nameOf-inj : ∀ {i j} → nameOf i ≡ nameOf j → i ≡ j
nameOf-inj e = Data.Product.Base.proj₂ (nameF-inj e)

jl-inj : ∀ {j j′ m m′} → jl j m ≡ jl j′ m′ → j ≡ j′ × m ≡ m′
jl-inj e = nameOf-inj (cong LabelId.owner e) , suc-injective (cong LabelId.idx e)

------------------------------------------------------------------------
-- 2. ★ AN IMAGE'S LABELS: a block's (`jl`), or its trampoline's own (the block's name, the path `0`:
-- `Emit.labOf` at `e-thunk (tl j)`; a null-nil list's copy and free trampolines branch).
------------------------------------------------------------------------

-- (plan 0.159 arm 2 B: a function of either family's, `Lower.nameF`; `jl j k` is the block family's)
data ImgLab : LabelId → Set where
  i-jl : ∀ φ j k → ImgLab (mkLabelId (nameF φ j) [] (suc k))
  i-tr : ∀ φ j k → ImgLab (mkLabelId (nameF φ j) (0 ∷ []) (suc k))

-- either is owned by a function's name
img-owner : ∀ {l} → ImgLab l → Σ (Fam × ℕ) λ q → LabelId.owner l ≡ nameF (Data.Product.Base.proj₁ q) (Data.Product.Base.proj₂ q)
img-owner (i-jl φ j k) = (φ , j) , refl
img-owner (i-tr φ j k) = (φ , j) , refl
