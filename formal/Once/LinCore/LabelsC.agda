-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.LabelsC — plan 0.146 B1.4b (D436, step 3): the image's jump
-- labels, part 2: a lowered code's labels.
--
-- `lowC φ j m fin c` from label counter `m` to `n` defines exactly labels
-- `jl j k` of block `j`, each `k` in the window `[m, n)` and no two alike
-- (`Ok`): the counter threads distinct indices, a `case`/`ecase` takes one,
-- a loop three. The algebra is `CCC.Codegen.LabelDefs`' (`Dst`, `Dj`,
-- `Win`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_; _∸_; _≤_; _<_; s≤s; z≤n)
open import Data.Nat.Properties using (≤-refl; ≤-trans; n≤1+n)
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.List.Properties using (map-++)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.All.Properties using () renaming (++⁺ to All-++⁺)
open import Data.List.Relation.Unary.AllPairs using ([]; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (_×_; _,_; proj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; refl; sym; trans; cong; cong₂)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Label using (LabelId; EntryId)
open import Once.CCC.Codegen.LabelDefs using (Dst; Dj; Win; dj-sym; dj-++ʳ; dst-++; dj-win; win-weaken; fresh-below)

module Once.LinCore.LabelsC
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.Core.FlatTypes using (Base; Lit)
open import Once.IR.Semantics.Trace using (T; call)
open import Once.LinCore.Core.Meaning fmt ans
open import Once.LinCore.Image.Machine fmt bw
open import Once.LinCore.Image.Universe fmt bw
open Univ using (tys; nus)
open import Once.LinCore.Lower fmt bw
import Data.Nat.Properties
open import Relation.Nullary.Negation.Core using (¬_)
open import Once.LinCore.Labels fmt ans bw

module LabsC {FS : FrameSemantics} where
  open import Once.CCC.Machine.Flat using (module FlatMachine)
  open FlatMachine {FS} using (label-of?; entry-of?)
  open NoLabels {FS}

  ----------------------------------------------------------------------
  -- 1. A TRACE'S LABELS.
  ----------------------------------------------------------------------

  lab : Maybe LabelId → List LabelId → List LabelId
  lab (just l) r = l ∷ r
  lab nothing  r = r

  Labs : AbstractTrace → List LabelId
  Labs []       = []
  Labs (x ∷ xs) = lab (label-of? x) (Labs xs)

  Labs-++ : ∀ xs ys → Labs (xs ++ ys) ≡ Labs xs ++ Labs ys
  Labs-++ []       ys = refl
  Labs-++ (x ∷ xs) ys = go (label-of? x)
    where
      go : ∀ mo → lab mo (Labs (xs ++ ys)) ≡ lab mo (Labs xs) ++ Labs ys
      go (just l) = cong (l ∷_) (Labs-++ xs ys)
      go nothing  = Labs-++ xs ys

  Labs-nl : ∀ {xs} → NoLab xs → Labs xs ≡ []
  Labs-nl {[]}     []      = refl
  Labs-nl {x ∷ xs} (e ∷ p) = go (label-of? x) (mark-l x e)
    where
      go : ∀ mo → mo ≡ nothing → lab mo (Labs xs) ≡ []
      go nothing refl = Labs-nl p

  -- …and its callable entries
  ent : Maybe EntryId → List EntryId → List EntryId
  ent (just e) r = e ∷ r
  ent nothing  r = r

  Ents : AbstractTrace → List EntryId
  Ents []       = []
  Ents (x ∷ xs) = ent (entry-of? x) (Ents xs)

  Ents-++ : ∀ xs ys → Ents (xs ++ ys) ≡ Ents xs ++ Ents ys
  Ents-++ []       ys = refl
  Ents-++ (x ∷ xs) ys = go (entry-of? x)
    where
      go : ∀ mo → ent mo (Ents (xs ++ ys)) ≡ ent mo (Ents xs) ++ Ents ys
      go (just e) = cong (e ∷_) (Ents-++ xs ys)
      go nothing  = Ents-++ xs ys

  Ents-nl : ∀ {xs} → NoLab xs → Ents xs ≡ []
  Ents-nl {[]}     []      = refl
  Ents-nl {x ∷ xs} (e ∷ p) = go (entry-of? x) (mark-e x e)
    where
      go : ∀ mo → mo ≡ nothing → ent mo (Ents xs) ≡ []
      go nothing refl = Ents-nl p

  ----------------------------------------------------------------------
  -- 2. ★ BLOCK `j`'s LABELS IN A WINDOW, DISTINCT.
  ----------------------------------------------------------------------

  record Ok (j a b : ℕ) (xs : AbstractTrace) : Set where
    constructor ok
    field
      idxs : List ℕ
      eq  : Labs xs ≡ map (jl j) idxs
      win : Win a b idxs
      dst : Dst idxs
      ne  : Ents xs ≡ []
  open Ok

  ok-nl : ∀ {j a b xs} → NoLab xs → Ok j a b xs
  ok-nl p = ok [] (Labs-nl p) [] [] (Ents-nl p)

  widen : ∀ {j a b a′ b′ xs} → a′ ≤ a → b ≤ b′ → Ok j a b xs → Ok j a′ b′ xs
  widen l r (ok ks e w d n) = ok ks e (win-weaken l r w) d n

  join : ∀ {j a b xs ys} (o₁ : Ok j a b xs) (o₂ : Ok j a b ys) → Dj (idxs o₁) (idxs o₂) → Ok j a b (xs ++ ys)
  join {j} {xs = xs} {ys} (ok k₁ e₁ w₁ d₁ n₁) (ok k₂ e₂ w₂ d₂ n₂) dj =
    ok (k₁ ++ k₂) (trans (Labs-++ xs ys) (trans (cong₂ _++_ e₁ e₂) (sym (map-++ (jl j) k₁ k₂))))
       (All-++⁺ w₁ w₂) (dst-++ d₁ d₂ dj) (trans (Ents-++ xs ys) (cong₂ _++_ n₁ n₂))

  -- label-free code in front
  ok-pre : ∀ {j a b xs} P → NoLab P → Ok j a b xs → Ok j a b (P ++ xs)
  ok-pre P p o = join (ok-nl p) o []

  -- a label defined in front
  ok-lab : ∀ {j a b xs} k → a ≤ k → k < b → (o : Ok j a b xs) → All (k ≢_) (idxs o) → Ok j a b (instr-ctrl (c-label (jl j k)) ∷ xs)
  ok-lab {j} k a≤k k<b (ok ks e w d n) fr = ok (k ∷ ks) (cong (jl j k ∷_) e) ((a≤k , k<b) ∷ w) (fr ∷ d) n

  -- a code's counter and labels
  Good : ℕ → ℕ → AbstractTrace × ℕ → Set
  Good j m (xs , n) = m ≤ n × Ok j m n xs

  plainOk : ∀ {j m xs n} → n ≡ m → NoLab xs → Good j m (xs , n)
  plainOk refl p = ≤-refl , ok-nl p
