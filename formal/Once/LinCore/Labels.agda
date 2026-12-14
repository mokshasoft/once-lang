-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.Labels — plan 0.146 B1.4b (D436, step 3): the image's jump
-- labels, part 1: the code that has none.
--
-- Code that defines no jump label and no callable entry is LABEL-FREE (`NoLab`).
-- (The slot lowering's per-code proofs, the moves' and `Free`, went with it,
-- plan 0.159 T5.)
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _∸_; _⊔_)
open import Data.Bool using (true; false; if_then_else_)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.All.Properties using (++⁺)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base)
import Once.Spec.Type as ST
open import Once.SigOp.Info using (module SigOpInfo)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Label using (e-thunk)

module Once.LinCore.Labels
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where


module NoLabels {FS : FrameSemantics} where
  open import Once.CCC.Machine.Flat using (module FlatMachine)
  open FlatMachine {FS} using (label-of?; entry-of?)

  -- an instruction that defines a jump label or a callable entry is MARKED;
  -- `NoLab` code defines neither (each proof below is the same `refl`, as
  -- both scans reduce on a concrete instruction)
  both : ∀ {A B : Set} → Maybe A → Maybe B → Maybe ⊤
  both nothing  nothing  = nothing
  both nothing  (just _) = just tt
  both (just _) _        = just tt

  mark : AbstractInstr → Maybe ⊤
  mark x = both (label-of? x) (entry-of? x)

  mark-l : ∀ x → mark x ≡ nothing → label-of? x ≡ nothing
  mark-l x e = go (label-of? x) (entry-of? x) e
    where go : ∀ {A B : Set} (a : Maybe A) (b : Maybe B) → both a b ≡ nothing → a ≡ nothing
          go nothing nothing refl = refl

  mark-e : ∀ x → mark x ≡ nothing → entry-of? x ≡ nothing
  mark-e x e = go (label-of? x) (entry-of? x) e
    where go : ∀ {A B : Set} (a : Maybe A) (b : Maybe B) → both a b ≡ nothing → b ≡ nothing
          go nothing nothing refl = refl

  NoLab : AbstractTrace → Set
  NoLab = All (λ x → mark x ≡ nothing)

  nl : ∀ xs {ys} → NoLab xs → NoLab ys → NoLab (xs ++ ys)
  nl xs p q = ++⁺ p q
