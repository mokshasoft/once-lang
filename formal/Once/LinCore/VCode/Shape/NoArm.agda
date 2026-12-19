-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Shape.NoArm — plan 0.159 (the narrowing): ★ NO KEY OF THE UNIVERSE IS ITS OWN LOOP.
--
-- A key whose block is a loop of its own (`VCode.Sim.Base.WhichCall.ArmKey`: a store map's verdict, a tree's free
-- walk) owes its shape's proof (`Shape.OwedArmLands`); a program with none (list-sum: its one fold is a forward monoid
-- fold) owes nothing there. The condition is DECIDED per program (`noArm?`), as `Passes.Compiled.noPass?` is: the
-- postulates stand only in the other branch.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; all?; lookup)
open import Relation.Nullary using (Dec; yes; no)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.VCode.Shape.NoArm (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Image.Machine fmt bw using (Key; BSig)
open import Once.LinCore.Image.Universe fmt bw using (Univ; allK)
open import Once.LinCore.VCode.Sim.Base.WhichCall fmt ans bw using (ArmKey; NotArm; arm?)

NoArm : Univ → Set
NoArm U = All (λ x → NotArm (proj₂ x)) (allK U)

private
  notArm? : ∀ {σ : BSig} {κ : Key σ} → ArmKey κ ⊎ NotArm κ → Dec (NotArm κ)
  notArm? (inj₁ a)  = no (λ na → na a)
  notArm? (inj₂ na) = yes na

noArm? : ∀ U → Dec (NoArm U)
noArm? U = all? (λ x → notArm? (arm? (proj₂ x))) (allK U)

-- ★ a key of such a universe is no arm
no-arm : ∀ {U σ} {κ : Key σ} → NoArm U → (σ , κ) ∈ allK U → NotArm κ
no-arm na p = lookup na p
