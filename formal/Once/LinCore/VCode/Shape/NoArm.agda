-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Shape.NoArm — plan 0.159 (the narrowing): ★ NO KEY OF THE UNIVERSE IS ITS OWN LOOP.
--
-- A key whose block is a loop of its own (`VCode.Sim.Base.WhichCall.ArmKey`: a store map's verdict, a tree's free
-- walk) owes its shape's proof (`Shape.OwedArmLands`); a program with none (list-sum: its one fold is a forward monoid
-- fold) owes nothing there. The condition is DECIDED per program (`noArm?`), as `Passes.Compiled.noPass?` is: the
-- postulates stand only in the other branch. `RecArms`: every arm key a rec key, the tree recursion's (plan 0.159 arm 2).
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

open import Once.LinCore.Image.Machine fmt bw using (Key; BSig; kfree; kcopy)
open import Once.LinCore.Core.Syntax fmt using (μt)
open import Data.Maybe.Base using (is-just)
open import Once.LinCore.Image.Universe fmt bw using (Univ; allK)
open import Once.LinCore.VCode.Sim.Base.WhichCall fmt ans bw using (ArmKey; NotArm; arm?; LFree; lfree?)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (recOn; listOn; walkOn; treeOf)
open import Data.Bool.Base using (Bool; true; false)
import Data.Bool.Properties
open import Relation.Binary.PropositionalEquality.Core using (_≡_)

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

-- ★ every arm key of the universe is a rec key (`recOn`: the tree recursion, whose ops `Arm.Recursion.Ops` proves);
-- DECIDED, as `noArm?` (which it extends: a universe with no arm key has none other)
-- (the drop of an owned list) …or a list's free (`LFree`: its call lands by `Shape.ListFreeLands`)
RecArm : ∀ {σ : BSig} → Key σ → Set
RecArm κ = NotArm κ ⊎ (recOn κ ≡ true ⊎ LFree κ)

RecArms : Univ → Set
RecArms U = All (λ x → RecArm (proj₂ x)) (allK U)

private
  recArm-by : ∀ {σ : BSig} {κ : Key σ} → ArmKey κ → Dec (recOn κ ≡ true) → Dec (LFree κ) → Dec (RecArm κ)
  recArm-by a (yes r) l       = yes (inj₂ (inj₁ r))
  recArm-by a (no ¬r) (yes l) = yes (inj₂ (inj₂ l))
  recArm-by a (no ¬r) (no ¬l) = no λ { (inj₁ na) → na a ; (inj₂ (inj₁ r)) → ¬r r ; (inj₂ (inj₂ l)) → ¬l l }

  recArm? : ∀ {σ : BSig} (κ : Key σ) → ArmKey κ ⊎ NotArm κ → Dec (RecArm κ)
  recArm? κ (inj₁ a)  = recArm-by a (recOn κ Data.Bool.Properties.≟ true) (lfree? κ)
  recArm? κ (inj₂ na) = yes (inj₁ na)

recArms? : ∀ U → Dec (RecArms U)
recArms? U = all? (λ x → recArm? (proj₂ x) (arm? (proj₂ x))) (allK U)

-- ★ (plan 0.159 arm 5 B2) every arm key a rec key or a list write's (`listOn`, whose call lands by what its key owes:
-- `Sim.Base.ListArm`); DECIDED, as `recArms?` (which it extends)
ListArm : ∀ {σ : BSig} → Key σ → Set
ListArm κ = RecArm κ ⊎ listOn κ ≡ true

ListArms : Univ → Set
ListArms U = All (λ x → ListArm (proj₂ x)) (allK U)

private
  listArm-by : ∀ {σ : BSig} {κ : Key σ} → Dec (RecArm κ) → Dec (listOn κ ≡ true) → Dec (ListArm κ)
  listArm-by (yes r) l       = yes (inj₁ r)
  listArm-by (no ¬r) (yes l) = yes (inj₂ l)
  listArm-by (no ¬r) (no ¬l) = no λ { (inj₁ r) → ¬r r ; (inj₂ l) → ¬l l }

listArms? : ∀ U → Dec (ListArms U)
listArms? U = all? (λ x → listArm-by (recArm? (proj₂ x) (arm? (proj₂ x))) (listOn (proj₂ x) Data.Bool.Properties.≟ true)) (allK U)


-- (the other tree walks, drop D3, D2) a tree's free or copy, the lowering's own blocks (`Lowering.treeFreeOr`,
-- `treeCopyOr`: `treeOf` reads the tree's fields), whose calls land by `Shape.FreeLands`, `Shape.CopyLands`
treeOn : ∀ {σ : BSig} → Key σ → Bool
treeOn (kfree (μt F)) = is-just (treeOf F)
treeOn (kcopy (μt F)) = is-just (treeOf F)
{-# CATCHALL #-}
treeOn κ              = false

-- ★ (plan 0.159, the other tree walks W7) every arm key a list arm, a tree walk's (`walkOn`, whose call lands by
-- `Shape.WalkLands`) or a tree's free or copy (`treeOn`); DECIDED, as `listArms?` (which it extends)
WalkArm : ∀ {σ : BSig} → Key σ → Set
WalkArm κ = ListArm κ ⊎ (walkOn κ ≡ true ⊎ treeOn κ ≡ true)

WalkArms : Univ → Set
WalkArms U = All (λ x → WalkArm (proj₂ x)) (allK U)

private
  walkArm-by : ∀ {σ : BSig} {κ : Key σ} → Dec (ListArm κ) → Dec (walkOn κ ≡ true) → Dec (treeOn κ ≡ true) → Dec (WalkArm κ)
  walkArm-by (yes l) w fo             = yes (inj₁ l)
  walkArm-by (no ¬l) (yes w) fo       = yes (inj₂ (inj₁ w))
  walkArm-by (no ¬l) (no ¬w) (yes fo) = yes (inj₂ (inj₂ fo))
  walkArm-by (no ¬l) (no ¬w) (no ¬f)  = no λ { (inj₁ l) → ¬l l ; (inj₂ (inj₁ w)) → ¬w w ; (inj₂ (inj₂ fo)) → ¬f fo }

walkArms? : ∀ U → Dec (WalkArms U)
walkArms? U = all? (λ x → walkArm-by (listArm-by (recArm? (proj₂ x) (arm? (proj₂ x))) (listOn (proj₂ x) Data.Bool.Properties.≟ true))
                                     (walkOn (proj₂ x) Data.Bool.Properties.≟ true) (treeOn (proj₂ x) Data.Bool.Properties.≟ true)) (allK U)
