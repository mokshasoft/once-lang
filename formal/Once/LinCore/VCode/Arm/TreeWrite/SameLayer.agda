-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.SameLayer — plan 0.159, the other tree walks, map B17: two layers the same, decided
-- (`nothing` where they are not, or the decision does not look): a tree map's answer layer read as the walked tree's
-- (`Shape.TreeMapLands.TML.map-land`, `Passes.WalkDecided`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; cong₂)
open import Once.Spec.Numerics using (TargetNum)
open import Once.LinCore.Core.FlatTypes using (int; float)

module Once.LinCore.VCode.Arm.TreeWrite.SameLayer (fmt : TargetNum) where

open import Once.LinCore.Core.Syntax fmt using (LF; Idf; Kone; Kzero; Kb; Kμ; _⊕f_; _⊗f_)

eqF? : (G H : LF) → Maybe (G ≡ H)
eqF? Idf        Idf        = just refl
eqF? Kone       Kone       = just refl
eqF? Kzero      Kzero      = just refl
eqF? (Kb int)   (Kb int)   = just refl
eqF? (Kb float) (Kb float) = just refl
eqF? (Kμ G)     (Kμ H)     = eqF? G H >>= λ e → just (cong Kμ e)
eqF? (G ⊕f H)   (I ⊕f J)   = eqF? G I >>= λ e₁ → eqF? H J >>= λ e₂ → just (cong₂ _⊕f_ e₁ e₂)
eqF? (G ⊗f H)   (I ⊗f J)   = eqF? G I >>= λ e₁ → eqF? H J >>= λ e₂ → just (cong₂ _⊗f_ e₁ e₂)
{-# CATCHALL #-}
eqF? G H = nothing
