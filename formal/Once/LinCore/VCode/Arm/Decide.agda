-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Decide — the arms' covers decided: a value with its equation (`got`), a test that holds
-- (`isT`), two lists of names equal (`eqL`). (The covers' private copies: `ListMap.Cover`, `TreeWalk.CoverSum`,
-- `TreeWrite.Cover`, `TreeWrite.CoverB`, `Walk.CoverRev`, `Walk.Read`, to move here.)
------------------------------------------------------------------------

module Once.LinCore.VCode.Arm.Decide where

open import Data.Nat using (ℕ)
import Data.Nat
open import Data.List.Base using (List)
import Data.List.Properties
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _,_)
open import Data.Bool.Base using (Bool; true; false)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)

got : ∀ {A : Set} (m : Maybe A) → Maybe (Σ A λ x → m ≡ just x)
got (just x) = just (x , refl)
got nothing  = nothing

isT : (b : Bool) → Maybe (b ≡ true)
isT true  = just refl
isT false = nothing

ofDec : ∀ {P : Set} → Dec P → Maybe P
ofDec (yes p) = just p
ofDec (no _)  = nothing

eqL : (a b : List ℕ) → Maybe (a ≡ b)
eqL a b = ofDec (Data.List.Properties.≡-dec Data.Nat._≟_ a b)
