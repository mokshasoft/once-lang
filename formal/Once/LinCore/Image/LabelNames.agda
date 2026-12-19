-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.Image.LabelNames — the label an instruction names (a label's own, a jump's or a branch's
-- target), and a place in two codes joined is in one of them. (Both were `LinCore.StackTag`'s; the labels'
-- proofs need them without the stack's.)
------------------------------------------------------------------------

open import Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong)
open import Once.CCC.Label using (LabelId)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Machine.Footprint using (ctrl-of)

module Once.LinCore.Image.LabelNames {FS : FrameSemantics} where

open FlatMachine {FS} using (fetch)

namesC : FlatCtrl → Maybe LabelId
namesC (c-label l)           = just l
namesC (c-jmp l)             = just l
namesC (c-branch-tag-zero l) = just l
namesC (c-branch-reg _ _ l)  = just l
{-# CATCHALL #-}
namesC _                     = nothing

-- the label a label, a jump or a branch names
-- D528: a function of the footprint's `ctrl-of`
names-at : Maybe FlatCtrl → Maybe LabelId
names-at (just c) = namesC c
names-at nothing  = nothing

names : AbstractInstr → Maybe LabelId
names i = names-at (ctrl-of i)

fetch-split : ∀ xs ys q {x} → fetch (xs ++ ys) q ≡ just x
            → fetch xs q ≡ just x ⊎ Σ ℕ (λ q′ → q ≡ length xs + q′ × fetch ys q′ ≡ just x)
fetch-split []       ys q       e = inj₂ (q , refl , e)
fetch-split (y ∷ xs) ys zero    e = inj₁ e
fetch-split (y ∷ xs) ys (suc q) e = up (fetch-split xs ys q e)
  where
    up : ∀ {x} → fetch xs q ≡ just x ⊎ Σ ℕ (λ q′ → q ≡ length xs + q′ × fetch ys q′ ≡ just x)
       → fetch (y ∷ xs) (suc q) ≡ just x ⊎ Σ ℕ (λ q′ → suc q ≡ length (y ∷ xs) + q′ × fetch ys q′ ≡ just x)
    up (inj₁ e′)              = inj₁ e′
    up (inj₂ (q′ , eq , e′)) = inj₂ (q′ , cong suc eq , e′)
