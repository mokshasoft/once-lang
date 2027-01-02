-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Image.ThroughRegisterTags — plan 0.159 step 4a (3g): a stretch's stack budget, and which labels it names, are the
-- same through the frame's register (`Image.ThroughRegister.Via`), so the plain image's tags are the emitted one's.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (AbstractReg)

module Once.LinCore.VCode.Image.ThroughRegisterTags {FS : FrameSemantics} (rF : AbstractReg) where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂)
open import Once.CCC.Label using (LabelId)
open import Once.LinCore.Image.LabelNames {FS} using (names)
open import Once.LinCore.Resources.StackBound {FS}
open import Once.LinCore.StackTag {FS} using (module Tags; gf-cons; GuardT)
open import Once.LinCore.VCode.Image.ThroughRegister {FS} rF using (Sw; same; sw-ld; sw-st; sw-ad₀; sw-ad; Via; []; _∷_; back; back-own; fore-own; ctrl-own; ctrl-fore)

private
  opens-sw : ∀ {i i′} → Sw i i′ → opens i′ ≡ opens i
  opens-sw same     = refl
  opens-sw (sw-ld _ _) = refl
  opens-sw (sw-st _ _) = refl
  opens-sw (sw-ad₀ _)  = refl
  opens-sw (sw-ad _ _) = refl

  names-sw : ∀ {i i′} → Sw i i′ → names i′ ≡ names i
  names-sw same     = refl
  names-sw (sw-ld _ _) = refl
  names-sw (sw-st _ _) = refl
  names-sw (sw-ad₀ _)  = refl
  names-sw (sw-ad _ _) = refl

-- ★ the budget at a pc
budget : ∀ {C R} → Via C R → ∀ g p → Gf g R p ≡ Gf g C p
budget v       g zero    = refl
budget []      g (suc p) = refl
budget (_∷_ {i} {i′} {C} {R} s v) g (suc p) =
  trans (gf-cons g i′ R p) (trans (cong (λ m → Gf (pickB m g) R p) (opens-sw s)) (trans (budget v (pickB (opens i) g) p) (sym (gf-cons g i C p))))

-- ★★ the tags
module _ (Lab : LabelId → ℕ → Set) (Bud : ℕ → ℕ) where
  open Tags Lab Bud using (Tag)

  tags : ∀ {C R g} → Via C R → Tag g C → Tag g R
  tags {g = g} v t q l e n =
    let (i , s , f) = back v q e
        (j , lj , b) = t q l f (trans (sym (names-sw s)) n)
    in j , lj , trans (budget v g q) b

-- ★★ what stands before an entry
guards : ∀ {C R} → Via C R → GuardT C → GuardT R
guards v g p ℓ bb e = by (g p ℓ bb (back-own v p (ctrl-own _) e))
  where
    by : _ → _
    by (q , z , inj₁ (l , f))        = q , z , inj₁ (l , fore-own v q (ctrl-fore _) f)
    by (q , z , inj₂ (inj₁ (b , f))) = q , z , inj₂ (inj₁ (b , fore-own v q (ctrl-fore _) f))
    by (q , z , inj₂ (inj₂ f))       = q , z , inj₂ (inj₂ (fore-own v q (ctrl-fore _) f))
