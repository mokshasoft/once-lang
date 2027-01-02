-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Machine.Straight — plan 0.159 P1: ★ AN INSTRUCTION IS A CALL OR STRAIGHT. `Machine.stepS`
-- splits the three calls off and runs every other instruction by `Step.stepI`, the code moving to its tail.
-- A proof about every step splits on `headed`, not on the instructions: a new straight instruction is one
-- line here.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.VCode.Machine.Straight (fmt : TargetNum) where

open import Data.Nat using (ℕ)
open import Data.Bool using (if_then_else_)
open import Data.List.Base using (List)
open import Data.Product.Base using (proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Once.LinCore.Core.FlatTypes using (Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (AbstractInstr; LocState; module LocState)
open import Once.LinCore.VCode.Syntax fmt

-- ★ what a straight instruction is: the machine steps it by `stepI`, to its tail
record Straight {N : Set} (i : VIns N) : Set₁ where
  field
    steps : ∀ {FS : FrameSemantics} (_≟_ : DecidableEquality N) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun N → ℕ)
              (let open Machine {FS} _≟_ ldConst fr using (vstate; stepS; Susp) ; open Step {FS} _≟_ ldConst using (Env; Mem; module Mem; stepI))
              P b bl c (e : Env) (m : Mem) (st : List Susp)
          → stepS P (vstate b bl (i ⨾ c) e m st)
            ≡ (if LocState.halted (Mem.loc m) then vstate b bl (i ⨾ c) e m st else vstate b bl c (proj₁ (stepI i e m)) (proj₂ (stepI i e m)) st)

data Headed {N : Set} : VIns N → Set₁ where
  hd-call     : ∀ {f as rs} → Headed (vcall f as rs)
  hd-callt    : ∀ {f as rs} → Headed (vcallt f as rs)
  hd-callc    : ∀ {x w as rs} → Headed (vcallc x w as rs)
  hd-straight : ∀ {i} → Straight i → Headed i

headed : ∀ {N} (i : VIns N) → Headed i
headed (vcall f as rs)    = hd-call
headed (vcallt f as rs)   = hd-callt
headed (vcallc x w as rs) = hd-callc
headed (vmov d s)         = hd-straight record { steps = λ _ _ _ _ _ _ _ _ _ _ → refl }
headed (vld d p k)        = hd-straight record { steps = λ _ _ _ _ _ _ _ _ _ _ → refl }
headed (vst p k s)        = hd-straight record { steps = λ _ _ _ _ _ _ _ _ _ _ → refl }
headed (vaddr d p k)      = hd-straight record { steps = λ _ _ _ _ _ _ _ _ _ _ → refl }
headed (valloc d k)       = hd-straight record { steps = λ _ _ _ _ _ _ _ _ _ _ → refl }
headed (vfree p k)        = hd-straight record { steps = λ _ _ _ _ _ _ _ _ _ _ → refl }
headed (vfreec f l k)     = hd-straight record { steps = λ _ _ _ _ _ _ _ _ _ _ → refl }
headed (vpush s)          = hd-straight record { steps = λ _ _ _ _ _ _ _ _ _ _ → refl }
headed (vpop d)           = hd-straight record { steps = λ _ _ _ _ _ _ _ _ _ _ → refl }
headed (vpushz p k)       = hd-straight record { steps = λ _ _ _ _ _ _ _ _ _ _ → refl }
headed (vtake d k)        = hd-straight record { steps = λ _ _ _ _ _ _ _ _ _ _ → refl }
headed (vgive s k)        = hd-straight record { steps = λ _ _ _ _ _ _ _ _ _ _ → refl }
headed (vbump d k)        = hd-straight record { steps = λ _ _ _ _ _ _ _ _ _ _ → refl }
headed (vbumpt d k)       = hd-straight record { steps = λ _ _ _ _ _ _ _ _ _ _ → refl }
headed vfits              = hd-straight record { steps = λ _ _ _ _ _ _ _ _ _ _ → refl }
headed (vroom n)          = hd-straight record { steps = λ _ _ _ _ _ _ _ _ _ _ → refl }
headed (vkeep s)          = hd-straight record { steps = λ _ _ _ _ _ _ _ _ _ _ → refl }
headed (vlit d v)         = hd-straight record { steps = λ _ _ _ _ _ _ _ _ _ _ → refl }
headed (vtag d t)         = hd-straight record { steps = λ _ _ _ _ _ _ _ _ _ _ → refl }
headed (vcode d ℓ)        = hd-straight record { steps = λ _ _ _ _ _ _ _ _ _ _ → refl }
headed (vop s as rs)      = hd-straight record { steps = λ _ _ _ _ _ _ _ _ _ _ → refl }
headed (vnz d s)          = hd-straight record { steps = λ _ _ _ _ _ _ _ _ _ _ → refl }
headed (vz d s)           = hd-straight record { steps = λ _ _ _ _ _ _ _ _ _ _ → refl }
