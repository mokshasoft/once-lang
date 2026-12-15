-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Target.X86-64.VCode.RegisterAdd (was `Target.X86-64.VRSig`, T4b) — plan 0.159 (D742): ★ `VCode.Apex.BaseSimulation.Apex.Rest`'s `rsig` at
-- X86-64: the frame semantics' `fs-rsig` is its `RegSigop.arch`'s `inline`, the two-address chain
-- (by refl), so `VCode.Arm.Monoid.RegisterOp` gives a recognised add on registers.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Data.Bool.Base using (true)
open import Once.IR.Semantics.Trace using (Interp)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics)
open import Once.CCC.Target.X86-64.FrameInstantiation using (x86-64-frame-semantics)
import Once.CCC.Target.X86-64.RegSigop
import Once.CCC.Machine.SMCore
import Once.LinCore.VCode.Arm.Monoid.RegisterOp
import Once.LinCore.Core.Syntax
import Once.LinCore.CoreOpt.Recognise.Table

open import Once.Spec.Name using (CanonicalName)
open import Data.Nat.Base using (ℕ)
module Once.CCC.Target.X86-64.VCode.RegisterAdd where

rsig-x86-64 : ∀ (ι : Interp) (rooms : CanonicalName → ℕ) e (s : Once.LinCore.Core.Syntax.Sig (fs-numerics (x86-64-frame-semantics ι rooms)))
            → Once.LinCore.CoreOpt.Recognise.Table.isOp (fs-numerics (x86-64-frame-semantics ι rooms)) e s ≡ true
            → ∀ ls → FrameSemantics.fs-rsig (x86-64-frame-semantics ι rooms) (Once.LinCore.Core.Syntax.Sig.info s) ls ≡ true
rsig-x86-64 ι rooms = Once.LinCore.VCode.Arm.Monoid.RegisterOp.rsig-two (fs-numerics (x86-64-frame-semantics ι rooms)) (x86-64-frame-semantics ι rooms)
                  Once.CCC.Target.X86-64.RegSigop.arch (Once.CCC.Machine.SMCore.RegOps.inlineL Once.CCC.Target.X86-64.RegSigop.reg-ops) (λ si ls → refl)
