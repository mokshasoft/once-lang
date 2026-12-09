-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Target.X86-32.VRSig — plan 0.159 (D742): ★ `VApex.Apex.Rest`'s `rsig` at
-- X86-32: the frame semantics' `fs-rsig` is its `RegSigop.arch`'s `inline`, the two-address chain
-- (by refl), so `VApexRSig` gives a recognised add on registers.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Data.Bool.Base using (true)
open import Once.IR.Semantics.Trace using (Interp)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics)
open import Once.CCC.Target.X86-32.FrameInstantiation using (x86-32-frame-semantics)
import Once.CCC.Target.X86-32.RegSigop
import Once.LinCore.VApexRSig
import Once.LinCore.Core
import Once.LinCore.CoreOpt

module Once.CCC.Target.X86-32.VRSig where

rsig-x86-32 : ∀ (ι : Interp) (s : Once.LinCore.Core.Sig (fs-numerics (x86-32-frame-semantics ι)))
            → Once.LinCore.CoreOpt.isAdd (fs-numerics (x86-32-frame-semantics ι)) s ≡ true
            → FrameSemantics.fs-rsig (x86-32-frame-semantics ι) (Once.LinCore.Core.Sig.info s) ≡ true
rsig-x86-32 ι = Once.LinCore.VApexRSig.rsig-two (fs-numerics (x86-32-frame-semantics ι)) (x86-32-frame-semantics ι)
                  Once.CCC.Target.X86-32.RegSigop.arch (λ si → refl)
