-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Target.RiscV64.VRSig — plan 0.159 (D742): ★ `VApex.Apex.Rest`'s `rsig` at
-- RiscV64: the frame semantics' `fs-rsig` is its `RegSigop.arch`'s `inline`, the three-address chain
-- (by refl), so `VApexRSig` gives a recognised add on registers.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Data.Bool.Base using (true)
open import Once.IR.Semantics.Trace using (Interp)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics)
open import Once.CCC.Target.RiscV64.FrameInstantiation using (rv64-frame-semantics)
import Once.CCC.Target.RiscV64.RegSigop
import Once.LinCore.VApexRSig
import Once.LinCore.Core
import Once.LinCore.CoreOpt

module Once.CCC.Target.RiscV64.VRSig where

rsig-riscv64 : ∀ (ι : Interp) (s : Once.LinCore.Core.Sig (fs-numerics (rv64-frame-semantics ι)))
             → Once.LinCore.CoreOpt.isAdd (fs-numerics (rv64-frame-semantics ι)) s ≡ true
             → FrameSemantics.fs-rsig (rv64-frame-semantics ι) (Once.LinCore.Core.Sig.info s) ≡ true
rsig-riscv64 ι = Once.LinCore.VApexRSig.rsig-three (fs-numerics (rv64-frame-semantics ι)) (rv64-frame-semantics ι)
                   Once.CCC.Target.RiscV64.RegSigop.arch (λ si → refl)
