-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VApexInst — plan 0.159 (D743 item 2): ★ THE EMISSION'S
-- INSTANTIATION (`EmitRegEx.Inst ro`, D656) of a frame semantics whose
-- register SigOps ARE the emission's: `fs-rsig` is `RegOps.inline ro` and
-- `fs-memop` is `RegOps.mem-opnd ro` (every arch's `FrameInstantiation`,
-- by definition). `inl` then holds of every SigOp the emission inlines, not
-- only of a recognised add (`VApexRSig`); `memop` likewise. Each arch
-- supplies the two equations (`Target.<arch>.VInst`, by `refl`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Relation.Binary.PropositionalEquality.Core using (_≡_; trans)
open import Once.Spec.Numerics using (TargetNum)
open import Once.SigOp.Info using (SigOpInfo)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (RegOps)
import Once.LinCore.EmitRegEx

module Once.LinCore.VApexInst (fmt : TargetNum) {FS : FrameSemantics} where

-- ★★ the instantiation, from the arch's register SigOps being the emission's
inst-of : ∀ (ro : RegOps)
        → (∀ {A B} (si : SigOpInfo A B) → FrameSemantics.fs-rsig FS si ≡ RegOps.inline ro si)
        → FrameSemantics.fs-memop FS ≡ RegOps.mem-opnd ro
        → Once.LinCore.EmitRegEx.Inst fmt {FS} ro
inst-of ro rs mo = record { inl = λ si h → trans (rs si) h ; memop = λ h → trans mo h }
