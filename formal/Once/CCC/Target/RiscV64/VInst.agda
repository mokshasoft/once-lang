-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Target.RiscV64.VInst — plan 0.159 (D743 items 2, 3): ★ the emission's
-- facts the arch supplies at RiscV64: the instantiation `EmitRegEx.Inst` at the
-- arch's register SigOps (`RegSigop.reg-ops`: the frame semantics' `fs-rsig` and
-- `fs-memop` are its `inline` and `mem-opnd`, by `refl`; `VApexInst.inst-of`), and
-- the emission's register count within the frame semantics' (`kg`: `arch-gp` is `fs-gp`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (_≤_)
open import Data.Nat.Properties using (≤-refl)
open import Relation.Binary.PropositionalEquality.Core using (refl)
open import Once.IR.Semantics.Trace using (Interp)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics)
open import Once.CCC.Target.RiscV64.FrameInstantiation using (rv64-frame-semantics)
open import Once.Target.Arch using (riscv64; arch-gp)
import Once.CCC.Target.RiscV64.RegSigop
import Once.LinCore.EmitRegEx
import Once.LinCore.VApexInst

module Once.CCC.Target.RiscV64.VInst where

-- ★ the instantiation at the arch's register SigOps
inst-riscv64 : ∀ (ι : Interp) → Once.LinCore.EmitRegEx.Inst (fs-numerics (rv64-frame-semantics ι)) {rv64-frame-semantics ι} Once.CCC.Target.RiscV64.RegSigop.reg-ops
inst-riscv64 ι = Once.LinCore.VApexInst.inst-of (fs-numerics (rv64-frame-semantics ι)) {rv64-frame-semantics ι} Once.CCC.Target.RiscV64.RegSigop.reg-ops (λ si → refl) refl

-- ★ the emission's register count (`arch-gp`) within the frame semantics'
kg-riscv64 : ∀ (ι : Interp) → arch-gp riscv64 ≤ FrameSemantics.fs-gp (rv64-frame-semantics ι)
kg-riscv64 ι = ≤-refl
