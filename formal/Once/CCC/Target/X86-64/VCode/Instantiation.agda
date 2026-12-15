-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Target.X86-64.VCode.Instantiation (was `Target.X86-64.VInst`, T4b) — plan 0.159 (D743 items 2, 3): ★ the emission's
-- facts the arch supplies at X86-64: the instantiation `VCode.Emit.RegisterResidue.Inst` at the
-- arch's register SigOps (`RegSigop.reg-ops`: the frame semantics' `fs-rsig` and
-- `fs-memop` are its `inline` and `mem-opnd`, by `refl`; `VCode.Apex.Instantiation.inst-of`), and
-- the emission's register count within the frame semantics' (`kg`: `arch-gp` is `fs-gp`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (_≤_)
open import Data.Nat.Properties using (≤-refl)
open import Relation.Binary.PropositionalEquality.Core using (refl; cong)
import Once.Arith.Machine.Chain
import Once.Arith.Machine.ChainLits
import Once.SigOp.Info
open import Once.IR.Semantics.Trace using (Interp)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics)
open import Once.CCC.Target.X86-64.FrameInstantiation using (x86-64-frame-semantics)
open import Once.Target.Arch using (x86-64; arch-gp)
import Once.CCC.Target.X86-64.RegSigop
import Once.LinCore.VCode.Emit.RegisterResidue
import Once.LinCore.VCode.Apex.Instantiation

open import Once.Spec.Name using (CanonicalName)
open import Data.Nat.Base using (ℕ)
module Once.CCC.Target.X86-64.VCode.Instantiation where

-- ★ the instantiation at the arch's register SigOps
inst-x86-64 : ∀ (ι : Interp) (rooms : CanonicalName → ℕ) → Once.LinCore.VCode.Emit.RegisterResidue.Inst (fs-numerics (x86-64-frame-semantics ι rooms)) {x86-64-frame-semantics ι rooms} Once.CCC.Target.X86-64.RegSigop.reg-ops
inst-x86-64 ι rooms = Once.LinCore.VCode.Apex.Instantiation.inst-of (fs-numerics (x86-64-frame-semantics ι rooms)) {x86-64-frame-semantics ι rooms} Once.CCC.Target.X86-64.RegSigop.reg-ops (λ si ls → refl)
    (λ si ls ls′ q → cong Once.Arith.Machine.Chain.safeDiv (Once.Arith.Machine.ChainLits.chainSemL-ext _ ls ls′ q (Once.SigOp.Info.SigOpInfo.sem si))) (λ ())
    refl (λ _ → refl) refl
    (λ si ls → refl) (λ si ls ls′ q → cong Once.Arith.Machine.Chain.divides (Once.Arith.Machine.ChainLits.chainSemL-ext _ ls ls′ q (Once.SigOp.Info.SigOpInfo.sem si))) (λ ())

-- ★ the emission's register count (`arch-gp`) within the frame semantics'
kg-x86-64 : ∀ (ι : Interp) (rooms : CanonicalName → ℕ) → arch-gp x86-64 ≤ FrameSemantics.fs-gp (x86-64-frame-semantics ι rooms)
kg-x86-64 ι rooms = ≤-refl
