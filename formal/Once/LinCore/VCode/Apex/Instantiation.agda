-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Apex.Instantiation (was `VApexInst`, T4b) — plan 0.159 (D743 item 2): ★ THE EMISSION'S
-- INSTANTIATION (`VCode.Emit.RegisterResidue.Inst ro`, D656) of a frame semantics whose
-- register SigOps ARE the emission's: `fs-rsig` is `RegOps.inline ro ∨ RegOps.inlineL ro` (plan 0.159: at the
-- operands' literals; `inlineL` read pointwise, and not at all without immediates) and
-- `fs-memop` and `fs-immop` are `RegOps.mem-opnd ro` and `imm-opnd ro` (every arch's `FrameInstantiation`,
-- by definition). `inl` then holds of every SigOp the emission inlines, not
-- only of a recognised add (`CoreOpt.Recognise.Table.isOp`); `memop` likewise. Each arch
-- supplies the equations (`Target.<arch>.VInst`, by `refl`); D788 adds the third, the
-- SigOps' clobbered block (`fs-sclob` is `RegOps.sig-clob ro`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Relation.Binary.PropositionalEquality.Core using (_≡_; trans)
open import Data.Bool using (Bool; true; false; _∨_)
open import Data.Nat using (ℕ)
open import Data.Maybe using (Maybe)
open import Once.Spec.Numerics using (TargetNum)
open import Once.SigOp.Info using (SigOpInfo)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (RegOps)
import Once.LinCore.VCode.Emit.RegisterResidue
import Once.LinCore.Compile.ImageAndFile
import Data.Nat.Properties
import Once.CCC.Codegen.AllocExpandClasses

module Once.LinCore.VCode.Apex.Instantiation (fmt : TargetNum) {FS : FrameSemantics} where

-- ★★ the instantiation, from the arch's register SigOps being the emission's
inst-of : ∀ (ro : RegOps)
        → (∀ {A B} (si : SigOpInfo A B) ls → FrameSemantics.fs-rsig FS si ls ≡ (RegOps.inline ro si ∨ RegOps.inlineL ro si ls))
        → (∀ {A B} (si : SigOpInfo A B) (ls ls′ : ℕ → Maybe ℕ) → (∀ i → ls i ≡ ls′ i) → RegOps.inlineL ro si ls ≡ RegOps.inlineL ro si ls′)
        → (RegOps.imm-opnd ro ≡ false → ∀ {A B} (si : SigOpInfo A B) ls → RegOps.inlineL ro si ls ≡ RegOps.inline ro si)
        → FrameSemantics.fs-memop FS ≡ RegOps.mem-opnd ro
        → FrameSemantics.fs-immop FS ≡ RegOps.imm-opnd ro
        → FrameSemantics.fs-sclob FS ≡ RegOps.sig-clob ro
        → (∀ {A B} (si : SigOpInfo A B) ls → FrameSemantics.fs-rkill FS si ls ≡ RegOps.rkill ro si ls)
        → (∀ {A B} (si : SigOpInfo A B) (ls ls′ : ℕ → Maybe ℕ) → (∀ i → ls i ≡ ls′ i) → RegOps.rkill ro si ls ≡ RegOps.rkill ro si ls′)
        → (RegOps.imm-opnd ro ≡ false → ∀ {A B} (si : SigOpInfo A B) ls ls′ → RegOps.rkill ro si ls ≡ RegOps.rkill ro si ls′)
        → Once.LinCore.VCode.Emit.RegisterResidue.Inst fmt {FS} ro
inst-of ro rs ext ni mo im sc rk rke rkn = record { inl = λ si ls h → trans (rs si ls) h ; inlL-ext = ext ; inlL-noimm = ni
                                       ; memop = λ h → trans mo h ; immop = λ h → trans im h ; sclob = Data.Nat.Properties.≤-reflexive sc
                                       ; rkill-eq = rk ; rkill-ext = rke ; rkill-noimm = rkn }

-- ★ …at either allocator mode's register operations (`Compile.ImageAndFile.opsAt`: only where an allocation
-- may write differs, which no field reads)
inst-at : ∀ (ro : RegOps) (inline : Bool) (al : Once.CCC.Codegen.AllocExpandClasses.Alloc) → Once.LinCore.VCode.Emit.RegisterResidue.Inst fmt {FS} ro
        → Once.LinCore.VCode.Emit.RegisterResidue.Inst fmt {FS} (Once.LinCore.Compile.ImageAndFile.opsAt fmt inline al ro)
inst-at ro inline al I = record { inl = II.inl ; inlL-ext = II.inlL-ext ; inlL-noimm = II.inlL-noimm ; memop = II.memop ; immop = II.immop ; sclob = II.sclob
                             ; rkill-eq = II.rkill-eq ; rkill-ext = II.rkill-ext ; rkill-noimm = II.rkill-noimm }
  where module II = Once.LinCore.VCode.Emit.RegisterResidue.Inst I
