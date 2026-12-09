-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Target.X86-32.VArchFacts — plan 0.159 (D743 item 7): ★ the
-- `--vcode` apex record's arch facts at X86-32 (`ApexOfV`): the compiler's
-- register SigOps (`Backend.reg-ops` of the arch's backend) are the ones the
-- register path's `Lowered` is built with (`RegSigop.reg-ops`, `VLowered`),
-- and the compiler's register count (`arch-gp`) is the frame semantics'
-- (`fs-gp`), so the image the compiler writes at `arch-gp` is the one at
-- `fs-gp` and within the machine's registers (`VInst.kg-x86-32`).
------------------------------------------------------------------------

module Once.CCC.Target.X86-32.VArchFacts where

open import Data.Nat using (_≤_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Once.IR.Semantics.Trace using (Interp)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Target.X86-32.FrameInstantiation using (x86-32-frame-semantics)
open import Once.Target.Arch using (x86-32; arch-gp)
open import Once.Target.Backend using (Backend)
import Once.Target.X86-32.Backend
import Once.CCC.Target.X86-32.RegSigop
import Once.CCC.Target.X86-32.VInst

-- ★ the backend's register SigOps are the lowering's
reg-ops-eq : Backend.reg-ops Once.Target.X86-32.Backend.backend ≡ Once.CCC.Target.X86-32.RegSigop.reg-ops
reg-ops-eq = refl

-- ★ the compiler's register count is the frame semantics'
gp-eq : ∀ (ι : Interp) → arch-gp x86-32 ≡ FrameSemantics.fs-gp (x86-32-frame-semantics ι)
gp-eq ι = refl

-- (and within it: `VInst`'s)
kg : ∀ (ι : Interp) → arch-gp x86-32 ≤ FrameSemantics.fs-gp (x86-32-frame-semantics ι)
kg = Once.CCC.Target.X86-32.VInst.kg-x86-32
