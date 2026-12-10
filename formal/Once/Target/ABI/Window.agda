-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Target.ABI.Window — plan 0.111 S2.4 (D769, D767 D5): the room the
-- emitter keeps below the stack pointer at an external call
-- (`CCC.Codegen.StackDepth.callee-window-words`, read by the room checks) is
-- each target's convention's stack window (`Spec.ABI.Convention.stack-words`).
-- A target whose convention changes its window fails here, not at run time.
------------------------------------------------------------------------

module Once.Target.ABI.Window where

open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Once.Spec.ABI using (module Convention)
open import Once.Target.Arch using (Arch; x86-64; x86-32; riscv64)
open import Once.Target.ABI using (convention)
open import Once.CCC.Codegen.StackDepth using (callee-window-words)

window-agrees : ∀ arch → Convention.stack-words (convention arch) ≡ callee-window-words
window-agrees x86-64  = refl
window-agrees x86-32  = refl
window-agrees riscv64 = refl
