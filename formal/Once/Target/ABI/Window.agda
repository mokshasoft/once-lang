-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Target.ABI.Window — plan 0.111 W1 (D776): the room the emitter keeps
-- below the stack pointer at an external call (`CCC.Codegen.StackDepth.
-- callee-window-words`, read by the room checks) holds what each target's
-- call instruction writes (`Spec.ABI.Convention.call-words`) and leaves the
-- rest to the callee: a callee whose own words (`Spec.ABI.Call.Callee.stack`)
-- fit the remainder is given its whole window. A target whose call writes
-- more fails here, not at run time.
------------------------------------------------------------------------

module Once.Target.ABI.Window where

open import Data.Nat.Base using (ℕ; _+_; _∸_; _≤_; s≤s; z≤n)
open import Data.Nat.Properties using (≤-reflexive; m+[n∸m]≡n)
open import Once.Spec.Name using (CanonicalName)
open import Once.Spec.ABI using (module Convention)
open import Once.Target.Arch using (Arch; x86-64; x86-32; riscv64)
open import Once.Target.ABI using (convention)
open import Once.CCC.Codegen.StackDepth using (callee-window-words; default-rooms)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)

call-fits : ∀ arch → Convention.call-words (convention arch) ≤ callee-window-words
call-fits x86-64  = s≤s z≤n
call-fits x86-32  = s≤s z≤n
call-fits riscv64 = z≤n

-- every name's need: the room less what the call writes (one need for all names
-- until the stub files declare theirs, plan 0.111 W3)
window-needs : Arch → CanonicalName → ℕ
window-needs arch _ = callee-window-words ∸ Convention.call-words (convention arch)

-- the room holds what the call writes and the name's need
reserved : ∀ arch n → Convention.call-words (convention arch) + window-needs arch n ≤ callee-window-words
reserved arch _ = ≤-reflexive (m+[n∸m]≡n (call-fits arch))

-- …at any rooms that are the compiler's
reserved-at : ∀ arch (rooms : CanonicalName → ℕ) → rooms ≡ default-rooms
            → ∀ n → Convention.call-words (convention arch) + window-needs arch n ≤ rooms n
reserved-at arch _ refl = reserved arch
