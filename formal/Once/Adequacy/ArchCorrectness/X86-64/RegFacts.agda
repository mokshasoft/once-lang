-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.ArchCorrectness.X86-64.RegFacts — plan 0.166 step 5, design §10 A, at x86-64: the
-- instance of `FlatCore.RegFacts.RegFacts` (one `refl` clause per register for `ix-from`, `write-as`,
-- `read-from`; no hard-wired register), and the computed facts (`distinct`, `no-r11`, `no-rdx`: `tt`),
-- so "a write to one register leaves the others" needs no clause per role pair.
------------------------------------------------------------------------
module Once.Adequacy.ArchCorrectness.X86-64.RegFacts where

open import Data.Bool.Base using (not)
open import Data.Nat.Base using (ℕ; _≡ᵇ_)
open import Data.Nat.Properties using (≡⇒≡ᵇ)
open import Data.Maybe.Base using (Maybe; nothing)
open import Data.Unit.Base using (tt)
open import Data.List.Base using ([]; _∷_; drop; head)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong)
open import Relation.Nullary.Negation.Core using (¬_)
open import Once.Adequacy.ArchCorrectness.FlatCore.RegRoles using (RegRoles)
open import Once.Target.X86-64.PhysReg using (Reg; rax; rbx; rcx; rdx; rsi; rdi; rbp; rsp; r8; r9; r10; r11; r12; r13; r14; r15)
import Once.CCC.Target.X86-64.Semantics as X
open import Once.Adequacy.ArchCorrectness.X86-64.RegRoles using (x86-64-roles)
import Once.Adequacy.ArchCorrectness.FlatCore.RegFacts
module RF = Once.Adequacy.ArchCorrectness.FlatCore.RegFacts Reg X.RegFile X.Word X.readReg X.writeReg
open RegRoles x86-64-roles using (reg-of; Realised)

regIx : Reg → ℕ
regIx rax = 0
regIx rbx = 1
regIx rcx = 2
regIx rdx = 3
regIx rsi = 4
regIx rdi = 5
regIx rbp = 6
regIx rsp = 7
regIx r8  = 8
regIx r9  = 9
regIx r10 = 10
regIx r11 = 11
regIx r12 = 12
regIx r13 = 13
regIx r14 = 14
regIx r15 = 15

fromIx : ℕ → Maybe Reg
fromIx n = head (drop n (rax ∷ rbx ∷ rcx ∷ rdx ∷ rsi ∷ rdi ∷ rbp ∷ rsp ∷ r8 ∷ r9 ∷ r10 ∷ r11 ∷ r12 ∷ r13 ∷ r14 ∷ r15 ∷ []))

fromF : (Reg → X.Word) → X.RegFile
fromF f = X.mkregfile (f rax) (f rbx) (f rcx) (f rdx) (f rsi) (f rdi) (f rbp) (f rsp) (f r8) (f r9) (f r10) (f r11) (f r12) (f r13) (f r14) (f r15)

facts : RF.RegFacts
facts = record
  { regIx = regIx ; fromIx = fromIx
  ; ix-from = λ { rax → refl ; rbx → refl ; rcx → refl ; rdx → refl ; rsi → refl ; rdi → refl ; rbp → refl ; rsp → refl
                ; r8 → refl ; r9 → refl ; r10 → refl ; r11 → refl ; r12 → refl ; r13 → refl ; r14 → refl ; r15 → refl }
  ; wired = λ _ → nothing ; read-wired = λ _ _ → refl
  ; fromF = fromF
  ; write-as = λ { rf rax v → refl ; rf rbx v → refl ; rf rcx v → refl ; rf rdx v → refl ; rf rsi v → refl ; rf rdi v → refl
                 ; rf rbp v → refl ; rf rsp v → refl ; rf r8 v → refl ; rf r9 v → refl ; rf r10 v → refl ; rf r11 v → refl
                 ; rf r12 v → refl ; rf r13 v → refl ; rf r14 v → refl ; rf r15 v → refl }
  ; read-from = λ { f rax → refl ; f rbx → refl ; f rcx → refl ; f rdx → refl ; f rsi → refl ; f rdi → refl ; f rbp → refl
                  ; f rsp → refl ; f r8 → refl ; f r9 → refl ; f r10 → refl ; f r11 → refl ; f r12 → refl ; f r13 → refl
                  ; f r14 → refl ; f r15 → refl }
  }

distinct : RF.Roles.Distinct x86-64-roles regIx
distinct = tt

no-r11 : RF.Roles.NoRole x86-64-roles regIx r11
no-r11 = tt

no-rdx : RF.Roles.NoRole x86-64-roles regIx rdx
no-rdx = tt

-- the generic consequences at this arch
module F = RF.RegFacts facts
module O = RF.RegFacts.OnRoles facts x86-64-roles distinct tt

-- a register no realised role holds is no realised role's register
no-role : ∀ s → RF.Roles.NoRole x86-64-roles regIx s → ∀ ρ → Realised ρ → ¬ (reg-of ρ ≡ s)
no-role s nr ρ re e =
  RF.not-T (regIx (reg-of ρ) ≡ᵇ regIx s)
    (RF.Roles.realised-all x86-64-roles (λ ρ₁ → not (regIx (reg-of ρ₁) ≡ᵇ regIx s)) nr ρ re)
    (≡⇒≡ᵇ (regIx (reg-of ρ)) (regIx s) (cong regIx e))
