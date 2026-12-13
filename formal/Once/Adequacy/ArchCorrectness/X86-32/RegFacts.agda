-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.ArchCorrectness.X86-32.RegFacts
--
-- Plan 0.166 step 5, design §10 A: x86-32's instance of `FlatCore.RegFacts`.
-- One clause per register (eight), and the realised roles' distinctness and
-- `edx`'s absence from them (the room checks' scratch, the inline SigOps'
-- spare, the external call's answer register) as computed facts (`tt`).
-- With these, "a write to one role's register leaves the others" and "a
-- write to `edx` leaves every role" are the generic `off` and `keep-other`,
-- not enumerations over the roles.
------------------------------------------------------------------------

module Once.Adequacy.ArchCorrectness.X86-32.RegFacts where

open import Data.Bool.Base using (not)
open import Data.Nat.Base using (ℕ; _≡ᵇ_)
open import Data.Nat.Properties using (_≟_; ≡⇒≡ᵇ)
open import Data.Maybe.Base using (Maybe; nothing)
open import Data.Unit.Base using (tt)
open import Data.List.Base using ([]; _∷_; drop; head)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no; map′)
open import Relation.Nullary.Negation.Core using (¬_)
open import Once.Target.X86-32.PhysReg using (Reg; eax; ebx; ecx; edx; esi; edi; ebp; esp)
import Once.CCC.Target.X86-32.Semantics as X
open import Once.Adequacy.ArchCorrectness.FlatCore.RegRoles using (RegRoles)
open import Once.Adequacy.ArchCorrectness.X86-32.RegRoles using (x86-32-roles)
import Once.Adequacy.ArchCorrectness.FlatCore.RegFacts
module RF = Once.Adequacy.ArchCorrectness.FlatCore.RegFacts Reg X.RegFile X.Word X.readReg X.writeReg

regIx : Reg → ℕ
regIx eax = 0
regIx ebx = 1
regIx ecx = 2
regIx edx = 3
regIx esi = 4
regIx edi = 5
regIx ebp = 6
regIx esp = 7

fromIx : ℕ → Maybe Reg
fromIx n = head (drop n (eax ∷ ebx ∷ ecx ∷ edx ∷ esi ∷ edi ∷ ebp ∷ esp ∷ []))

fromF : (Reg → X.Word) → X.RegFile
fromF f = X.mkregfile (f eax) (f ebx) (f ecx) (f edx) (f esi) (f edi) (f ebp) (f esp)

facts : RF.RegFacts
facts = record
  { regIx = regIx ; fromIx = fromIx
  ; ix-from = λ { eax → refl ; ebx → refl ; ecx → refl ; edx → refl ; esi → refl ; edi → refl ; ebp → refl ; esp → refl }
  ; wired = λ _ → nothing ; read-wired = λ _ _ → refl
  ; fromF = fromF
  ; write-as = λ { rf eax v → refl ; rf ebx v → refl ; rf ecx v → refl ; rf edx v → refl
                 ; rf esi v → refl ; rf edi v → refl ; rf ebp v → refl ; rf esp v → refl }
  ; read-from = λ { f eax → refl ; f ebx → refl ; f ecx → refl ; f edx → refl
                  ; f esi → refl ; f edi → refl ; f ebp → refl ; f esp → refl }
  }

distinct : RF.Roles.Distinct x86-32-roles regIx
distinct = tt

no-role-edx : RF.Roles.NoRole x86-32-roles regIx edx
no-role-edx = tt

module RX = RF.RegFacts facts
open RX using (regIx-inj; write-hit; write-miss)
module OR = RF.RegFacts.OnRoles facts x86-32-roles distinct tt
open RegRoles x86-32-roles using (reg-of; Realised)

------------------------------------------------------------------------
-- Derived, still over the register file read through `regIx`: register
-- equality decided, a write overwritten, a register written back.
------------------------------------------------------------------------

reg-dec : ∀ a b → Dec (a ≡ b)
reg-dec a b = map′ (regIx-inj a b) (cong regIx) (regIx a ≟ regIx b)

read-ww-d : ∀ rf r v w r′ → Dec (r′ ≡ r)
          → X.readReg (X.writeReg (X.writeReg rf r v) r w) r′ ≡ X.readReg (X.writeReg rf r w) r′
read-ww-d rf r v w r′ (yes refl) = trans (write-hit (X.writeReg rf r v) r w refl) (sym (write-hit rf r w refl))
read-ww-d rf r v w r′ (no ne) =
  trans (write-miss (X.writeReg rf r v) r r′ w ne) (trans (write-miss rf r r′ v ne) (sym (write-miss rf r r′ w ne)))

-- the second of two writes to one register is the one read
read-ww : ∀ rf r v w r′ → X.readReg (X.writeReg (X.writeReg rf r v) r w) r′ ≡ X.readReg (X.writeReg rf r w) r′
read-ww rf r v w r′ = read-ww-d rf r v w r′ (reg-dec r′ r)

write-same-d : ∀ rf r r′ → Dec (r′ ≡ r) → X.readReg (X.writeReg rf r (X.readReg rf r)) r′ ≡ X.readReg rf r′
write-same-d rf r r′ (yes refl) = write-hit rf r (X.readReg rf r) refl
write-same-d rf r r′ (no ne)    = write-miss rf r r′ (X.readReg rf r) ne

-- writing a register's own value back changes nothing
write-same : ∀ rf r r′ → X.readReg (X.writeReg rf r (X.readReg rf r)) r′ ≡ X.readReg rf r′
write-same rf r r′ = write-same-d rf r r′ (reg-dec r′ r)

-- a register no realised role holds is no realised role's
no-role-≢ : ∀ s → RF.Roles.NoRole x86-32-roles regIx s → ∀ ρ → Realised ρ → ¬ (reg-of ρ ≡ s)
no-role-≢ s nr ρ re e =
  RF.not-T (regIx (reg-of ρ) ≡ᵇ regIx s)
    (RF.Roles.realised-all x86-32-roles (λ ρ₁ → not (regIx (reg-of ρ₁) ≡ᵇ regIx s)) nr ρ re)
    (≡⇒≡ᵇ (regIx (reg-of ρ)) (regIx s) (cong regIx e))

-- …and so does writing a value equal to it
write-back : ∀ rf r w → w ≡ X.readReg rf r → ∀ r′ → X.readReg (X.writeReg rf r w) r′ ≡ X.readReg rf r′
write-back rf r w e r′ = trans (cong (λ x → X.readReg (X.writeReg rf r x) r′) e) (write-same rf r r′)
