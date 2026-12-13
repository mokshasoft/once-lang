-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.ArchCorrectness.RiscV64.RegFacts — plan 0.166 step 5, design §10 A, at riscv64:
-- "a write to one register leaves the others" and "the realised roles name distinct registers",
-- linear in the registers and computed, not enumerated over role pairs or `Gp` cases.
--
-- The instance of `FlatCore.RegFacts.RegFacts`. riscv64's `zero` is hard-wired (`readReg _ zero` is 0
-- whatever was written): the record's `wired` says so (`just 0` at `zero`, computed from `regIx`), so
-- `write-hit` asks `wired r ≡ nothing` (here: `r ≢ zero`), and that no realised role is `zero` is a
-- computed fact (`unwired`) beside `distinct` and the scratch registers' `NoRole`.
--
-- `role-cover` is riscv64's: every role, realised or not, holds a realised role's register (the
-- `Gp` past `gp-k` map to the last one). It is the one lemma that follows the size table
-- (`RegRoles.riscv64-reg-of`'s `Gp` clauses, one each), so the statements `FlatCore` asks over
-- EVERY role (`corr-regs-agree`, `SetsMem.mem-regs`) follow from the realised roles' facts.
------------------------------------------------------------------------

module Once.Adequacy.ArchCorrectness.RiscV64.RegFacts where

open import Data.Bool.Base using (Bool; true; false; not; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using ([]; _∷_; drop; head)
open import Data.Maybe.Base using (Maybe; just; nothing; fromMaybe)
open import Data.Maybe.Properties using (just-injective)
open import Data.Nat.Base using (ℕ; zero; suc; _≡ᵇ_; z≤n; s≤s)
open import Data.Nat.Properties using (≡ᵇ⇒≡; ≡⇒≡ᵇ)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong)
open import Relation.Nullary.Negation.Core using (¬_)
open import Once.Target.RiscV64.PhysReg using (Reg; ra; sp; fp; a0; a1; a2; a3; a4; a5; a6; a7; s1; s2; s3; s4; t0; t1; t2; t3; t4)
import Once.Target.RiscV64.PhysReg as PR
import Once.CCC.Target.RiscV64.Semantics as R
open import Once.Adequacy.ArchCorrectness.FlatCore.RegRoles
  using (Role; role-sp; role-clos; role-heap; role-out; role-in1; role-gp; RegRoles)
open import Once.Adequacy.ArchCorrectness.RiscV64.RegRoles using (riscv64-roles)
import Once.Adequacy.ArchCorrectness.FlatCore.RegFacts
module RF = Once.Adequacy.ArchCorrectness.FlatCore.RegFacts Reg R.RegFile R.Word R.readReg R.writeReg
open RegRoles riscv64-roles using (reg-of; Realised)

------------------------------------------------------------------------
-- an index per register

regIx : Reg → ℕ
regIx PR.zero = 0
regIx ra = 1
regIx sp = 2
regIx fp = 3
regIx a0 = 4
regIx a1 = 5
regIx a2 = 6
regIx a3 = 7
regIx a4 = 8
regIx a5 = 9
regIx a6 = 10
regIx a7 = 11
regIx s1 = 12
regIx s2 = 13
regIx s3 = 14
regIx s4 = 15
regIx t0 = 16
regIx t1 = 17
regIx t2 = 18
regIx t3 = 19
regIx t4 = 20

fromIx : ℕ → Maybe Reg
fromIx n = head (drop n (PR.zero ∷ ra ∷ sp ∷ fp ∷ a0 ∷ a1 ∷ a2 ∷ a3 ∷ a4 ∷ a5 ∷ a6 ∷ a7 ∷ s1 ∷ s2 ∷ s3 ∷ s4 ∷ t0 ∷ t1 ∷ t2 ∷ t3 ∷ t4 ∷ []))

ix-from : ∀ r → fromIx (regIx r) ≡ just r
ix-from PR.zero = refl
ix-from ra = refl
ix-from sp = refl
ix-from fp = refl
ix-from a0 = refl
ix-from a1 = refl
ix-from a2 = refl
ix-from a3 = refl
ix-from a4 = refl
ix-from a5 = refl
ix-from a6 = refl
ix-from a7 = refl
ix-from s1 = refl
ix-from s2 = refl
ix-from s3 = refl
ix-from s4 = refl
ix-from t0 = refl
ix-from t1 = refl
ix-from t2 = refl
ix-from t3 = refl
ix-from t4 = refl

regIx-inj : ∀ a b → regIx a ≡ regIx b → a ≡ b
regIx-inj a b e = just-injective (trans (sym (ix-from a)) (trans (cong fromIx e) (ix-from b)))

------------------------------------------------------------------------
-- the register file read through a function; `zero` is hard-wired (reads 0): the generic record's `wired`

fromF : (Reg → R.Word) → R.RegFile
fromF f = R.mkregfile (f ra) (f sp) (f fp) (f a0) (f a1) (f a2) (f a3) (f a4) (f a5) (f a6) (f a7)
                      (f s1) (f s2) (f s3) (f s4) (f t0) (f t1) (f t2) (f t3) (f t4)

wired : Reg → Maybe R.Word
wired r = if regIx PR.zero ≡ᵇ regIx r then just 0 else nothing

write-as : ∀ rf r v → R.writeReg rf r v ≡ fromF (λ r′ → if regIx r ≡ᵇ regIx r′ then v else R.readReg rf r′)
write-as rf PR.zero v = refl
write-as rf ra v = refl
write-as rf sp v = refl
write-as rf fp v = refl
write-as rf a0 v = refl
write-as rf a1 v = refl
write-as rf a2 v = refl
write-as rf a3 v = refl
write-as rf a4 v = refl
write-as rf a5 v = refl
write-as rf a6 v = refl
write-as rf a7 v = refl
write-as rf s1 v = refl
write-as rf s2 v = refl
write-as rf s3 v = refl
write-as rf s4 v = refl
write-as rf t0 v = refl
write-as rf t1 v = refl
write-as rf t2 v = refl
write-as rf t3 v = refl
write-as rf t4 v = refl

read-from : ∀ f r → R.readReg (fromF f) r ≡ fromMaybe (f r) (wired r)
read-from f PR.zero = refl
read-from f ra = refl
read-from f sp = refl
read-from f fp = refl
read-from f a0 = refl
read-from f a1 = refl
read-from f a2 = refl
read-from f a3 = refl
read-from f a4 = refl
read-from f a5 = refl
read-from f a6 = refl
read-from f a7 = refl
read-from f s1 = refl
read-from f s2 = refl
read-from f s3 = refl
read-from f s4 = refl
read-from f t0 = refl
read-from f t1 = refl
read-from f t2 = refl
read-from f t3 = refl
read-from f t4 = refl

read-wired : ∀ rf r → R.readReg rf r ≡ fromMaybe (R.readReg rf r) (wired r)
read-wired rf PR.zero = refl
read-wired rf ra = refl
read-wired rf sp = refl
read-wired rf fp = refl
read-wired rf a0 = refl
read-wired rf a1 = refl
read-wired rf a2 = refl
read-wired rf a3 = refl
read-wired rf a4 = refl
read-wired rf a5 = refl
read-wired rf a6 = refl
read-wired rf a7 = refl
read-wired rf s1 = refl
read-wired rf s2 = refl
read-wired rf s3 = refl
read-wired rf s4 = refl
read-wired rf t0 = refl
read-wired rf t1 = refl
read-wired rf t2 = refl
read-wired rf t3 = refl
read-wired rf t4 = refl

facts : RF.RegFacts
facts = record
  { regIx = regIx ; fromIx = fromIx ; ix-from = ix-from ; wired = wired ; read-wired = read-wired
  ; fromF = fromF ; write-as = write-as ; read-from = read-from }

------------------------------------------------------------------------
-- the computed facts: the realised roles' registers are distinct, none is hard-wired, none is a scratch

distinct : RF.Roles.Distinct riscv64-roles regIx
distinct = tt

unwired : RF.Roles.Unwired riscv64-roles wired
unwired = tt

no-zero : RF.Roles.NoRole riscv64-roles regIx PR.zero
no-zero = tt

no-ra : RF.Roles.NoRole riscv64-roles regIx ra
no-ra = tt

no-t1 : RF.Roles.NoRole riscv64-roles regIx t1
no-t1 = tt

no-t2 : RF.Roles.NoRole riscv64-roles regIx t2
no-t2 = tt

no-t3 : RF.Roles.NoRole riscv64-roles regIx t3
no-t3 = tt

module F = RF.RegFacts facts
module O = RF.RegFacts.OnRoles facts riscv64-roles distinct unwired

write-miss : ∀ rf r r′ v → ¬ (r′ ≡ r) → R.readReg (R.writeReg rf r v) r′ ≡ R.readReg rf r′
write-miss = F.write-miss

write-hit : ∀ rf r v → ¬ (r ≡ PR.zero) → R.readReg (R.writeReg rf r v) r ≡ v
write-hit rf r v nz = F.write-hit rf r v (cong (λ b → if b then just 0 else nothing) (F.miss-b PR.zero r nz))

reg-of-inj : ∀ ρ ρ′ → Realised ρ → Realised ρ′ → reg-of ρ ≡ reg-of ρ′ → ρ ≡ ρ′
reg-of-inj = O.reg-of-inj

-- a register no realised role holds is not a realised role's
apart-real : ∀ s → RF.Roles.NoRole riscv64-roles regIx s → ∀ ρ → Realised ρ → ¬ (reg-of ρ ≡ s)
apart-real s nr ρ re e =
  RF.not-T (regIx (reg-of ρ) ≡ᵇ regIx s)
    (RF.Roles.realised-all riscv64-roles (λ ρ₁ → not (regIx (reg-of ρ₁) ≡ᵇ regIx s)) nr ρ re)
    (≡⇒≡ᵇ (regIx (reg-of ρ)) (regIx s) (cong regIx e))

off : ∀ ρ₀ ρ′ → Realised ρ₀ → Realised ρ′ → ¬ (ρ′ ≡ ρ₀)
    → ∀ rf v → R.readReg (R.writeReg rf (reg-of ρ₀) v) (reg-of ρ′) ≡ R.readReg rf (reg-of ρ′)
off = O.off

at : ∀ ρ → Realised ρ → ∀ rf v → R.readReg (R.writeReg rf (reg-of ρ) v) (reg-of ρ) ≡ v
at = O.at

-- every role holds a realised role's register (riscv64's: the `Gp` past `gp-k` map to the last)
gp-cover : ∀ i → Σ ℕ (λ j → Realised (role-gp j) × (reg-of (role-gp i) ≡ reg-of (role-gp j)))
gp-cover zero    = 0 , s≤s z≤n , refl
gp-cover (suc _) = 1 , s≤s (s≤s z≤n) , refl

Cover : Role → Set
Cover ρ = Σ Role (λ ρ′ → Realised ρ′ × (reg-of ρ ≡ reg-of ρ′))

gp-cover′ : ∀ i → Σ ℕ (λ j → Realised (role-gp j) × (reg-of (role-gp i) ≡ reg-of (role-gp j))) → Cover (role-gp i)
gp-cover′ i (j , re , e) = role-gp j , re , e

role-cover : ∀ ρ → Cover ρ
role-cover role-sp     = role-sp , tt , refl
role-cover role-clos   = role-clos , tt , refl
role-cover role-heap   = role-heap , tt , refl
role-cover role-out    = role-out , tt , refl
role-cover role-in1    = role-in1 , tt , refl
role-cover (role-gp i) = gp-cover′ i (gp-cover i)

apart′ : ∀ s → RF.Roles.NoRole riscv64-roles regIx s → ∀ ρ → Cover ρ → ¬ (reg-of ρ ≡ s)
apart′ s nr ρ (ρ′ , re , e′) e = apart-real s nr ρ′ re (trans (sym e′) e)

-- …so a scratch register is no role's at all
apart : ∀ s → RF.Roles.NoRole riscv64-roles regIx s → ∀ ρ → ¬ (reg-of ρ ≡ s)
apart s nr ρ = apart′ s nr ρ (role-cover ρ)

-- a write to a scratch register leaves every role's register
keep-any : ∀ s → RF.Roles.NoRole riscv64-roles regIx s → ∀ ρ rf v
         → R.readReg (R.writeReg rf s v) (reg-of ρ) ≡ R.readReg rf (reg-of ρ)
keep-any s nr ρ rf v = write-miss rf s (reg-of ρ) v (apart s nr ρ)

-- …and a role's write leaves a scratch register
keep-scratch : ∀ s → RF.Roles.NoRole riscv64-roles regIx s → ∀ ρ rf v
             → R.readReg (R.writeReg rf (reg-of ρ) v) s ≡ R.readReg rf s
keep-scratch s nr ρ rf v = write-miss rf (reg-of ρ) s v (λ e → apart s nr ρ (sym e))
