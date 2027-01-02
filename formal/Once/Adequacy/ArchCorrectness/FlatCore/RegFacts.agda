------------------------------------------------------------------------
-- Plan 0.166 step 5, design §10 A: what an arch's register file supplies so
-- that "a write to one register leaves the others" and "the realised roles
-- name distinct registers" are generic, not enumerated.
--
-- Before: every arch listed role PAIRS (`sets-role-x86.off`: one clause per
-- pair of realised roles; `keeps-r11-x86.kr`, `RSigopStep.role-rdx`, … one per
-- role), because `Reg` has no decidable equality. That is quadratic in the
-- roles, and growing the allocatable set (x86-64 4 → 9, riscv64 2 → 11) grows
-- it again. Here the arch supplies LINEAR facts:
--
--   * `regIx`/`fromIx`/`ix-from`: an index per register, one `refl` clause
--     each, so `regIx` is injective and equality is decided by `ℕ`'s;
--   * `fromF`/`write-as`/`read-from`: its register file read through a
--     function. `write-as` is one clause per written register, `refl`: the
--     record update IS the constructor at the other fields' projections (eta),
--     and `regIx r ≡ᵇ regIx r′` on two literals reduces;
--   * `roles-distinct`: the realised roles' registers pairwise distinct, a
--     COMPUTED fact (`T` of a decision over the concrete list, `tt` at the
--     arch); the same for a scratch register that no role holds.
--
-- and gets `write-hit`, `write-miss`, `reg-of-inj`, `off` (one role's write
-- leaves every other realised role's register) and `keep-other` (a write to a
-- register no realised role holds leaves them all) once, here.
------------------------------------------------------------------------
module Once.Adequacy.ArchCorrectness.FlatCore.RegFacts
  (Reg RegFile Word : Set)
  (readReg  : RegFile → Reg → Word)
  (writeReg : RegFile → Reg → Word → RegFile)
  where

open import Data.Bool.Base using (Bool; true; false; T; not; _∧_; _∨_; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe.Base using (Maybe; just; nothing; fromMaybe; is-nothing)
open import Data.Nat.Base using (ℕ; zero; suc; _<_; _≡ᵇ_)
open import Data.Nat.Properties using (≡ᵇ⇒≡; ≡⇒≡ᵇ; m<1+n⇒m<n∨m≡n)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary.Negation.Core using (¬_)

import Once.Target.RegIndex
open import Once.Adequacy.ArchCorrectness.FlatCore.RegRoles
  using (Role; role-sp; role-clos; role-heap; role-out; role-in1; role-gp; role-hd; RegRoles)

------------------------------------------------------------------------
-- Booleans and lists: the decisions' soundness.
------------------------------------------------------------------------

and-l : ∀ a b → T (a ∧ b) → T a
and-l true  _ _ = tt
and-l false _ ()

and-r : ∀ a b → T (a ∧ b) → T b
and-r true  _ t = t
and-r false _ ()

-- `a ∨ not b` read as "b implies a"
or-left : ∀ a b → T (a ∨ not b) → T b → T a
or-left true  _     _ _  = tt
or-left false true  () _
or-left false false _  ()

not-T : ∀ b → T (not b) → T b → ⊥
not-T true  () _
not-T false _  ()

T-true : ∀ b → T b → b ≡ true
T-true true _ = refl

nothing-T : ∀ {A : Set} (m : Maybe A) → T (is-nothing m) → m ≡ nothing
nothing-T nothing _ = refl

T-false : ∀ b → (T b → ⊥) → b ≡ false
T-false false _ = refl
T-false true  f = ⊥-elim (f tt)

allᵇ : ∀ {A : Set} → (A → Bool) → List A → Bool
allᵇ p []       = true
allᵇ p (x ∷ xs) = p x ∧ allᵇ p xs

all-∈ : ∀ {A : Set} (p : A → Bool) {xs : List A} {x : A} → T (allᵇ p xs) → x ∈ xs → T (p x)
all-∈ p {y ∷ ys} t (here refl) = and-l (p y) (allᵇ p ys) t
all-∈ p {y ∷ ys} t (there m)   = all-∈ p (and-r (p y) (allᵇ p ys) t) m

------------------------------------------------------------------------
-- Roles: an index, injective, generic.
------------------------------------------------------------------------

roleIx : Role → ℕ
roleIx role-sp    = 0
roleIx role-clos  = 1
roleIx role-heap  = 2
roleIx role-out   = 3
roleIx role-in1   = 4
roleIx role-hd    = 5
roleIx (role-gp i) = suc (suc (suc (suc (suc (suc i)))))

fromRoleIx : ℕ → Role
fromRoleIx 0 = role-sp
fromRoleIx 1 = role-clos
fromRoleIx 2 = role-heap
fromRoleIx 3 = role-out
fromRoleIx 4 = role-in1
fromRoleIx 5 = role-hd
fromRoleIx (suc (suc (suc (suc (suc (suc i)))))) = role-gp i

from-roleIx : ∀ ρ → fromRoleIx (roleIx ρ) ≡ ρ
from-roleIx role-sp     = refl
from-roleIx role-clos   = refl
from-roleIx role-heap   = refl
from-roleIx role-out    = refl
from-roleIx role-in1    = refl
from-roleIx role-hd     = refl
from-roleIx (role-gp i) = refl

roleIx-inj : ∀ ρ ρ′ → roleIx ρ ≡ roleIx ρ′ → ρ ≡ ρ′
roleIx-inj ρ ρ′ e = trans (sym (from-roleIx ρ)) (trans (cong fromRoleIx e) (from-roleIx ρ′))

------------------------------------------------------------------------
-- The realised roles as a list, and every realised role in it.
------------------------------------------------------------------------

gps : ℕ → List Role
gps zero    = []
gps (suc n) = role-gp n ∷ gps n

gp-∈  : ∀ {i} n → i < n → role-gp i ∈ gps n
gp-∈′ : ∀ {i} n → (i < n) ⊎ (i ≡ n) → role-gp i ∈ gps (suc n)
gp-∈ zero    ()
gp-∈ (suc n) lt = gp-∈′ n (m<1+n⇒m<n∨m≡n lt)
gp-∈′ n (inj₁ lt)   = there (gp-∈ n lt)
gp-∈′ n (inj₂ refl) = here refl

module Roles (R : RegRoles Reg) where
  open RegRoles R using (reg-of; gp-k; Realised; hd-on; clos-on)

  -- D819: the head word's register, when the arch keeps one
  hdL : Bool → List Role
  hdL true  = role-hd ∷ []
  hdL false = []

  hd-∈ : ∀ b → T b → role-hd ∈ hdL b
  hd-∈ true _ = here refl

  -- D925: the closure's register, when the arch keeps one
  closL : Bool → List Role
  closL true  = role-clos ∷ []
  closL false = []

  clos-∈ : ∀ b → T b → role-clos ∈ closL b
  clos-∈ true _ = here refl

  realisedL : List Role
  realisedL = role-sp ∷ role-heap ∷ role-out ∷ role-in1 ∷ closL clos-on ++ hdL hd-on ++ gps gp-k

  ∈-realised : ∀ ρ → Realised ρ → ρ ∈ realisedL
  ∈-realised role-sp     _  = here refl
  ∈-realised role-heap   _  = there (here refl)
  ∈-realised role-out    _  = there (there (here refl))
  ∈-realised role-in1    _  = there (there (there (here refl)))
  ∈-realised role-clos   t  = there (there (there (there (∈-++⁺ˡ (clos-∈ clos-on t)))))
  ∈-realised role-hd     t  = there (there (there (there (∈-++⁺ʳ (closL clos-on) (∈-++⁺ˡ (hd-∈ hd-on t))))))
  ∈-realised (role-gp i) lt = there (there (there (there (∈-++⁺ʳ (closL clos-on) (∈-++⁺ʳ (hdL hd-on) (gp-∈ gp-k lt))))))

  -- a decision over the realised roles holds at each of them
  realised-all : ∀ (p : Role → Bool) → T (allᵇ p realisedL) → ∀ ρ → Realised ρ → T (p ρ)
  realised-all p t ρ re = all-∈ p t (∈-realised ρ re)

  -- the computed facts an arch discharges with `tt`
  okPair : (Reg → ℕ) → Role → Role → Bool
  okPair ix a b = (roleIx a ≡ᵇ roleIx b) ∨ not (ix (reg-of a) ≡ᵇ ix (reg-of b))

  Distinct : (Reg → ℕ) → Set
  Distinct ix = T (allᵇ (λ a → allᵇ (okPair ix a) realisedL) realisedL)

  NoRole : (Reg → ℕ) → Reg → Set
  NoRole ix s = T (allᵇ (λ ρ → not (ix (reg-of ρ) ≡ᵇ ix s)) realisedL)

  Unwired : (Reg → Maybe Word) → Set
  Unwired w = T (allᵇ (λ ρ → is-nothing (w (reg-of ρ))) realisedL)

------------------------------------------------------------------------
-- What the arch supplies.
------------------------------------------------------------------------

record RegFacts : Set where
  field
    regIx     : Reg → ℕ
    fromIx    : ℕ → Maybe Reg
    ix-from   : ∀ r → fromIx (regIx r) ≡ just r
    -- a HARD-WIRED register reads a fixed word whatever was written (riscv64's `zero`); `nothing` elsewhere
    wired      : Reg → Maybe Word
    read-wired : ∀ rf r → readReg rf r ≡ fromMaybe (readReg rf r) (wired r)
    fromF      : (Reg → Word) → RegFile
    write-as   : ∀ rf r v → writeReg rf r v ≡ fromF (λ r′ → if regIx r ≡ᵇ regIx r′ then v else readReg rf r′)
    read-from  : ∀ f r → readReg (fromF f) r ≡ fromMaybe (f r) (wired r)

  regIx-inj : ∀ a b → regIx a ≡ regIx b → a ≡ b
  regIx-inj = Once.Target.RegIndex.ix-inj regIx fromIx ix-from

  write-hit : ∀ rf r v → wired r ≡ nothing → readReg (writeReg rf r v) r ≡ v
  write-hit rf r v nw =
    trans (cong (λ x → readReg x r) (write-as rf r v))
      (trans (read-from _ r)
        (trans (cong (fromMaybe _) nw)
          (cong (λ b → if b then v else readReg rf r) (T-true (regIx r ≡ᵇ regIx r) (≡⇒≡ᵇ (regIx r) (regIx r) refl)))))

  miss-b : ∀ r r′ → ¬ (r′ ≡ r) → (regIx r ≡ᵇ regIx r′) ≡ false
  miss-b r r′ ne = T-false _ (λ t → ne (sym (regIx-inj r r′ (≡ᵇ⇒≡ (regIx r) (regIx r′) t))))

  write-miss : ∀ rf r r′ v → ¬ (r′ ≡ r) → readReg (writeReg rf r v) r′ ≡ readReg rf r′
  write-miss rf r r′ v ne =
    trans (cong (λ x → readReg x r′) (write-as rf r v))
      (trans (read-from _ r′)
        (trans (cong (λ b → fromMaybe (if b then v else readReg rf r′) (wired r′)) (miss-b r r′ ne))
          (sym (read-wired rf r′))))

  -- a write to a register outside a list leaves every register in it
  write-outside : ∀ rf r v {xs} → ¬ (r ∈ xs) → ∀ {r′} → r′ ∈ xs → readReg (writeReg rf r v) r′ ≡ readReg rf r′
  write-outside rf r v {xs} nr {r′} m = write-miss rf r r′ v (λ e → nr (subst (_∈ xs) e m))

  module OnRoles (R : RegRoles Reg) (distinct : Roles.Distinct R regIx) (unwired : Roles.Unwired R wired) where
    open RegRoles R using (reg-of; Realised)
    open Roles R using (realisedL; realised-all; okPair; NoRole)

    -- a realised role's register is not hard-wired, so a write to it is read back
    at : ∀ ρ → Realised ρ → ∀ rf v → readReg (writeReg rf (reg-of ρ) v) (reg-of ρ) ≡ v
    at ρ re rf v = write-hit rf (reg-of ρ) v
      (nothing-T (wired (reg-of ρ)) (realised-all (λ ρ₁ → is-nothing (wired (reg-of ρ₁))) unwired ρ re))

    reg-of-inj : ∀ ρ ρ′ → Realised ρ → Realised ρ′ → reg-of ρ ≡ reg-of ρ′ → ρ ≡ ρ′
    reg-of-inj ρ ρ′ re re′ e =
      roleIx-inj ρ ρ′ (≡ᵇ⇒≡ (roleIx ρ) (roleIx ρ′)
        (or-left (roleIx ρ ≡ᵇ roleIx ρ′) (regIx (reg-of ρ) ≡ᵇ regIx (reg-of ρ′))
          (realised-all (okPair regIx ρ) (realised-all (λ a → allᵇ (okPair regIx a) realisedL) distinct ρ re) ρ′ re′)
          (≡⇒≡ᵇ (regIx (reg-of ρ)) (regIx (reg-of ρ′)) (cong regIx e))))

    -- one role's write leaves every other realised role's register
    off : ∀ ρ₀ ρ′ → Realised ρ₀ → Realised ρ′ → ¬ (ρ′ ≡ ρ₀)
        → ∀ rf v → readReg (writeReg rf (reg-of ρ₀) v) (reg-of ρ′) ≡ readReg rf (reg-of ρ′)
    off ρ₀ ρ′ re₀ re′ ne rf v = write-miss rf (reg-of ρ₀) (reg-of ρ′) v (λ e → ne (reg-of-inj ρ′ ρ₀ re′ re₀ e))

    -- a write to a register no realised role holds (a scratch: x86-64's r11, the inline spare) leaves them all
    keep-other : ∀ s → NoRole regIx s → ∀ ρ → Realised ρ
               → ∀ rf v → readReg (writeReg rf s v) (reg-of ρ) ≡ readReg rf (reg-of ρ)
    keep-other s nr ρ re rf v =
      write-miss rf s (reg-of ρ) v
        (λ e → not-T (regIx (reg-of ρ) ≡ᵇ regIx s)
                 (realised-all (λ ρ₁ → not (regIx (reg-of ρ₁) ≡ᵇ regIx s)) nr ρ re)
                 (≡⇒≡ᵇ (regIx (reg-of ρ)) (regIx s) (cong regIx e)))
