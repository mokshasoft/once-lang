------------------------------------------------------------------------
-- A register type's equality, decided by an index (plan 0.166, D793)
--
-- An arch writes an index per register and its left inverse once (`ix`,
-- `fromIx`, `ix-from`: one `refl` clause per register). From them, here:
-- the index is injective, equality is decided by `ℕ`'s, and so is membership
-- in a list. An arch's facts about its concrete lists (a convention's
-- preserved registers, an order's kept ones, a register outside them) are
-- then COMPUTED (`tt` at the arch), never a chain of `there`s per register.
------------------------------------------------------------------------

open import Data.Maybe.Base using (Maybe; just)
open import Data.Nat.Base using (ℕ)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)

module Once.Target.RegIndex
  {Reg : Set}
  (ix     : Reg → ℕ)
  (fromIx : ℕ → Maybe Reg)
  (ix-from : ∀ r → fromIx (ix r) ≡ just r)
  where

open import Data.List.Base using (List)
open import Data.List.Membership.Propositional using (_∈_)
import Data.List.Membership.DecPropositional
open import Data.List.Relation.Unary.All using (All; all?)
open import Data.Maybe.Properties using (just-injective)
import Data.Nat.Properties
open import Relation.Binary.Definitions using (DecidableEquality)
open import Relation.Binary.PropositionalEquality.Core using (sym; trans; cong)
open import Relation.Nullary.Decidable.Core using (Dec; True; False; toWitness; toWitnessFalse; map′)
open import Relation.Nullary.Negation.Core using (¬_)

ix-inj : ∀ a b → ix a ≡ ix b → a ≡ b
ix-inj a b e = just-injective (trans (sym (ix-from a)) (trans (cong fromIx e) (ix-from b)))

_≟_ : DecidableEquality Reg
a ≟ b = map′ (ix-inj a b) (cong ix) (Data.Nat.Properties._≟_ (ix a) (ix b))

_∈?_ : ∀ r xs → Dec (r ∈ xs)
r ∈? xs = Data.List.Membership.DecPropositional._∈?_ _≟_ r xs

∈-by : ∀ {r xs} → True (r ∈? xs) → r ∈ xs
∈-by = toWitness

∉-by : ∀ {r xs} → False (r ∈? xs) → ¬ (r ∈ xs)
∉-by = toWitnessFalse

-- every one of a list, seen through a map into the registers, is in another list
all-∈-via : ∀ {A : Set} (f : A → Reg) {ys : List A} {xs} → True (all? (λ y → f y ∈? xs) ys) → All (λ y → f y ∈ xs) ys
all-∈-via f = toWitness

all-∈-by : ∀ {ys xs} → True (all? (_∈? xs) ys) → All (_∈ xs) ys
all-∈-by = toWitness
