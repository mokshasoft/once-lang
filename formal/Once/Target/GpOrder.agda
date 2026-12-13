------------------------------------------------------------------------
-- An arch's allocatable registers, in allocation order (plan 0.166 step 5, D791)
--
-- The register lowering's `Gp i` is the i-th of a list the arch writes once: first the
-- caller-saved block, which a buffer SigOp (an arith block or an external call) may write,
-- then the registers every run keeps. An index past the end names the last register, so
-- `Gp i` always names an allocatable one. The tables (`reg-for`, `RegRoles.reg-of`) and
-- the counts (`arch-gp`, `fs-gp`, `sig-clob`) are read off the one list, and the proofs
-- argue over it (`at-all`, `kept-at`, `cover`), never register by register.
------------------------------------------------------------------------

module Once.Target.GpOrder where

open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _<_; _≤_; z≤n; s≤s)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

record GpOrder (Reg : Set) : Set where
  constructor gp-order
  field
    -- the caller-saved block, `Gp 0 … length block - 1`
    block : List Reg
    -- the kept registers (at least one: `Gp` past the end names the last)
    kept₀ : Reg
    kept  : List Reg

-- `pick x xs i`: the i-th of `x ∷ xs`, the last past the end
pick : ∀ {Reg : Set} → Reg → List Reg → ℕ → Reg
pick x []       _       = x
pick x (y ∷ ys) zero    = x
pick x (y ∷ ys) (suc i) = pick y ys i

-- `seek bs k ks i`: the i-th of `bs ++ k ∷ ks`, the last past the end
seek : ∀ {Reg : Set} → List Reg → Reg → List Reg → ℕ → Reg
seek []       k ks i       = pick k ks i
seek (b ∷ bs) k ks zero    = b
seek (b ∷ bs) k ks (suc i) = seek bs k ks i

module _ {Reg : Set} (o : GpOrder Reg) where
  open GpOrder o

  -- `Gp i`'s register
  at : ℕ → Reg
  at = seek block kept₀ kept

  -- the registers the lowering may use, and how many of them a buffer SigOp may write
  size sclob : ℕ
  size  = length block + suc (length kept)
  sclob = length block

------------------------------------------------------------------------
-- The facts the proofs use

module _ {Reg : Set} {P : Reg → Set} where

  pick-all : ∀ {x xs} → P x → All P xs → ∀ i → P (pick x xs i)
  pick-all px []         _       = px
  pick-all px (_ ∷ _)    zero    = px
  pick-all _  (py ∷ pys) (suc i) = pick-all py pys i

  seek-all : ∀ {bs k ks} → All P bs → P k → All P ks → ∀ i → P (seek bs k ks i)
  seek-all []         pk pks i       = pick-all pk pks i
  seek-all (pb ∷ _)   _  _   zero    = pb
  seek-all (_ ∷ pbs)  pk pks (suc i) = seek-all pbs pk pks i

  -- a register at or above the block is a kept one
  seek-kept : ∀ bs {k ks} → P k → All P ks → ∀ i → length bs ≤ i → P (seek bs k ks i)
  seek-kept []       pk pks i       _         = pick-all pk pks i
  seek-kept (_ ∷ bs) pk pks (suc i) (s≤s le) = seek-kept bs pk pks i le

-- `P` of every kept register, in the order's order (an arch's fact per kept register: a run keeps it)
record Kept {Reg : Set} (P : Reg → Set) (o : GpOrder Reg) : Set where
  constructor kept-by
  field
    has₀ : P (GpOrder.kept₀ o)
    has  : All P (GpOrder.kept o)

-- a fact that follows from another, at every kept register
kept-map : ∀ {Reg : Set} {P Q : Reg → Set} {o : GpOrder Reg} → (∀ {r} → Q r → P r) → Kept Q o → Kept P o
kept-map f (kept-by q qs) = kept-by (f q) (Data.List.Relation.Unary.All.map f qs)

module _ {Reg : Set} {P : Reg → Set} (o : GpOrder Reg) where
  open GpOrder o

  -- what every allocatable register has, every `Gp` has
  at-all : All P block → Kept P o → ∀ i → P (at o i)
  at-all pbs (kept-by pk pks) = seek-all pbs pk pks

  -- what every kept register has, every `Gp` at or above the block has
  kept-at : Kept P o → ∀ i → sclob o ≤ i → P (at o i)
  kept-at (kept-by pk pks) = seek-kept block pk pks

------------------------------------------------------------------------
-- Every `Gp` names the register of one below `size`

-- one step further down the list: the index one up
cover-suc : ∀ {Reg : Set} {r : Reg} x y ys
          → (Σ ℕ λ j → j < suc (length ys) × r ≡ pick y ys j)
          → Σ ℕ λ j → j < suc (suc (length ys)) × r ≡ pick x (y ∷ ys) j
cover-suc _ _ _ (j , lt , e) = suc j , s≤s lt , e

pick-cover : ∀ {Reg : Set} (x : Reg) xs i → Σ ℕ λ j → j < suc (length xs) × pick x xs i ≡ pick x xs j
pick-cover x []       _       = 0 , s≤s z≤n , refl
pick-cover x (y ∷ ys) zero    = 0 , s≤s z≤n , refl
pick-cover x (y ∷ ys) (suc i) = cover-suc x y ys (pick-cover y ys i)

seek-cover-suc : ∀ {Reg : Set} {r : Reg} b bs k ks
               → (Σ ℕ λ j → j < length bs + suc (length ks) × r ≡ seek bs k ks j)
               → Σ ℕ λ j → j < suc (length bs + suc (length ks)) × r ≡ seek (b ∷ bs) k ks j
seek-cover-suc _ _ _ _ (j , lt , e) = suc j , s≤s lt , e

seek-cover : ∀ {Reg : Set} bs (k : Reg) ks i
           → Σ ℕ λ j → j < length bs + suc (length ks) × seek bs k ks i ≡ seek bs k ks j
seek-cover []       k ks i       = pick-cover k ks i
seek-cover (b ∷ bs) k ks zero    = 0 , s≤s z≤n , refl
seek-cover (b ∷ bs) k ks (suc i) = seek-cover-suc b bs k ks (seek-cover bs k ks i)

-- every `Gp` names the register of a realised one
cover : ∀ {Reg : Set} (o : GpOrder Reg) i → Σ ℕ λ j → j < size o × at o i ≡ at o j
cover o i = seek-cover (GpOrder.block o) (GpOrder.kept₀ o) (GpOrder.kept o) i
