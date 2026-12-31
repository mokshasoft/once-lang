-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Codegen.AllocExpandClasses — the allocators, as choices of size
-- classes for a program (D470 amended, plan 0.146 B1.6 items 3c4/3c5).
--
-- A program's SIZES are its allocations' and frees' block sizes (a chain free's too, D640). The POOL is one
-- free list whose blocks are the largest size (`--alloc=pool`): every block of
-- the program is allocated at it, so any block serves any request. What the
-- expansion's simulation asks of a choice (`AllocExpandEvents`): a block at
-- least its request (`fits`), one size per class over the program's sizes
-- (`uniform`), every class's head inside the record (`small`, `in-range`).
------------------------------------------------------------------------

open import Once.CCC.FrameSemantics using (FrameSemantics)

module Once.CCC.Codegen.AllocExpandClasses where

open import Data.List using (List; []; _∷_; _++_; foldr)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; prep; swap)
import Data.List.Relation.Binary.Permutation.Propositional.Properties
import Data.List.Relation.Binary.Permutation.Setoid.Properties
import Relation.Binary.PropositionalEquality.Properties
import Data.List.Relation.Unary.Unique.Propositional
import Data.List.Relation.Unary.Unique.DecPropositional.Properties
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Bool.Base using (true; false)
open import Data.Nat using (ℕ; zero; suc; _+_; _<_; _≤_; _⊔_; z≤n; s≤s)
open import Data.Nat.Properties using (m≤m⊔n; m≤n⊔m; ≤-trans; m≤n⇒m⊔n≡n)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Codegen.AllocExpand
open Classes

------------------------------------------------------------------------
-- A program's sizes
------------------------------------------------------------------------

size-of : AbstractInstr → List ℕ
size-of (instr-alloc-heap _ k) = k ∷ []
size-of (instr-free-heap k)  = k ∷ []
-- (D640: a chain free's blocks are its size's)
size-of (instr-free-chain k _ _) = k ∷ []
-- (plan 0.159 C3: a loop's hold on a list is of its size's list)
size-of (instr-list (l-take _ k)) = k ∷ []
size-of (instr-list (l-give _ k)) = k ∷ []
size-of (instr-list (l-bump _ k)) = k ∷ []
size-of (instr-list (l-bumpt _ k)) = k ∷ []
{-# CATCHALL #-}
size-of _                    = []

sizes : AbstractTrace → List ℕ
sizes []      = []
sizes (i ∷ t) = size-of i ++ sizes t

Sz : AbstractTrace → ℕ → Set
Sz P k = k ∈ sizes P

module Fetch {FS : FrameSemantics} where
  open FlatMachine {FS} using (fetch)

  sz-at : ∀ P n i k → fetch P n ≡ just i → size-of i ≡ k ∷ [] → Sz P k
  sz-at []      n       i k ()
  sz-at (x ∷ P) zero    i k refl e = ∈-++⁺ˡ (subst (k ∈_) (sym e) (here refl))
  sz-at (x ∷ P) (suc n) i k f e = ∈-++⁺ʳ (size-of x) (sz-at P n i k f e)

  -- (D833 option a) either allocation, the class's bump or the pushed one
  sz-alloc : ∀ P n t r k → fetch P n ≡ just (allocI t r k) → Sz P k
  sz-alloc P n false r k f = sz-at P n _ k f refl
  sz-alloc P n true  r k f = sz-at P n _ k f refl

  sz-free : ∀ P n k → fetch P n ≡ just (instr-free-heap k) → Sz P k
  sz-free P n k f = sz-at P n _ k f refl

  sz-chain : ∀ P n k {f l} → fetch P n ≡ just (instr-free-chain k f l) → Sz P k
  sz-chain P n k f = sz-at P n _ k f refl

------------------------------------------------------------------------
-- ★ The pool: one list, every block the largest size
------------------------------------------------------------------------

largest : List ℕ → ℕ
largest = foldr _⊔_ 0

≤-largest : ∀ {k} xs → k ∈ xs → k ≤ largest xs
≤-largest (x ∷ xs) (here refl) = m≤m⊔n x (largest xs)
≤-largest (x ∷ xs) (there m)   = ≤-trans (≤-largest xs m) (m≤n⊔m x (largest xs))

pool : AbstractTrace → Classes
pool P = record { count = 1 ; cls = λ _ → 0 ; bsz = λ k → k ⊔ largest (sizes P) }

module Pool (P : AbstractTrace) where
  C = pool P

  small : 3 + count C ≤ rec-size
  small = s≤s (s≤s (s≤s (s≤s z≤n)))

  in-range : ∀ k → cls C k < count C
  in-range _ = s≤s z≤n

  fits : ∀ k → k ≤ bsz C k
  fits k = m≤m⊔n k _

  uniform : ∀ k k′ → Sz P k → Sz P k′ → cls C k ≡ cls C k′ → bsz C k ≡ bsz C k′
  uniform k k′ s s′ _ = trans (m≤n⇒m⊔n≡n (≤-largest _ s)) (sym (m≤n⇒m⊔n≡n (≤-largest _ s′)))

------------------------------------------------------------------------
-- ★ The slab (D470's allocator): a list per size, each its exact size — when
-- the program's sizes fit the record (at most 60, a head each, and one more
-- list for a size the program never allocates); the pool otherwise
------------------------------------------------------------------------

open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.Nat using (_≡ᵇ_; _≤ᵇ_)
open import Data.List using (length; deduplicate)
import Data.Nat.Properties
import Data.List.Membership.Propositional.Properties
open import Data.Empty using (⊥; ⊥-elim)

-- a size's list: where it first appears among the sizes (past them all if it does not)
idx-of : ℕ → List ℕ → ℕ
idx-of k []       = 0
idx-of k (x ∷ xs) = if k ≡ᵇ x then 0 else suc (idx-of k xs)

private
  idx-≤ : ∀ k xs → idx-of k xs ≤ length xs
  idx-≤ k []       = z≤n
  idx-≤ k (x ∷ xs) = by (k ≡ᵇ x)
    where by : ∀ b → (if b then 0 else suc (idx-of k xs)) ≤ suc (length xs)
          by true  = z≤n
          by false = s≤s (idx-≤ k xs)

  -- the index tells the size apart, among the sizes
  idx-inj : ∀ {k k′} xs → k ∈ xs → k′ ∈ xs → idx-of k xs ≡ idx-of k′ xs → k ≡ k′
  idx-inj {k} {k′} (x ∷ xs) m m′ e = by (k ≡ᵇ x) refl (k′ ≡ᵇ x) refl m m′ e
    where
      by : ∀ b → (k ≡ᵇ x) ≡ b → ∀ b′ → (k′ ≡ᵇ x) ≡ b′ → k ∈ (x ∷ xs) → k′ ∈ (x ∷ xs)
         → (if b then 0 else suc (idx-of k xs)) ≡ (if b′ then 0 else suc (idx-of k′ xs)) → k ≡ k′
      by true  eb true  eb′ _ _ _ = trans (Data.Nat.Properties.≡ᵇ⇒≡ k x (subst Data.Bool.T (sym eb) _))
                                          (sym (Data.Nat.Properties.≡ᵇ⇒≡ k′ x (subst Data.Bool.T (sym eb′) _)))
      by true  _ false _ _ _ ()
      by false _ true  _ _ _ ()
      by false eb false eb′ q q′ e′ = idx-inj xs (tl eb q) (tl eb′ q′) (Data.Nat.Properties.suc-injective e′)
        where
          tl : ∀ {z} → (z ≡ᵇ x) ≡ false → z ∈ (x ∷ xs) → z ∈ xs
          tl {z} f (here refl) = ⊥-elim (no f (Data.Nat.Properties.≡⇒≡ᵇ z z refl))
            where no : ∀ {c} → c ≡ false → Data.Bool.T c → ⊥
                  no refl ()
          tl f (there p) = p

-- ★ (plan 0.159) the sizes smallest first: a class's index (its list's head, `head-word`) by its size, so the first
-- list, whose head an arch may keep in a register (x86-64 `%r14`, `AbstractToX86.head-reg-word`), is the smallest
-- blocks' (a list's cells), whatever order the program's code allocates in
insZ : ℕ → List ℕ → List ℕ
insZ k []       = k ∷ []
insZ k (x ∷ xs) = if k Data.Nat.≤ᵇ x then k ∷ x ∷ xs else x ∷ insZ k xs

sortZ : List ℕ → List ℕ
sortZ []       = []
sortZ (x ∷ xs) = insZ x (sortZ xs)

-- …the same sizes, in another order
private
  insZ-↭ : ∀ k ys → insZ k ys ↭ (k ∷ ys)
  insZ-↭ k []       = Data.List.Relation.Binary.Permutation.Propositional.↭-refl
  insZ-↭ k (y ∷ ys) = by (k Data.Nat.≤ᵇ y)
    where
      by : ∀ b → (if b then k ∷ y ∷ ys else y ∷ insZ k ys) ↭ (k ∷ y ∷ ys)
      by true  = Data.List.Relation.Binary.Permutation.Propositional.↭-refl
      by false = Data.List.Relation.Binary.Permutation.Propositional.↭-trans (prep y (insZ-↭ k ys)) (swap y k Data.List.Relation.Binary.Permutation.Propositional.↭-refl)

  sortZ-↭ : ∀ xs → sortZ xs ↭ xs
  sortZ-↭ []       = Data.List.Relation.Binary.Permutation.Propositional.↭-refl
  sortZ-↭ (x ∷ xs) = Data.List.Relation.Binary.Permutation.Propositional.↭-trans (insZ-↭ x (sortZ xs)) (prep x (sortZ-↭ xs))

-- the program's sizes, once each, smallest first
dsizes : AbstractTrace → List ℕ
dsizes P = sortZ (deduplicate Data.Nat.Properties._≟_ (sizes P))

private
  dsizes-↭ : ∀ P → dsizes P ↭ deduplicate Data.Nat.Properties._≟_ (sizes P)
  dsizes-↭ P = sortZ-↭ (deduplicate Data.Nat.Properties._≟_ (sizes P))

-- …the program's sizes, no others, each once
∈-dsizes⁺ : ∀ P {k} → k ∈ sizes P → k ∈ dsizes P
∈-dsizes⁺ P m =
  Data.List.Relation.Binary.Permutation.Propositional.Properties.∈-resp-↭ (Data.List.Relation.Binary.Permutation.Propositional.↭-sym (dsizes-↭ P))
    (Data.List.Membership.Propositional.Properties.∈-deduplicate⁺ Data.Nat.Properties._≟_ m)

∈-dsizes⁻ : ∀ P {k} → k ∈ dsizes P → k ∈ sizes P
∈-dsizes⁻ P m =
  Data.List.Membership.Propositional.Properties.∈-deduplicate⁻ Data.Nat.Properties._≟_ (sizes P)
    (Data.List.Relation.Binary.Permutation.Propositional.Properties.∈-resp-↭ (dsizes-↭ P) m)

dsizes-! : ∀ P → Data.List.Relation.Unary.Unique.Propositional.Unique (dsizes P)
dsizes-! P =
  Data.List.Relation.Binary.Permutation.Setoid.Properties.Unique-resp-↭ (Relation.Binary.PropositionalEquality.Properties.setoid ℕ)
    (Data.List.Relation.Binary.Permutation.Propositional.↭⇒↭ₛ (Data.List.Relation.Binary.Permutation.Propositional.↭-sym (dsizes-↭ P)))
    (Data.List.Relation.Unary.Unique.DecPropositional.Properties.deduplicate-! Data.Nat.Properties._≟_ (sizes P))

slab-of : AbstractTrace → Bool → Classes
slab-of P true  = record { count = suc (length (dsizes P)) ; cls = λ k → idx-of k (dsizes P) ; bsz = λ k → k }
slab-of P false = pool P

-- whether `n` sizes have a list each
fits-slab : ℕ → Bool
fits-slab n = n ≤ᵇ 60

slab : AbstractTrace → Classes
slab P = slab-of P (fits-slab (length (dsizes P)))

module Slab (P : AbstractTrace) where
  private
    b = length (dsizes P) ≤ᵇ 60

  C = slab P

  -- what the expansion asks, of either branch
  record Asks (C′ : Classes) : Set where
    field
      small    : 3 + count C′ ≤ rec-size
      in-range : ∀ k → cls C′ k < count C′
      fits     : ∀ k → k ≤ bsz C′ k
      uniform  : ∀ k k′ → Sz P k → Sz P k′ → cls C′ k ≡ cls C′ k′ → bsz C′ k ≡ bsz C′ k′

  private
    asks : ∀ b′ → (length (dsizes P) ≤ᵇ 60) ≡ b′ → Asks (slab-of P b′)
    asks true  e = record
      { small    = s≤s (s≤s (s≤s (Data.Nat.Properties.≤-trans (s≤s (Data.Nat.Properties.≤ᵇ⇒≤ _ 60 (subst Data.Bool.T (sym e) _))) (Data.Nat.Properties.≤-reflexive refl))))
      ; in-range = λ k → s≤s (idx-≤ k (dsizes P))
      ; fits     = λ k → Data.Nat.Properties.≤-refl
      ; uniform  = λ k k′ s s′ e′ → idx-inj (dsizes P) (∈-dsizes⁺ P s) (∈-dsizes⁺ P s′) e′ }
    asks false _ = record { small = Pool.small P ; in-range = Pool.in-range P ; fits = Pool.fits P ; uniform = Pool.uniform P }

  A = asks b refl

  small : 3 + count C ≤ rec-size
  small = Asks.small A
  in-range : ∀ k → cls C k < count C
  in-range = Asks.in-range A
  fits : ∀ k → k ≤ bsz C k
  fits = Asks.fits A
  uniform : ∀ k k′ → Sz P k → Sz P k′ → cls C k ≡ cls C k′ → bsz C k ≡ bsz C k′
  uniform = Asks.uniform A

------------------------------------------------------------------------
-- ★ The compiler's choice (`--alloc`, D470 amended): the slab (the default) or
-- the pool
------------------------------------------------------------------------

data Alloc : Set where
  alloc-slab alloc-pool : Alloc

classes : Alloc → AbstractTrace → Classes
classes alloc-slab P = slab P
classes alloc-pool P = pool P

module Choice (a : Alloc) (P : AbstractTrace) where
  C = classes a P

  private
    asks : ∀ a′ → Slab.Asks P (classes a′ P)
    asks alloc-slab = Slab.A P
    asks alloc-pool = record { small = Pool.small P ; in-range = Pool.in-range P ; fits = Pool.fits P ; uniform = Pool.uniform P }

  small : 3 + count C ≤ rec-size
  small = Slab.Asks.small (asks a)
  in-range : ∀ k → cls C k < count C
  in-range = Slab.Asks.in-range (asks a)
  fits : ∀ k → k ≤ bsz C k
  fits = Slab.Asks.fits (asks a)
  uniform : ∀ k k′ → Sz P k → Sz P k′ → cls C k ≡ cls C k′ → bsz C k ≡ bsz C k′
  uniform = Slab.Asks.uniform (asks a)
