-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Codegen.AllocExpandClasses — the allocators, as choices of size
-- classes for a program (D470 amended, plan 0.146 B1.6 items 3c4/3c5).
--
-- A program's SIZES are its allocations' and frees' block sizes (a chain free's too, D640). The POOL is one
-- free list whose blocks are the largest size (`--alloc=pool`): every block of
-- the program is allocated at it, so any block serves any request. What the
-- expansion's simulation asks of a choice (`AllocExpandEvents`), proved in
-- `AllocClassFacts` (this module is what the compiler runs): a block at
-- least its request (`fits`), one size per class over the program's sizes
-- (`uniform`), every class's head inside the record (`small`, `in-range`).
------------------------------------------------------------------------

module Once.CCC.Codegen.AllocExpandClasses where

open import Data.List using (List; []; _∷_; _++_; foldr)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Nat using (ℕ; suc; _⊔_)
open import Once.CCC.Machine.SMCore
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

------------------------------------------------------------------------
-- ★ The pool: one list, every block the largest size
------------------------------------------------------------------------

largest : List ℕ → ℕ
largest = foldr _⊔_ 0

pool : AbstractTrace → Classes
pool P = record { count = 1 ; cls = λ _ → 0 ; bsz = λ k → k ⊔ largest (sizes P) }

------------------------------------------------------------------------
-- ★ The slab (D470's allocator): a list per size, each its exact size — when
-- the program's sizes fit the record (at most 60, a head each, and one more
-- list for a size the program never allocates); the pool otherwise
------------------------------------------------------------------------

open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.Nat using (_≡ᵇ_; _≤ᵇ_)
open import Data.List using (length; deduplicate)
import Data.Nat.Properties

-- a size's list: where it first appears among the sizes (past them all if it does not)
idx-of : ℕ → List ℕ → ℕ
idx-of k []       = 0
idx-of k (x ∷ xs) = if k ≡ᵇ x then 0 else suc (idx-of k xs)

-- ★ (plan 0.159) the sizes smallest first: a class's index (its list's head, `head-word`) by its size, so the first
-- list, whose head an arch may keep in a register (x86-64 `%r14`, `AbstractToX86.head-reg-word`), is the smallest
-- blocks' (a list's cells), whatever order the program's code allocates in
insZ : ℕ → List ℕ → List ℕ
insZ k []       = k ∷ []
insZ k (x ∷ xs) = if k Data.Nat.≤ᵇ x then k ∷ x ∷ xs else x ∷ insZ k xs

sortZ : List ℕ → List ℕ
sortZ []       = []
sortZ (x ∷ xs) = insZ x (sortZ xs)

-- the program's sizes, once each, smallest first
dsizes : AbstractTrace → List ℕ
dsizes P = sortZ (deduplicate Data.Nat.Properties._≟_ (sizes P))

slab-of : AbstractTrace → Bool → Classes
slab-of P true  = record { count = suc (length (dsizes P)) ; cls = λ k → idx-of k (dsizes P) ; bsz = λ k → k }
slab-of P false = pool P

-- whether `n` sizes have a list each
fits-slab : ℕ → Bool
fits-slab n = n ≤ᵇ 60

slab : AbstractTrace → Classes
slab P = slab-of P (fits-slab (length (dsizes P)))

------------------------------------------------------------------------
-- ★ The compiler's choice (`--alloc`, D470 amended): the slab (the default) or
-- the pool
------------------------------------------------------------------------

data Alloc : Set where
  alloc-slab alloc-pool : Alloc

classes : Alloc → AbstractTrace → Classes
classes alloc-slab P = slab P
classes alloc-pool P = pool P
