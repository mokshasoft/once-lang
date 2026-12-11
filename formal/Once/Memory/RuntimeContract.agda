-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Memory.RuntimeContract
--
-- What the runtime/linker must provide.
--
-- This is a RECORD - architectures provide a single instance of this
-- record, consolidating all runtime assumptions.
--
-- Categories of guarantees:
--   1. Memory bounds (from OS/linker)
--   2. Region disjointness (linker guarantee)
--   3. Code region sufficiency (compiler + linker)
--
-- The compiler invariant (dealloc-well-formed) stays in DirectSimulation
-- since it's about IR well-formedness, not runtime guarantees.
------------------------------------------------------------------------

module Once.Memory.RuntimeContract where

open import Data.Nat.Base using (ℕ; _≤_; _<_; _*_; z≤n)
open import Data.Nat.Properties using (<-irrefl; ≤-<-trans; <-trans; *-assoc)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Relation.Nullary.Negation.Core using (¬_)

-- Import core types from existing MemoryLayoutSemantics
-- (keeping compatibility with existing codebase)
open import Once.Memory.MemoryLayoutSemantics
  using (Addr; RegionBounds; InRegion)

------------------------------------------------------------------------
-- RuntimeContract: Everything the runtime must guarantee
------------------------------------------------------------------------

-- D765: indexed by the machine's ADDRESS SPACE, `space` (= 2^w, the word
-- modulus of the target): an address is a machine word, so every region the
-- platform hands the program lies below it.
record RuntimeContract (space : ℕ) : Set where
  field
    --------------------------------------------------------------------
    -- Memory Region Bounds (provided by OS/linker)
    --
    -- PLAN 0.100 P0: the regions are ORDERED, stack below heap below code,
    -- and their disjointness is a THEOREM of that order. The contract used to
    -- POSTULATE disjointness while placing the stack AND the code at address
    -- 0, and it bounded EVERY program length by `code-upper` — so every
    -- `RuntimeContract` was empty and the per-arch postulates were postulates
    -- of `⊥`. An order is satisfiable — `Once.Certified.Models.an-instance`
    -- builds one, on the apex (D302) — and nothing of the old content was used.
    --------------------------------------------------------------------

    stack-upper : ℕ    -- Stack region: [0, stack-upper]
    heap-lower  : ℕ    -- Heap region:  [heap-lower, heap-upper]
    heap-upper  : ℕ
    code-lower  : ℕ    -- Code region:  [code-lower, code-upper]
    code-upper  : ℕ

    stack<heap : stack-upper < heap-lower
    heap-valid : heap-lower ≤ heap-upper
    heap<code  : heap-upper < code-lower
    code-valid : code-lower ≤ code-upper

    -- D765 (plan 0.159, "Certified has no unproved parameters"): THE REGIONS
    -- ARE ADDRESSES. The highest region ends inside the address space, so every
    -- stack, heap and code address the platform gives out is a machine word.
    -- Before it, nothing said the loader's stack top (`stack-top`, `InStack`)
    -- was representable, and the per-arch `RegRange`/`AddrNoWrap` premises
    -- stood in for it (one of them refutable). With it, the stack pointer and
    -- every frame base are words by their type (`StackAddr.in-stack`), a
    -- theorem (`…ResourceBounds.frame-range`). A clause of the accepted
    -- platform contract, like the order above: satisfiable
    -- (`Once.Certified.Models`), and true of every real loader.
    in-space   : code-upper < space

  -- the stack, below the code, is in the address space too
  stack-in-space : stack-upper < space
  stack-in-space = <-trans stack<heap (≤-<-trans heap-valid (<-trans heap<code (≤-<-trans code-valid in-space)))

  --------------------------------------------------------------------
  -- Derived: Construct RegionBounds from fields
  --------------------------------------------------------------------

  stack-bounds : RegionBounds
  stack-bounds = record { lower = 0 ; upper = stack-upper ; bounds-valid = z≤n }

  heap-bounds : RegionBounds
  heap-bounds = record { lower = heap-lower ; upper = heap-upper ; bounds-valid = heap-valid }

  code-bounds : RegionBounds
  code-bounds = record { lower = code-lower ; upper = code-upper ; bounds-valid = code-valid }

  --------------------------------------------------------------------
  -- Region Disjointness — no address belongs to two regions, because each
  -- region ends below the next one's start.
  --------------------------------------------------------------------

  private
    -- `a ≤ x < y ≤ a` is impossible
    gap : ∀ {a x y} → a ≤ x → x < y → y ≤ a → ⊥
    gap a≤x x<y y≤a = <-irrefl refl (≤-<-trans y≤a (≤-<-trans a≤x x<y))

  stack<code : stack-upper < code-lower
  stack<code = <-trans stack<heap (≤-<-trans heap-valid heap<code)

  intervals-disjoint : ∀ (a : Addr) →
    ¬ (InRegion stack-bounds a × InRegion heap-bounds a) ×
    ¬ (InRegion stack-bounds a × InRegion code-bounds a) ×
    ¬ (InRegion heap-bounds a × InRegion code-bounds a)
  intervals-disjoint a =
      (λ { ((_ , a≤s) , (h≤a , _)) → gap a≤s stack<heap h≤a })
    , (λ { ((_ , a≤s) , (c≤a , _)) → gap a≤s stack<code c≤a })
    , (λ { ((_ , a≤h) , (c≤a , _)) → gap a≤h heap<code c≤a })

------------------------------------------------------------------------
-- WHAT THE LOADER HANDS THE PROGRAM (plan 0.111 S4): a stack pointer `top` in
-- the stack's region, at a multiple of `align` bytes. `align` is what the
-- PLATFORM gives (its executable format, or its start code), not what the
-- target's calls need, which is the convention's (`Spec.ABI.Convention`): a
-- target shows that the first suffices for the second.
------------------------------------------------------------------------
Aligned : ℕ → ℕ → Set
Aligned align a = Σ ℕ (λ k → a ≡ k * align)

record LoaderContract (InStack : ℕ → Set) (align top : ℕ) : Set where
  field
    top-in-stack : InStack top
    top-aligned  : Aligned align top

-- an address at a multiple of `align` is at a multiple of what divides it
aligned-to : ∀ {align n a} → Aligned n align → Aligned align a → Aligned n a
aligned-to {n = n} (m , refl) (k , refl) = k * m , sym (*-assoc k m n)
