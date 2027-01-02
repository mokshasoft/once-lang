-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Codegen.AllocClassFacts — what the expansion's simulation asks of the allocators' size classes
-- (`AllocExpandClasses`, which the compiler runs; no compiler module imports this one): a block at least its request
-- (`fits`), one size per class over the program's sizes (`uniform`), every class's head inside the record (`small`,
-- `in-range`), of the pool, the slab and the compiler's choice; and the program's distinct sizes (`dsizes`): its sizes,
-- no others, each once.
------------------------------------------------------------------------

module Once.CCC.Codegen.AllocClassFacts where

open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; _++_; length; deduplicate)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ)
import Data.List.Membership.Propositional.Properties
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; prep; swap)
import Data.List.Relation.Binary.Permutation.Propositional.Properties
import Data.List.Relation.Binary.Permutation.Setoid.Properties
import Data.List.Relation.Unary.Unique.Propositional
import Data.List.Relation.Unary.Unique.DecPropositional.Properties
open import Data.Maybe using (just)
open import Data.Nat using (ℕ; zero; suc; _+_; _<_; _≤_; _≤ᵇ_; _≡ᵇ_; z≤n; s≤s)
import Data.Nat.Properties
open import Data.Nat.Properties using (m≤m⊔n; m≤n⊔m; ≤-trans; m≤n⇒m⊔n≡n)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)
import Relation.Binary.PropositionalEquality.Properties
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Codegen.AllocExpand using (Classes; module Classes; allocI)
open import Once.CCC.Codegen.AllocExpandClasses using (size-of; sizes; Sz; largest; pool; idx-of; insZ; sortZ; dsizes; slab-of; slab; Alloc; alloc-slab; alloc-pool; classes)
open Classes

------------------------------------------------------------------------
-- ★ An instruction's size is the program's
------------------------------------------------------------------------

module Fetch {FS : FrameSemantics} where
  open FlatMachine {FS} using (fetch)

  sz-at : ∀ P n i k → fetch P n ≡ just i → size-of i ≡ k ∷ [] → Sz P k
  sz-at []      n       i k ()
  sz-at (x ∷ P) zero    i k refl e = ∈-++⁺ˡ (subst (k ∈_) (sym e) (here refl))
  sz-at (x ∷ P) (suc n) i k f e = ∈-++⁺ʳ (size-of x) (sz-at P n i k f e)

  -- (D834 option a) either allocation, the class's bump or the pushed one
  sz-alloc : ∀ P n t r k → fetch P n ≡ just (allocI t r k) → Sz P k
  sz-alloc P n false r k f = sz-at P n _ k f refl
  sz-alloc P n true  r k f = sz-at P n _ k f refl

  sz-free : ∀ P n k → fetch P n ≡ just (instr-free-heap k) → Sz P k
  sz-free P n k f = sz-at P n _ k f refl

  sz-chain : ∀ P n k {f l} → fetch P n ≡ just (instr-free-chain k f l) → Sz P k
  sz-chain P n k f = sz-at P n _ k f refl

------------------------------------------------------------------------
-- ★ The pool
------------------------------------------------------------------------

≤-largest : ∀ {k} xs → k ∈ xs → k ≤ largest xs
≤-largest (x ∷ xs) (here refl) = m≤m⊔n x (largest xs)
≤-largest (x ∷ xs) (there m)   = ≤-trans (≤-largest xs m) (m≤n⊔m x (largest xs))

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
-- ★ The distinct sizes, and a size's list among them
------------------------------------------------------------------------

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

------------------------------------------------------------------------
-- ★ The slab, and the compiler's choice
------------------------------------------------------------------------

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
