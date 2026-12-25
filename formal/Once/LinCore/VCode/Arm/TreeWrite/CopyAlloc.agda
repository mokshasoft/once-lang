-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.CopyAlloc — plan 0.159, the other tree walks, map B30: the lent copy's allocator.
-- Each node's copy a fresh cell of `w` words (`bump`), `k` of them (`bumpN`): the next block `k` on, the fresh blocks
-- `w` words, the others as they were, the freed marks kept; the frames' entries commute with it (`enterN-bump`), so the
-- stack's invariant holds at the bumped allocator (`stk-alloc`). The fresh blocks of a run, as a list (`rng`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _<_; _≤_; z≤n; s≤s)
import Data.Nat
import Data.Nat.Properties
open import Data.Bool.Base using (Bool)
open import Data.List using (List; []; _∷_; length)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; AllocState; module AllocState; size-with)
open import Once.CCC.Machine.FlatPtrBounds using (size-with-new; size-with-old)
open import Data.List.Membership.Propositional using (_∈_)

module Once.LinCore.VCode.Arm.TreeWrite.CopyAlloc (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module Step)
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Arm.Recursion.Push
import Once.CCC.Machine.Flat

-- ★ the blocks from `N`, `k` of them
rng : ℕ → ℕ → List ℕ
rng N zero    = []
rng N (suc k) = N ∷ rng (suc N) k

rng-in : ∀ N k {b} → b ∈ rng N k → N ≤ b × b < N + k
rng-in N (suc k) (here refl) = Data.Nat.Properties.≤-refl , subst (N <_) (sym (Data.Nat.Properties.+-suc N k)) (s≤s (Data.Nat.Properties.m≤m+n N k))
rng-in N (suc k) {b} (there m) =
  let (lo , hi) = rng-in (suc N) k m in Data.Nat.Properties.<⇒≤ lo , subst (b <_) (sym (Data.Nat.Properties.+-suc N k)) hi

in-rng : ∀ N k {b} → N ≤ b → b < N + k → b ∈ rng N k
in-rng N zero    lo hi = Data.Empty.⊥-elim (Data.Nat.Properties.<-irrefl refl (Data.Nat.Properties.<-≤-trans hi (subst (_≤ _) (sym (Data.Nat.Properties.+-identityʳ N)) lo)))
  where import Data.Empty
in-rng N (suc k) {b} lo hi = by (Data.Nat.Properties.m≤n⇒m<n∨m≡n lo)
  where
    by : (N < b) ⊎ (N ≡ b) → b ∈ rng N (suc k)
    by (inj₁ lt) = there (in-rng (suc N) k lt (subst (b <_) (Data.Nat.Properties.+-suc N k) hi))
    by (inj₂ eq) = here (sym eq)

-- (the blocks of a run after another's)
rng-split : ∀ N k₁ k₂ {b} → b ∈ rng N (k₁ + k₂) → (b ∈ rng N k₁) ⊎ (b ∈ rng (N + k₁) k₂)
rng-split N zero     k₂ {b} m = inj₂ (subst (λ z → b ∈ rng z k₂) (sym (Data.Nat.Properties.+-identityʳ N)) m)
rng-split N (suc k₁) k₂ (here refl) = inj₁ (here refl)
rng-split N (suc k₁) k₂ {b} (there m) = by (rng-split (suc N) k₁ k₂ m)
  where
    by : (b ∈ rng (suc N) k₁) ⊎ (b ∈ rng (suc N + k₁) k₂) → (b ∈ rng N (suc k₁)) ⊎ (b ∈ rng (N + suc k₁) k₂)
    by (inj₁ x) = inj₁ (there x)
    by (inj₂ y) = inj₂ (subst (λ z → b ∈ rng z k₂) (sym (Data.Nat.Properties.+-suc N k₁)) y)

module CA {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; module Mem)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (allocM)
  open Once.LinCore.VCode.Arm.Recursion.Push.PP fmt ans bw {FS} U ncty wordOf ldConst fr P using (Stk; module Stk; enterN)

  -- ★ the allocator, bumped once a cell of `w` words
  bump : ℕ → AllocState {FS} → AllocState {FS}
  bump w a = record a { next-heap-ref = suc (AllocState.next-heap-ref a)
                      ; block-size = size-with w (AllocState.next-heap-ref a) (AllocState.block-size a) }

  bumpN : ℕ → ℕ → AllocState {FS} → AllocState {FS}
  bumpN w zero    a = a
  bumpN w (suc k) a = bumpN w k (bump w a)

  bumpN-+ : ∀ w k₁ k₂ a → bumpN w k₂ (bumpN w k₁ a) ≡ bumpN w (k₁ + k₂) a
  bumpN-+ w zero     k₂ a = refl
  bumpN-+ w (suc k₁) k₂ a = bumpN-+ w k₁ k₂ (bump w a)

  next-bumpN : ∀ w k a → AllocState.next-heap-ref (bumpN w k a) ≡ AllocState.next-heap-ref a + k
  next-bumpN w zero    a = sym (Data.Nat.Properties.+-identityʳ _)
  next-bumpN w (suc k) a = trans (next-bumpN w k (bump w a)) (sym (Data.Nat.Properties.+-suc _ k))

  freed-bumpN : ∀ w k a b → AllocState.freed (bumpN w k a) b ≡ AllocState.freed a b
  freed-bumpN w zero    a b = refl
  freed-bumpN w (suc k) a b = freed-bumpN w k (bump w a) b

  frame-bumpN : ∀ w k a → AllocState.current-frame (bumpN w k a) ≡ AllocState.current-frame a
  frame-bumpN w zero    a = refl
  frame-bumpN w (suc k) a = frame-bumpN w k (bump w a)

  -- the blocks met before keep their sizes
  size-old : ∀ w k a b → b < AllocState.next-heap-ref a → AllocState.block-size (bumpN w k a) b ≡ AllocState.block-size a b
  size-old w zero    a b lt = refl
  size-old w (suc k) a b lt =
    trans (size-old w k (bump w a) b (Data.Nat.Properties.m<n⇒m<1+n lt))
          (size-with-old FS w (AllocState.next-heap-ref a) (AllocState.block-size a) b (Data.Nat.Properties.<⇒≢ lt))

  -- the fresh blocks `w` words
  size-new : ∀ w k a b → AllocState.next-heap-ref a ≤ b → b < AllocState.next-heap-ref a + k → AllocState.block-size (bumpN w k a) b ≡ w
  size-new w zero    a b lo hi = Data.Empty.⊥-elim (Data.Nat.Properties.<-irrefl refl (Data.Nat.Properties.<-≤-trans hi (subst (_≤ b) (sym (Data.Nat.Properties.+-identityʳ _)) lo)))
    where import Data.Empty
  size-new w (suc k) a b lo hi = by (Data.Nat.Properties.m≤n⇒m<n∨m≡n lo)
    where
      by : (AllocState.next-heap-ref a < b) ⊎ (AllocState.next-heap-ref a ≡ b) → AllocState.block-size (bumpN w (suc k) a) b ≡ w
      by (inj₁ lt) = size-new w k (bump w a) b lt (subst (b <_) (Data.Nat.Properties.+-suc _ k) hi)
      by (inj₂ eq) = trans (size-old w k (bump w a) b (subst (_< suc (AllocState.next-heap-ref a)) eq (Data.Nat.Properties.n<1+n _)))
                           (subst (λ z → size-with w (AllocState.next-heap-ref a) (AllocState.block-size a) z ≡ w) eq
                                  (size-with-new FS w (AllocState.next-heap-ref a) (AllocState.block-size a)))

  -- the frames' entries commute with an allocation
  enterN-bump : ∀ w k a → enterN k (bump w a) ≡ bump w (enterN k a)
  enterN-bump w zero    a = refl
  enterN-bump w (suc k) a = cong (Once.CCC.Machine.Flat.FlatMachine.enter-frame {FS} 1) (enterN-bump w k a)

  next-enterN : ∀ k a → AllocState.next-heap-ref (enterN k a) ≡ AllocState.next-heap-ref a
  next-enterN zero    a = refl
  next-enterN (suc k) a = next-enterN k a

  -- ★ the stack's invariant at the bumped allocator
  stk-alloc : ∀ {a M rs m} w → Stk a M rs m → Stk (bump w a) M rs (allocM m w)
  stk-alloc {a} {M} {rs} {m} w S = record
    { al  = trans (cong (bump w) (Stk.al S)) (cong (λ a′ → record a′ { freed = M }) (sym (enterN-bump w (length rs) a)))
    ; sf  = Stk.sf S
    ; hlt = Stk.hlt S }

  -- the machine's next block, the stack's
  next-stk : ∀ {a M rs m} → Stk a M rs m → AllocState.next-heap-ref (Mem.alloc m) ≡ AllocState.next-heap-ref a
  next-stk {a} {M} {rs} S = trans (cong AllocState.next-heap-ref (Stk.al S)) (next-enterN (length rs) a)

  size-stk : ∀ {a M rs m} → Stk a M rs m → ∀ b → AllocState.block-size (Mem.alloc m) b ≡ AllocState.block-size a b
  size-stk {a} {M} {rs} S b = trans (cong (λ al → AllocState.block-size al b) (Stk.al S)) (size-enterN (length rs) a)
    where
      size-enterN : ∀ k (a′ : AllocState {FS}) → AllocState.block-size (enterN k a′) b ≡ AllocState.block-size a′ b
      size-enterN zero    a′ = refl
      size-enterN (suc k) a′ = size-enterN k a′

  freed-stk : ∀ {a M rs m} → Stk a M rs m → ∀ b → AllocState.freed (Mem.alloc m) b ≡ M b
  freed-stk S b = cong (λ al → AllocState.freed al b) (Stk.al S)
