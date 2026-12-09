-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.CopyStep — plan 0.157 S2 step 7, D513 (2b): what the image's
-- one-step list copy (`i-lcopy`) owes the local step theorem, from
-- `Core.Values.copy`: its trace frees nothing and allocates, from the counter on,
-- one block of the node's size per node; the counter moves by the nodes.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _<_; _⊔_)
import Data.Nat.Properties
open import Data.List using (List; []; _∷_; _++_; length; replicate)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁻)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Function using (case_of_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base)
import Once.CCC.FrameSemantics

module Once.LinCore.CopyStep
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.Core.Values fmt bw
open import Once.LinCore.Events.Semantics fmt ans bw using (freesOf; evFree)
open import Once.LinCore.CopySpine fmt ans bw using (consV; nilV; El; wL)

private
  frees-++ : ∀ t₁ t₂ → freesOf (t₁ ++ t₂) ≡ freesOf t₁ ++ freesOf t₂
  frees-++ []       t₂ = refl
  frees-++ (x ∷ t₁) t₂ = trans (cong (evFree x ++_) (frees-++ t₁ t₂)) (sym (Data.List.Properties.++-assoc (evFree x) (freesOf t₁) (freesOf t₂)))
    where import Data.List.Properties

  frees-alloc : ∀ t i → freesOf (t ++ alloc i ∷ []) ≡ freesOf t
  frees-alloc t i = trans (frees-++ t (alloc i ∷ [])) (Data.List.Properties.++-identityʳ (freesOf t))
    where import Data.List.Properties

-- ★ a copy frees nothing
frees-copy : ∀ {A} (v : MV A) n → freesOf (proj₂ (proj₂ (copy v n))) ≡ []
frees-copy mone        n = refl
frees-copy (mpair a b) n = trans (frees-++ (proj₂ (proj₂ (copy a n))) _) (cong₂ _++_ (frees-copy a n) (frees-copy b _))
frees-copy (minl a)    n = frees-copy a n
frees-copy (minr b)    n = frees-copy b n
frees-copy (mbase x)   n = refl
frees-copy (mmu {F} i v) n = trans (frees-alloc (proj₂ (proj₂ (copy v n))) (szμ F , proj₁ (proj₂ (copy v n)))) (frees-copy v n)
frees-copy (mct x)     n = frees-copy x n
frees-copy (mfn {X = X} i c x) n = trans (frees-alloc (proj₂ (proj₂ (copy x n))) (szc X , proj₁ (proj₂ (copy x n)))) (frees-copy x n)
frees-copy (mnu {F} {S} i p) n = trans (frees-alloc (proj₂ (proj₂ (copy p n))) (szν F S , proj₁ (proj₂ (copy p n)))) (frees-copy p n)

-- a list's nodes (the nil's one)
nodes : ∀ {F} → LoopL F → MV (μt F) → ℕ
nodes l-list (mmu i (minl _))           = 1
nodes l-list (mmu i (minr (mpair _ s))) = suc (nodes l-list s)
nodes l-nat  (mmu i (minl _))           = 1
nodes l-nat  (mmu i (minr s))           = suc (nodes l-nat s)

-- ★ the counter moves by the nodes
copy-next : ∀ {F} (l : LoopL F) (V : MV (μt F)) n → proj₁ (proj₂ (copy V n)) ≡ nodes l V + n
copy-next l-list (mmu i (minl mone))                  n = refl
copy-next l-list (mmu i (minr (mpair (mbase x) s)))   n = cong suc (copy-next l-list s n)
copy-next l-nat  (mmu i (minl mone))                  n = refl
copy-next l-nat  (mmu i (minr s))                     n = cong suc (copy-next l-nat s n)

-- ★ every cell the copy makes: a node's size, from the counter on
copy-allocs : ∀ {F} (l : LoopL F) (V : MV (μt F)) n {j} → alloc j ∈ proj₂ (proj₂ (copy V n))
            → (proj₁ j ≡ szμ F) × (n ≤ serial j) × (serial j < nodes l V + n)
copy-allocs l-list (mmu i (minl mone)) n (here refl) = refl , Data.Nat.Properties.≤-refl , Data.Nat.Properties.n<1+n n
copy-allocs l-nat  (mmu i (minl mone)) n (here refl) = refl , Data.Nat.Properties.≤-refl , Data.Nat.Properties.n<1+n n
copy-allocs l-list (mmu i (minr (mpair (mbase x) s))) n m = case ∈-++⁻ (proj₂ (proj₂ (copy s n))) m of λ where
  (inj₁ m′) → case copy-allocs l-list s n m′ of λ where
    (e , le , lt) → e , le , Data.Nat.Properties.<-trans lt (Data.Nat.Properties.n<1+n _)
  (inj₂ (here refl)) → refl , subst (n ≤_) (sym (copy-next l-list s n)) (Data.Nat.Properties.m≤n+m n (nodes l-list s))
                     , subst (_< suc (nodes l-list s + n)) (sym (copy-next l-list s n)) (Data.Nat.Properties.n<1+n _)
copy-allocs l-nat (mmu i (minr s)) n m = case ∈-++⁻ (proj₂ (proj₂ (copy s n))) m of λ where
  (inj₁ m′) → case copy-allocs l-nat s n m′ of λ where
    (e , le , lt) → e , le , Data.Nat.Properties.<-trans lt (Data.Nat.Properties.n<1+n _)
  (inj₂ (here refl)) → refl , subst (n ≤_) (sym (copy-next l-nat s n)) (Data.Nat.Properties.m≤n+m n (nodes l-nat s))
                     , subst (_< suc (nodes l-nat s + n)) (sym (copy-next l-nat s n)) (Data.Nat.Properties.n<1+n _)

------------------------------------------------------------------------
-- ★ WHERE THE PIECES ARE: inside a code made of pieces (`CopyLoop.cat`),
-- the rest after `k` of them, its prefix the first `k`; and an instruction
-- the machine fetches, inside the program at its position.
------------------------------------------------------------------------

open import Once.CCC.Machine.SMCore using (AbstractTrace; AbstractInstr)
open import Once.LinCore.LowAt fmt ans bw using (Inside; in-trans; in-r)
open import Once.LinCore.CopyLoop using (cat)
import Data.List
open import Data.Maybe using (Maybe; just; nothing)

catIn : ∀ (Ps : List AbstractTrace) k K
      → Σ (Inside (cat Ps K) (cat (Data.List.drop k Ps) K)) λ ins → proj₁ ins ≡ cat (Data.List.take k Ps) []
catIn Ps       zero    K = ([] , [] , sym (Data.List.Properties.++-identityʳ (cat Ps K))) , refl
  where import Data.List.Properties
catIn []       (suc k) K = ([] , [] , sym (Data.List.Properties.++-identityʳ K)) , refl
  where import Data.List.Properties
catIn (P ∷ Ps) (suc k) K = case catIn Ps k K of λ where
  (ins , e) → in-trans (in-r P (cat Ps K)) ins , cong (P ++_) e

-- the machine's fetch at a position: the instruction there, inside the program
module FetchIn {FS : Once.CCC.FrameSemantics.FrameSemantics} where
  open import Once.CCC.Machine.Flat using (module FlatMachine)
  open FlatMachine {FS} using (fetch)

  fetch-in : ∀ (prog : AbstractTrace) q {x : AbstractInstr}
           → fetch prog q ≡ just x → Σ (Inside prog (x ∷ [])) λ ins → length (proj₁ ins) ≡ q
  fetch-in []       q       ()
  fetch-in (y ∷ ys) zero    refl = ([] , ys , refl) , refl
  fetch-in (y ∷ ys) (suc q) e    = case fetch-in ys q e of λ where
    ((pre , post , eq) , len) → (y ∷ pre , post , cong (y ∷_) eq) , cong suc len

-- a code of pieces: its first `k` pieces, then the rest
cat-split : ∀ (Ps : List AbstractTrace) k K → cat Ps K ≡ cat (Data.List.take k Ps) [] ++ cat (Data.List.drop k Ps) K
cat-split Ps       zero    K = refl
cat-split []       (suc k) K = refl
cat-split (P ∷ Ps) (suc k) K =
  trans (cong (P ++_) (cat-split Ps k K)) (sym (Data.List.Properties.++-assoc P (cat (Data.List.take k Ps) []) (cat (Data.List.drop k Ps) K)))
  where import Data.List.Properties

-- the pre of a subst'd inside: the same
in-subst : ∀ {prog A B : AbstractTrace} (e : A ≡ B) (x : Inside prog A) → proj₁ (subst (Inside prog) e x) ≡ proj₁ x
in-subst refl x = refl
