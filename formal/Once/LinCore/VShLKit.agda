-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VShLKit — plan 0.159, D743 item 4 (the lowering's Shape):
-- ★ THE FRAME KIT for `VShLBase`'s runs: a block list in normal form
-- `B ++ X` through reserves and fills (`res-fr`, `fill-at`), a sub-run's
-- agreement cut out of its parent's (`agB-sub`, `agS-sub`), and the plain
-- instruction lists the lowering emits (`ldN`, `stN`, tags), good at `D`.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≡ᵇ_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.LinCore.Flat using (Base)

module Once.LinCore.VShLKit (fmt : TargetNum) (bw : Base → ℕ) {FS : FrameSemantics} where

open import Data.Bool using (Bool; true; false; _∧_; _∨_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.List using (List; []; _∷_; _++_; length; take; drop; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
import Data.List.Properties
import Data.Nat.Properties
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.CCC.Machine.SMCore using (AbstractInstr)
open import Once.LinCore.Flat using (Lit)
open import Once.LinCore.Image fmt bw
open import Once.LinCore.Keys fmt bw using (Univ; cty)
open import Once.LinCore.VCode fmt using (VFun; VBlock; vblock; module VBlock; VIns; VCode; _⨾_; jmp; brt; ret; leave; vtag; vld; vst; vfree)
open import Once.LinCore.VAlloc fmt using (memN; useI; defI; blockAt)
open import Once.LinCore.VShScope fmt using (_⊆_; ⟨_⟩; mem-++′; ⊆-++ˡ; _∈ₙ_; ∈h; ∈t; ∈ₙ-mem; mem-∈ₙ)
open import Once.LinCore.VPvValid fmt using (mem-++ˡ; mem-++ʳ)
open import Once.LinCore.VLower fmt bw
open import Once.LinCore.VShLBase fmt bw {FS}

len-snoc : ∀ {A : Set} (B : List A) b → length (B ++ b ∷ []) ≡ suc (length B)
len-snoc []      b = refl
len-snoc (x ∷ B) b = cong suc (len-snoc B b)

+1 : ∀ n → n + 1 ≡ suc n
+1 n = Data.Nat.Properties.+-comm n 1

+2 : ∀ n → n + 2 ≡ suc (suc n)
+2 n = Data.Nat.Properties.+-comm n 2

+0 : ∀ n → n ≡ n + 0
+0 n = sym (Data.Nat.Properties.+-identityʳ n)

-- a list's names: among its head and its tail (a list's head and tail, whatever its length)
hd-drop : ∀ xs → xs ⊆ (hd xs ∷ drop 1 xs)
hd-drop []       = ⟨ (λ n ()) ⟩
hd-drop (x ∷ xs) = ⊆-refl

-- a list's last word first: the same names
lastN-in : ∀ x xs → memN (lastN (x ∷ xs)) (x ∷ xs) ≡ true
lastN-in x []       = here-m x []
lastN-in x (y ∷ xs) = ∨-r (Data.Nat._≡ᵇ_ (lastN (y ∷ xs)) x) (lastN-in y xs)

initN-sub : ∀ x xs → initN (x ∷ xs) ⊆ (x ∷ xs)
initN-sub x []       = ⊆-[]
initN-sub x (y ∷ xs) = ⊆-∷ (here-m x (y ∷ xs)) (⊆-tr (initN-sub y xs) ⟨ (λ n m → ∨-r (n ≡ᵇ x) m) ⟩)

-- (each name of the list is the last or among the rest: `initN` drops the last only)
cellOrd-⊇ : ∀ xs → xs ⊆ cellOrd xs
cellOrd-⊇ []       = ⊆-[]
cellOrd-⊇ (x ∷ xs) = ⟨ (λ n m → go x xs n m) ⟩
  where
    -- n among x ∷ xs: it is the last, or among the list without its last
    go : ∀ x xs n → memN n (x ∷ xs) ≡ true → memN n (lastN (x ∷ xs) ∷ initN (x ∷ xs)) ≡ true
    go x []       n m = m
    go x (y ∷ ys) n m = split (n ≡ᵇ x) refl m
      where
        split : ∀ b → (n ≡ᵇ x) ≡ b → b ∨ memN n (y ∷ ys) ≡ true → memN n (lastN (y ∷ ys) ∷ x ∷ initN (y ∷ ys)) ≡ true
        split true  e _ = ∨-r (n ≡ᵇ lastN (y ∷ ys)) (subst (λ b → b ∨ memN n (initN (y ∷ ys)) ≡ true) (sym e) refl)
        split false e q = shuffle (go y ys n q)
          where
            shuffle : memN n (lastN (y ∷ ys) ∷ initN (y ∷ ys)) ≡ true → memN n (lastN (y ∷ ys) ∷ x ∷ initN (y ∷ ys)) ≡ true
            shuffle q′ = or3 (n ≡ᵇ lastN (y ∷ ys)) q′
              where
                or3 : ∀ a → a ∨ memN n (initN (y ∷ ys)) ≡ true → a ∨ ((n ≡ᵇ x) ∨ memN n (initN (y ∷ ys))) ≡ true
                or3 true  _ = refl
                or3 false r = ∨-r (n ≡ᵇ x) r

cellOrd-⊆ : ∀ xs → cellOrd xs ⊆ xs
cellOrd-⊆ []       = ⊆-[]
cellOrd-⊆ (x ∷ xs) = ⊆-∷ (lastN-in x xs) (initN-sub x xs)

------------------------------------------------------------------------

module K (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
         (ldConst : ∀ {b} → Lit b → AbstractInstr) (VP : List (VFun ℕ)) (mr : Maybe ℕ) where
  open L U ncty ldConst VP mr
  open Lowering U ncty

  ----------------------------------------------------------------------
  -- ★ the frame
  ----------------------------------------------------------------------

  res-fr : ∀ {σ : St} {B X} → St.blks σ ≡ B ++ X → St.blks (proj₂ (reserve σ)) ≡ B ++ (X ++ ph ∷ [])
  res-fr {B = B} {X} e = trans (cong (_++ ph ∷ []) e) (Data.List.Properties.++-assoc B X (ph ∷ []))

  fr-0 : ∀ (σ : St) → St.blks σ ≡ St.blks σ ++ []
  fr-0 σ = sym (Data.List.Properties.++-identityʳ (St.blks σ))

  fill-at : ∀ {σ : St} {B X} i b l → St.blks σ ≡ B ++ X → l ≡ length B + i → St.blks (fill l b σ) ≡ B ++ setAt X i b
  fill-at {σ} {B} {X} i b l e q = trans (cong₂ (λ z m → setAt z m b) e q) (setAt-++ B i b)

  -- a sub-run after `r₀`: the frame through it
  fr-then : ∀ {σ σ′ : St} {B X R} → St.blks σ ≡ B ++ X → St.blks σ′ ≡ St.blks σ ++ R → St.blks σ′ ≡ B ++ (X ++ R)
  fr-then {B = B} {X} {R} e e′ = trans e′ (trans (cong (_++ R) e) (Data.List.Properties.++-assoc B X R))

  agB-sub : ∀ {bs n m X} P R Q → AgB bs n X → X ≡ P ++ R ++ Q → m ≡ n + length P → AgB bs m R
  agB-sub {bs} {n} P R Q a refl refl = proj₁ (agB-++ bs (n + length P) R (proj₂ (agB-++ bs n P a)))

  agS-sub : ∀ {S n m X} P R Q → AgS S n X → X ≡ P ++ R ++ Q → m ≡ n + length P → AgS S m R
  agS-sub {S} {n} P R Q a refl refl = proj₁ (agS-++ S (n + length P) R (proj₂ (agS-++ S n P a)))

  -- a scope agreed: contained
  sc-of : ∀ {S : ℕ → List ℕ} {l D} → S l ≡ D → S l ⊆ D
  sc-of e = subst (λ x → x ⊆ _) (sym e) ⊆-refl

  -- a final block agreed at a label spelled otherwise
  blk-at : ∀ {bs l l′ b} → l ≡ l′ → blockAt bs l′ ≡ just b → blockAt bs l ≡ just b
  blk-at refl e = e

  scp-at : ∀ {S : ℕ → List ℕ} {l l′ D} → l ≡ l′ → S l′ ≡ D → S l ≡ D
  scp-at refl e = e

  ----------------------------------------------------------------------
  -- ★ plain instruction lists
  ----------------------------------------------------------------------

  -- loads from `p`: the loaded names defined
  ldN-ok : ∀ D p o ns → memN p D ≡ true → GoodL D (ldN p o ns)
  ldN-ok D p o []       m = tt
  ldN-ok D p o (n ∷ ns) m = (⊆-∷ m ⊆-[] , (λ _ → refl) , refl) , ldN-ok (n ∷ D) p (suc o) ns (∨-r (p ≡ᵇ n) m)

  ldN-def : ∀ D p o ns → ns ⊆ afterL D (ldN p o ns)
  ldN-def D p o []       = ⊆-[]
  ldN-def D p o (n ∷ ns) = ⊆-∷ (mem-after (n ∷ D) (ldN p (suc o) ns) n (here-m n D)) (ldN-def (n ∷ D) p (suc o) ns)
    where
      mem-after : ∀ D′ is x → memN x D′ ≡ true → memN x (afterL D′ is) ≡ true
      mem-after D′ is x m = _⊆_.get (after-⊇ D′ is) x m

  -- stores into `p`: nothing defined
  stN-ok : ∀ D p o ns → memN p D ≡ true → ns ⊆ D → GoodL D (stN p o ns)
  stN-ok D p o []       m s = tt
  stN-ok D p o (n ∷ ns) m s = (⊆-∷ m (⊆-∷ (mem-of s) ⊆-[]) , (λ _ → refl) , refl) , stN-ok D p (suc o) ns m (⊆-r (n ∷ []) s)

  stN-after : ∀ D p o ns → afterL D (stN p o ns) ≡ D
  stN-after D p o []       = refl
  stN-after D p o (n ∷ ns) = stN-after D p (suc o) ns

  -- tags: the tagged names defined
  tags-ok : ∀ D t ns → GoodL D (map (λ n → vtag n t) ns)
  tags-ok D t []       = tt
  tags-ok D t (n ∷ ns) = (⊆-[] , (λ _ → refl) , refl) , tags-ok (n ∷ D) t ns

  tags-def : ∀ D t ns → ns ⊆ afterL D (map (λ n → vtag n t) ns)
  tags-def D t []       = ⊆-[]
  tags-def D t (n ∷ ns) = ⊆-∷ (_⊆_.get (after-⊇ (n ∷ D) (map (λ n → vtag n t) ns)) n (here-m n D)) (tags-def (n ∷ D) t ns)

  freeIf-ok : ∀ D b p n → memN p D ≡ true → GoodL D (freeIf b p n)
  freeIf-ok D true  p n m = (⊆-∷ m ⊆-[] , (λ _ → refl) , refl) , tt
  freeIf-ok D false p n m = tt

  freeIf-after : ∀ D b p n → afterL D (freeIf b p n) ≡ D
  freeIf-after D true  p n = refl
  freeIf-after D false p n = refl
