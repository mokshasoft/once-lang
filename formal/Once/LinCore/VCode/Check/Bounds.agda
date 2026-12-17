-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Check.Bounds — plan 0.159 C12.4: what the allocator's walk records of a name live across an
-- instruction that writes registers (`Alloc.Edges`, a name and how many of the first registers are written).
--
-- `bnd n es` is the most recorded for `n`. Each function that builds the record is one equation of it, so the check's soundness
-- and its monotonicity (`Check.QuietOps`) need no case on the instruction: a call, a closure call, a SigOp are alike.
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.VCode.Check.Bounds (fmt : TargetNum) where

open import Data.Nat using (ℕ; zero; suc; _⊔_; _⊓_; _≡ᵇ_; _≤ᵇ_; _≤_)
import Data.Nat.Properties
open import Data.Bool using (Bool; true; false; _∧_; _∨_; if_then_else_; T)
open import Data.Bool.ListAction using (all)
open import Data.List using (List; []; _∷_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.LinCore.VCode.Syntax fmt using (VIns; VCode; _⨾_)
open import Once.LinCore.VCode.Compile.Alloc fmt using (memN; minusN; defI; Edges; Writes; put; raise; both; module Walk)

-- `w` for a name `t` says yes of, else none
on : Bool → ℕ → ℕ
on t w = if t then w else 0

bnd : ℕ → Edges → ℕ
bnd n []             = 0
bnd n ((m , v) ∷ es) = on (n ≡ᵇ m) v ⊔ bnd n es

private
  eqb : ∀ a b → (a ≡ᵇ b) ≡ true → a ≡ b
  eqb a b e = Data.Nat.Properties.≡ᵇ⇒≡ a b (subst T (sym e) tt)

  on-⊔ : ∀ t v w → on t (v ⊔ w) ≡ on t w ⊔ on t v
  on-⊔ true  v w = Data.Nat.Properties.⊔-comm v w
  on-⊔ false v w = refl

  on-∨ : ∀ s t w → on (s ∨ t) w ≡ on s w ⊔ on t w
  on-∨ true  true  w = sym (Data.Nat.Properties.⊔-idem w)
  on-∨ true  false w = sym (Data.Nat.Properties.⊔-identityʳ w)
  on-∨ false t     w = refl

  on-0 : ∀ t → on t 0 ≡ 0
  on-0 true  = refl
  on-0 false = refl

  swap : ∀ a b c → a ⊔ (b ⊔ c) ≡ b ⊔ (a ⊔ c)
  swap a b c = trans (sym (Data.Nat.Properties.⊔-assoc a b c))
                     (trans (cong (_⊔ c) (Data.Nat.Properties.⊔-comm a b)) (Data.Nat.Properties.⊔-assoc b a c))

-- ★ one name raised
bnd-put : ∀ m n w es → bnd m (put n w es) ≡ on (m ≡ᵇ n) w ⊔ bnd m es
bnd-put m n w []             = refl
bnd-put m n w ((l , v) ∷ es) = go (l ≡ᵇ n) refl
  where
    go : ∀ b → (l ≡ᵇ n) ≡ b → bnd m (if b then (l , v ⊔ w) ∷ es else (l , v) ∷ put n w es) ≡ on (m ≡ᵇ n) w ⊔ (on (m ≡ᵇ l) v ⊔ bnd m es)
    go true  e = trans (cong (_⊔ bnd m es) (on-⊔ (m ≡ᵇ l) v w))
                   (trans (Data.Nat.Properties.⊔-assoc (on (m ≡ᵇ l) w) (on (m ≡ᵇ l) v) (bnd m es))
                          (cong (λ z → on (m ≡ᵇ z) w ⊔ (on (m ≡ᵇ l) v ⊔ bnd m es)) (eqb l n e)))
    go false e = trans (cong (on (m ≡ᵇ l) v ⊔_) (bnd-put m n w es)) (swap (on (m ≡ᵇ l) v) (on (m ≡ᵇ n) w) (bnd m es))

-- ★ the names of a list raised
bnd-raise : ∀ m w ns es → bnd m (raise w ns es) ≡ on (memN m ns) w ⊔ bnd m es
bnd-raise m w []       es = refl
bnd-raise m w (n ∷ ns) es =
  trans (bnd-put m n w (raise w ns es))
    (trans (cong (on (m ≡ᵇ n) w ⊔_) (bnd-raise m w ns es))
      (trans (sym (Data.Nat.Properties.⊔-assoc (on (m ≡ᵇ n) w) (on (memN m ns) w) (bnd m es)))
             (cong (_⊔ bnd m es) (sym (on-∨ (m ≡ᵇ n) (memN m ns) w)))))

-- ★ two records joined
bnd-both : ∀ m es cr → bnd m (both es cr) ≡ bnd m es ⊔ bnd m cr
bnd-both m []             cr = refl
bnd-both m ((n , w) ∷ es) cr =
  trans (bnd-put m n w (both es cr))
    (trans (cong (on (m ≡ᵇ n) w ⊔_) (bnd-both m es cr)) (sym (Data.Nat.Properties.⊔-assoc (on (m ≡ᵇ n) w) (bnd m es) (bnd m cr))))

module _ (Q : Writes) (LI P : ℕ → List ℕ) where
  open Walk Q LI P using (walkQ)

  -- ★ an instruction that writes `w` registers, before a code
  bnd-walk : ∀ m w i c → bnd m (proj₂ (proj₂ (walkQ w (i ⨾ c))))
                       ≡ on (memN m (minusN (proj₁ (walkQ (Q (just i) c) c)) (defI i))) w ⊔ bnd m (proj₂ (proj₂ (walkQ (Q (just i) c) c)))
  bnd-walk m w i c = go (w ≡ᵇ 0) refl
    where
      out = minusN (proj₁ (walkQ (Q (just i) c) c)) (defI i)
      cr  = proj₂ (proj₂ (walkQ (Q (just i) c) c))
      go : ∀ b → (w ≡ᵇ 0) ≡ b → bnd m (if b then cr else raise w out cr) ≡ on (memN m out) w ⊔ bnd m cr
      go true  e = sym (cong (_⊔ bnd m cr) (trans (cong (on (memN m out)) (eqb w 0 e)) (on-0 (memN m out))))
      go false e = bnd-raise m w out cr

------------------------------------------------------------------------
-- The check over a record is the check over the names' bounds
------------------------------------------------------------------------

module Holds (k : ℕ) (col : ℕ → ℕ) where
  ok : ℕ × ℕ → Bool
  ok e = (proj₂ e ⊓ k) ≤ᵇ col (proj₁ e)

  private
    tb : ∀ {b} → T b → b ≡ true
    tb {true} _ = refl

    le : ∀ {a b} → (a ≤ᵇ b) ≡ true → a ≤ b
    le {a} {b} e = Data.Nat.Properties.≤ᵇ⇒≤ a b (subst T (sym e) tt)

    ∧-l : ∀ {a b} → a ∧ b ≡ true → a ≡ true
    ∧-l {true} _ = refl
    ∧-r : ∀ {a b} → a ∧ b ≡ true → b ≡ true
    ∧-r {true} e = e

    ⊓-⊔ : ∀ {a b c} → a ⊓ k ≤ c → b ⊓ k ≤ c → (a ⊔ b) ⊓ k ≤ c
    ⊓-⊔ {a} {b} {c} p q = subst (_≤ c) (sym (Data.Nat.Properties.⊓-distribʳ-⊔ k a b)) (Data.Nat.Properties.⊔-lub p q)

  -- ★ from the record to each name
  held : ∀ es → all ok es ≡ true → ∀ n → bnd n es ⊓ k ≤ col n
  held []             a n = Data.Nat.z≤n
  held ((m , v) ∷ es) a n = ⊓-⊔ {on (n ≡ᵇ m) v} (go (n ≡ᵇ m) refl) (held es (∧-r {ok (m , v)} a) n)
    where
      go : ∀ b → (n ≡ᵇ m) ≡ b → on b v ⊓ k ≤ col n
      go true  e = subst (λ z → v ⊓ k ≤ col z) (sym (eqb n m e)) (le (∧-l {ok (m , v)} a))
      go false e = Data.Nat.z≤n

  -- ★ and back
  holds : ∀ es → (∀ n → bnd n es ⊓ k ≤ col n) → all ok es ≡ true
  holds []             h = refl
  holds ((m , v) ∷ es) h = and (tb (Data.Nat.Properties.≤⇒≤ᵇ (Data.Nat.Properties.≤-trans (Data.Nat.Properties.⊓-monoˡ-≤ k here) (h m))))
                               (holds es (λ n → Data.Nat.Properties.≤-trans (Data.Nat.Properties.⊓-monoˡ-≤ k (Data.Nat.Properties.m≤n⊔m (on (n ≡ᵇ m) v) (bnd n es))) (h n)))
    where
      and : ∀ {a b} → a ≡ true → b ≡ true → a ∧ b ≡ true
      and refl refl = refl
      rr : ∀ a → (a ≡ᵇ a) ≡ true
      rr zero    = refl
      rr (suc a) = rr a
      here : v ≤ bnd m ((m , v) ∷ es)
      here = subst (λ b → v ≤ on b v ⊔ bnd m es) (sym (rr m)) (Data.Nat.Properties.m≤m⊔n v (bnd m es))
