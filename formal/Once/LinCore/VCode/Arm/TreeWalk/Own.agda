-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWalk.Own — plan 0.159, the other tree walks W6: ★ A NODE'S OWN TERM AT THE FIELDS IT READS.
-- The walk's code loads, before a term, only the fields the term reads (`Lowering.readsF`); a term of the node's own
-- words (`CoreOpt.Recognise.Tree.own`: variables, literals, pairs, pure ops) stands for its value at those fields'
-- symbols alone (`keepS`): `mt-keep`. So `Arm.Recursion.Expr.xrun` runs it where only those fields are in registers.
------------------------------------------------------------------------

open import Data.Nat.Base using (ℕ; _≡ᵇ_; _<ᵇ_)
import Data.Nat
open import Data.Bool.Base using (Bool; true; false; _∧_; _∨_; not; if_then_else_)
open import Data.Bool.ListAction using (any)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.VCode.Arm.TreeWalk.Own (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (LTy)
open import Once.LinCore.CoreOpt.Normalise fmt using (pureSig; SV; sv-var; sv-lit; sv-unit; sv-pair; sv-op; sv-inl; sv-inr; sv-hidden; sv-lam1; sv-lamω; sv-lamωᶜ; sv-ct; sv-in; sv-cond; sv-app)
open import Once.LinCore.CoreOpt.NormaliseSound fmt ans bw using (Mt; m-var; m-lit; m-unit; m-pair; m-op)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (has; own)
open import Once.LinCore.Core.Values fmt bw using (MV)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Syms; σS)

private
  ∧-l : ∀ a {b} → a ∧ b ≡ true → a ≡ true
  ∧-l true  e = refl
  ∧-l false ()

  ∧-r : ∀ a {b} → a ∧ b ≡ true → b ≡ true
  ∧-r true  e = e
  ∧-r false ()

-- the fields a term reads, as `Lowering.readsF` collects them (its definition, restated over `has`)
readsT : SV → List ℕ → List ℕ
readsT (sv-var i)    r = if any (i ≡ᵇ_) r then r else r ++ i ∷ []
readsT (sv-pair a b) r = readsT b (readsT a r)
readsT (sv-op s a)   r = readsT a r
{-# CATCHALL #-}
readsT v             r = r

-- the symbols of the fields `R`
keepS : List ℕ → Syms → Syms
keepS R []       = []
keepS R (q ∷ qs) = if has R (proj₁ q) then q ∷ keepS R qs else keepS R qs

keep-in : ∀ R {q} ss → q ∈ ss → has R (proj₁ q) ≡ true → q ∈ keepS R ss
keep-in R (q′ ∷ qs) (here refl) h = subst (λ b → _ ∈ (if b then q′ ∷ keepS R qs else keepS R qs)) (sym h) (here refl)
keep-in R {q} (q′ ∷ qs) (there m) h = by (has R (proj₁ q′))
  where
    by : ∀ b → q ∈ (if b then q′ ∷ keepS R qs else keepS R qs)
    by true  = there (keep-in R qs m h)
    by false = keep-in R qs m h

keep-out : ∀ R {q} ss → q ∈ keepS R ss → (q ∈ ss) × (has R (proj₁ q) ≡ true)
keep-out R {q} (q′ ∷ qs) m = by (has R (proj₁ q′)) refl m
  where
    by : ∀ b → has R (proj₁ q′) ≡ b → q ∈ (if b then q′ ∷ keepS R qs else keepS R qs) → (q ∈ q′ ∷ qs) × (has R (proj₁ q) ≡ true)
    by true  h (here refl) = here refl , h
    by true  h (there m′)  = let (a , b) = keep-out R qs m′ in there a , b
    by false h m′          = let (a , b) = keep-out R qs m′ in there a , b

-- a field read stays read
has-++ˡ : ∀ xs ys k → has xs k ≡ true → has (xs ++ ys) k ≡ true
has-++ˡ (x ∷ xs) ys k h = by (k ≡ᵇ x) h
  where
    by : ∀ b → b ∨ any (k ≡ᵇ_) xs ≡ true → b ∨ any (k ≡ᵇ_) (xs ++ ys) ≡ true
    by true  _ = refl
    by false h′ = has-++ˡ xs ys k h′

has-last : ∀ xs k → has (xs ++ k ∷ []) k ≡ true
has-last []       k = cong (_∨ false) (eqb-refl k)
  where
    eqb-refl : ∀ n → (n ≡ᵇ n) ≡ true
    eqb-refl ℕ.zero    = refl
    eqb-refl (ℕ.suc n) = eqb-refl n
has-last (x ∷ xs) k = by (k ≡ᵇ x)
  where
    by : ∀ b → b ∨ any (k ≡ᵇ_) (xs ++ k ∷ []) ≡ true
    by true  = refl
    by false = has-last xs k

reads-mono : ∀ e r k → has r k ≡ true → has (readsT e r) k ≡ true
reads-mono (sv-var i) r k h = by (any (i ≡ᵇ_) r)
  where
    by : ∀ b → has (if b then r else r ++ i ∷ []) k ≡ true
    by true  = h
    by false = has-++ˡ r (i ∷ []) k h
reads-mono (sv-pair a b) r k h = reads-mono b (readsT a r) k (reads-mono a r k h)
reads-mono (sv-op s a) r k h = reads-mono a r k h
reads-mono sv-unit r k h = h
reads-mono (sv-lit _) r k h = h
reads-mono (sv-inl _) r k h = h
reads-mono (sv-inr _) r k h = h
reads-mono sv-hidden r k h = h
reads-mono (sv-lam1 _ _ _) r k h = h
reads-mono (sv-lamω _ _ _) r k h = h
reads-mono (sv-lamωᶜ _ _ _) r k h = h
reads-mono (sv-ct _) r k h = h
reads-mono (sv-in _) r k h = h
reads-mono (sv-cond _ _ _) r k h = h
reads-mono (sv-app _ _) r k h = h

-- a variable read is read
reads-self : ∀ i r → has (readsT (sv-var i) r) i ≡ true
reads-self i r = by (any (i ≡ᵇ_) r) refl
  where
    by : ∀ b → any (i ≡ᵇ_) r ≡ b → has (if b then r else r ++ i ∷ []) i ≡ true
    by true  q = q
    by false q = has-last r i

-- ★★ an own term stands for its value at the symbols of the fields it reads
mt-keep : ∀ {ks n R ss} e r → (∀ k → has (readsT e r) k ≡ true → has R k ≡ true) → own ks n e ≡ true
        → ∀ {A v} → Mt (σS ss) e A v → Mt (σS (keepS R ss)) e A v
mt-keep {R = R} {ss} (sv-var i) r hR o (m-var (n₀ , bh , mem , at)) = m-var (n₀ , bh , keep-in R ss mem (hR i (reads-self i r)) , at)
mt-keep (sv-lit _) r hR o m-lit = m-lit
mt-keep sv-unit r hR o m-unit = m-unit
mt-keep {ks} {n} (sv-pair a b) r hR o (m-pair ma mb) =
  m-pair (mt-keep a r (λ k h → hR k (reads-mono b (readsT a r) k h)) (∧-l (own ks n a) o) ma)
         (mt-keep b (readsT a r) hR (∧-r (own ks n a) o) mb)
mt-keep {ks} {n} (sv-op s a) r hR o (m-op eB mx ey q) =
  m-op eB (mt-keep a r hR (∧-r (pureSig s) o) mx) ey q

-- a field read is in the list
has-∈ : ∀ R k → has R k ≡ true → k ∈ R
has-∈ (x ∷ xs) k h = by (k ≡ᵇ x) refl h
  where
    by : ∀ b → (k ≡ᵇ x) ≡ b → b ∨ any (k ≡ᵇ_) xs ≡ true → k ∈ x ∷ xs
    by true  q _  = here (Data.Nat.Properties.≡ᵇ⇒≡ k x (subst Data.Bool.Base.T (sym q) _))
      where import Data.Nat.Properties
    by false q h′ = there (has-∈ xs k h′)

private
  has-++ : ∀ xs ys k → has (xs ++ ys) k ≡ true → (has xs k ≡ true) ⊎ (has ys k ≡ true)
  has-++ []       ys k h = inj₂ h
  has-++ (x ∷ xs) ys k h = by (k ≡ᵇ x) h
    where
      by : ∀ b → b ∨ any (k ≡ᵇ_) (xs ++ ys) ≡ true → (b ∨ any (k ≡ᵇ_) xs ≡ true) ⊎ (has ys k ≡ true)
      by true  _  = inj₁ refl
      by false h′ = has-++ xs ys k h′

  has-1 : ∀ i k → has (i ∷ []) k ≡ true → k ≡ i
  has-1 i k h = by (k ≡ᵇ i) refl h
    where
      by : ∀ b → (k ≡ᵇ i) ≡ b → b ∨ false ≡ true → k ≡ i
      by true  q _ = Data.Nat.Properties.≡ᵇ⇒≡ k i (subst Data.Bool.Base.T (sym q) _)
        where import Data.Nat.Properties
      by false q ()

-- ★ what an own term reads is a field of the node's own: below `n`, not a child
reads-own : ∀ {ks n} e r k → own ks n e ≡ true → has (readsT e r) k ≡ true → (has r k ≡ true) ⊎ ((k <ᵇ n) ∧ not (has ks k) ≡ true)
reads-own {ks} {n} (sv-var i) r k o h = by (any (i ≡ᵇ_) r) h
  where
    by : ∀ b → has (if b then r else r ++ i ∷ []) k ≡ true → (has r k ≡ true) ⊎ ((k <ᵇ n) ∧ not (has ks k) ≡ true)
    by true  h′ = inj₁ h′
    by false h′ = sp (has-++ r (i ∷ []) k h′)
      where
        sp : (has r k ≡ true) ⊎ (has (i ∷ []) k ≡ true) → (has r k ≡ true) ⊎ ((k <ᵇ n) ∧ not (has ks k) ≡ true)
        sp (inj₁ q) = inj₁ q
        sp (inj₂ q) = inj₂ (subst (λ z → (z <ᵇ n) ∧ not (has ks z) ≡ true) (sym (has-1 i k q)) o)
reads-own {ks} {n} (sv-pair a b) r k o h = sp (reads-own b (readsT a r) k (∧-r (own ks n a) o) h)
  where
    sp : (has (readsT a r) k ≡ true) ⊎ ((k <ᵇ n) ∧ not (has ks k) ≡ true) → (has r k ≡ true) ⊎ ((k <ᵇ n) ∧ not (has ks k) ≡ true)
    sp (inj₁ q) = reads-own a r k (∧-l (own ks n a) o) q
    sp (inj₂ q) = inj₂ q
reads-own (sv-op s a) r k o h = reads-own a r k (∧-r (pureSig s) o) h
reads-own (sv-lit _) r k o h = inj₁ h
reads-own sv-unit r k o h = inj₁ h

-- and back: a field in the list is read
in-has : ∀ {R : List ℕ} {k} → k ∈ R → has R k ≡ true
in-has {y ∷ ys} {k} (here refl) = cong (_∨ any (k ≡ᵇ_) ys) (self k)
  where
    self : ∀ k′ → (k′ ≡ᵇ k′) ≡ true
    self Data.Nat.zero    = refl
    self (Data.Nat.suc k′) = self k′
in-has {y ∷ ys} {k} (there m′) = by (k ≡ᵇ y)
  where
    by : ∀ b → b ∨ any (k ≡ᵇ_) ys ≡ true
    by true  = refl
    by false = in-has m′
