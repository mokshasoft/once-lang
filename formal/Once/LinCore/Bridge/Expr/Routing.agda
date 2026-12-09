-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.Bridge.Expr.Routing (was `Route`, T4b) — plan 0.159 S1 step 5 (D521, D519): ★ the bridge's
-- plumbing as ROUTING WORDS.
--
-- The bridge moves its context with identities, swaps, associations, units,
-- `dup` and `drop`, under tensor and composition: no op, no closure, no cell
-- built. A word `Rw d A B` is such a term, written once; `d` says whether it may
-- copy (only `rdup` needs `true`, every other letter is at either). What each
-- property of the plumbing needs is read off the word by one induction:
--   * `⟦ r ⟧ʳ`      the core term (any lent environment);
--   * `k-rt r`      it is a block;
--   * `⟦ r ⟧ᵛ`      its value (by projections, so that a word over a variable
--                   reduces as the plumbing's own value functions did);
--   * `cpC r`       it copies cells (a `dup` at a type with cells);
--   * `cf-rt r`     without such a copy it is copy-free (`Linearity.CopyFree.CF`), and
--   * `cf-mv r`     a MOVE (`d = false`: no `dup` at all) is copy-free outright.
-- `Bridge.Program.OpsDeclared.ok-rt` (no op) and `Bridge.Expr.Meaning.rt-pure` (it returns its value) are
-- the two more, where `OK` and the monad live.
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.Bridge.Expr.Routing (fmt : TargetNum) where

open import Data.Bool using (Bool; true; false; _∨_; not; T)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Unit using (⊤; tt)

open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.Linearity.CopyFree fmt using (CF; cells; NC; not-∨ˡ; not-∨ʳ)

infixr 9 _∘r_
infixr 7 _⊗r_

-- ★ a routing word; `d`: it may copy
data Rw (d : Bool) : LTy → LTy → Set where
  rid     : ∀ {A} → Rw d A A
  _∘r_    : ∀ {A B C} → Rw d B C → Rw d A B → Rw d A C
  _⊗r_    : ∀ {A B C D} → Rw d A B → Rw d C D → Rw d (A ⊗t C) (B ⊗t D)
  rρ      : ∀ {A} → Rw d (A ⊗t One) A
  rρ⁻     : ∀ {A} → Rw d A (A ⊗t One)
  rul     : ∀ {A} → Rw d (One ⊗t A) A
  rul⁻    : ∀ {A} → Rw d A (One ⊗t A)
  rassoc  : ∀ {A B C} → Rw d ((A ⊗t B) ⊗t C) (A ⊗t (B ⊗t C))
  rassoc⁻ : ∀ {A B C} → Rw d (A ⊗t (B ⊗t C)) ((A ⊗t B) ⊗t C)
  rswap   : ∀ {A B} → Rw d (A ⊗t B) (B ⊗t A)
  rdrop   : ∀ {A} → Rw d A One
  rdup    : ∀ {A} → T d → Rw d A (A ⊗t A)

-- a move: no copy
Mv : LTy → LTy → Set
Mv = Rw false

-- the core term
⟦_⟧ʳ : ∀ {d L E A B} → Rw d A B → Tm L E A B
⟦ rid ⟧ʳ     = lid
⟦ f ∘r g ⟧ʳ  = ⟦ f ⟧ʳ ∘l ⟦ g ⟧ʳ
⟦ f ⊗r g ⟧ʳ  = ⟦ f ⟧ʳ ⊗l ⟦ g ⟧ʳ
⟦ rρ ⟧ʳ      = ρl
⟦ rρ⁻ ⟧ʳ     = ρl⁻
⟦ rul ⟧ʳ     = lul
⟦ rul⁻ ⟧ʳ    = lul⁻
⟦ rassoc ⟧ʳ  = lassoc
⟦ rassoc⁻ ⟧ʳ = lassoc⁻
⟦ rswap ⟧ʳ   = lswap
⟦ rdrop ⟧ʳ   = drop
⟦ rdup _ ⟧ʳ  = dup

-- it is a block
k-rt : ∀ {d L E A B} (r : Rw d A B) → Blk {L} {E} ⟦ r ⟧ʳ
k-rt rid      = k-id
k-rt (f ∘r g) = k-∘ (k-rt f) (k-rt g)
k-rt (f ⊗r g) = k-⊗ (k-rt f) (k-rt g)
k-rt rρ       = k-ρ
k-rt rρ⁻      = k-ρ⁻
k-rt rul      = k-lul
k-rt rul⁻     = k-lul⁻
k-rt rassoc   = k-assoc
k-rt rassoc⁻  = k-assoc⁻
k-rt rswap    = k-swap
k-rt rdrop    = k-drop
k-rt (rdup _) = k-dup

-- its value
⟦_⟧ᵛ : ∀ {d A B} → Rw d A B → ⟦ A ⟧ → ⟦ B ⟧
⟦ rid ⟧ᵛ     x = x
⟦ f ∘r g ⟧ᵛ  x = ⟦ f ⟧ᵛ (⟦ g ⟧ᵛ x)
⟦ f ⊗r g ⟧ᵛ  x = ⟦ f ⟧ᵛ (proj₁ x) , ⟦ g ⟧ᵛ (proj₂ x)
⟦ rρ ⟧ᵛ      x = proj₁ x
⟦ rρ⁻ ⟧ᵛ     x = x , tt
⟦ rul ⟧ᵛ     x = proj₂ x
⟦ rul⁻ ⟧ᵛ    x = tt , x
⟦ rassoc ⟧ᵛ  x = proj₁ (proj₁ x) , (proj₂ (proj₁ x) , proj₂ x)
⟦ rassoc⁻ ⟧ᵛ x = (proj₁ x , proj₁ (proj₂ x)) , proj₂ (proj₂ x)
⟦ rswap ⟧ᵛ   x = proj₂ x , proj₁ x
⟦ rdrop ⟧ᵛ   x = tt
⟦ rdup _ ⟧ᵛ  x = x , x

-- ★ it copies cells: a `dup` at a type that owns them
cpC : ∀ {d A B} → Rw d A B → Bool
cpC (f ∘r g)           = cpC f ∨ cpC g
cpC (f ⊗r g)           = cpC f ∨ cpC g
cpC (rdup {A = A} _)   = cells A
{-# CATCHALL #-}
cpC _                  = false

module _ (lc : LTy → Bool) where

  -- ★ without such a copy it is copy-free
  cf-rt : ∀ {d L E A B} (r : Rw d A B) → T (not (cpC r)) → CF lc {L} {E} ⟦ r ⟧ʳ
  cf-rt rid      t = tt
  cf-rt (f ∘r g) t = cf-rt f (not-∨ˡ {cpC f} {cpC g} t) , cf-rt g (not-∨ʳ {cpC f} {cpC g} t)
  cf-rt (f ⊗r g) t = cf-rt f (not-∨ˡ {cpC f} {cpC g} t) , cf-rt g (not-∨ʳ {cpC f} {cpC g} t)
  cf-rt rρ       t = tt
  cf-rt rρ⁻      t = tt
  cf-rt rul      t = tt
  cf-rt rul⁻     t = tt
  cf-rt rassoc   t = tt
  cf-rt rassoc⁻  t = tt
  cf-rt rswap    t = tt
  cf-rt rdrop    t = tt
  cf-rt (rdup _) t = t

  -- ★ a move is copy-free
  cf-mv : ∀ {L E A B} (r : Mv A B) → CF lc {L} {E} ⟦ r ⟧ʳ
  cf-mv rid      = tt
  cf-mv (f ∘r g) = cf-mv f , cf-mv g
  cf-mv (f ⊗r g) = cf-mv f , cf-mv g
  cf-mv rρ       = tt
  cf-mv rρ⁻      = tt
  cf-mv rul      = tt
  cf-mv rul⁻     = tt
  cf-mv rassoc   = tt
  cf-mv rassoc⁻  = tt
  cf-mv rswap    = tt
  cf-mv rdrop    = tt
  cf-mv (rdup ())
