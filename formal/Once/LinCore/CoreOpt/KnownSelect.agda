-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.CoreOpt.KnownSelect — plan 0.159 bool L1, PROTOTYPE (unproved): A CASE WHOSE ARMS ARE
-- CONSTANT TAGS IS ITS TEST (the coproduct's η), OR ITS NEGATION (its braiding).
--
-- On `Bool = One ⊕ One`, after the distributive law (the bridge's `case` of a test, its context paired
-- with it), arms that only drop their context and inject:
--
--   [inl ∘ k₁ , inr ∘ k₂] ∘ dist ∘ r  =  λ ∘ (drop ⊗ id) ∘ r                   (η: the test itself)
--   [inr ∘ k₁ , inl ∘ k₂] ∘ dist ∘ r  =  [inr , inl] ∘ λ ∘ (drop ⊗ id) ∘ r     (σ: the test negated)
--   [inj ∘ k₁ , inj ∘ k₂] ∘ dist ∘ r  =  inj ∘ drop ∘ r                       (one constant)
--
-- `k₁`, `k₂` are structural (no op, no loop, no copy: `pureK`), and the context `X` is flat (`flatL`), so
-- each is the one map `X ⊗ One → One` and its drop has no event. The result has no branch: σ's braiding
-- `[inr , inl]` (`Core.BoolSwap`) is a tag flipped, one step in the image (`vz`, `out-z`), so a closure
-- whose body this was is entered in place (`CoreOpt.KnownClosure`'s `branchFree`). No op is added
-- (`CoreOpt.OpsKept` as it is).
--
-- (Tried first for σ: negating the comparison, `eq` ↦ `ne`. It calls an op the term did not, and the
-- image's arith blocks are those of the core BEFORE CoreOpt (`Compile.ImageAndFile.blocksAt`, sound by
-- OpsKept): the `ne` block was missing at the link.)
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.CoreOpt.KnownSelect (fmt : TargetNum) where

open import Data.Bool using (Bool; true; false; _∧_; if_then_else_)
open import Data.Maybe using (Maybe; just; nothing)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.CoreOpt.KnownClosure fmt using (flatL)
open import Once.LinCore.Core.BoolSwap fmt using (bswap; isBool)

------------------------------------------------------------------------
-- 1. The arms
------------------------------------------------------------------------

-- structural: no op, loop, closure or copy
pureK : ∀ {Γ E A B} → Tm Γ E A B → Bool
pureK lid        = true
pureK (f ∘l g)   = pureK f ∧ pureK g
pureK (f ⊗l g)   = pureK f ∧ pureK g
pureK ρl         = true
pureK ρl⁻        = true
pureK lul        = true
pureK lul⁻       = true
pureK lassoc     = true
pureK lassoc⁻    = true
pureK lswap      = true
pureK drop       = true
pureK linl       = true
pureK linr       = true
pureK (lconst v) = true
pureK (blift t)  = pureK t
pureK (bfst t)   = pureK t
pureK (bsnd t)   = pureK t
{-# CATCHALL #-}
pureK t          = false

-- an arm that injects after structure: its side (`true` = right)
injOf : ∀ {Γ E A B} → Tm Γ E A B → Maybe Bool
injOf linl      = just false
injOf linr      = just true
injOf (f ∘l g)  = if pureK g then injOf f else nothing
injOf (blift t) = injOf t
{-# CATCHALL #-}
injOf t         = nothing

------------------------------------------------------------------------
-- 2. ★ The rule
------------------------------------------------------------------------

-- `dist ∘ r` on a test (a view)
data SelV {Γ : Cx} {E : LTy} {S : LTy} : ∀ {T} → Tm Γ E S T → Set where
  sv  : ∀ {X} (r : Tm Γ E S (X ⊗t (One ⊕t One))) → SelV (ldist {X = X} {One} {One} ∘l r)
  nsv : ∀ {T} {t : Tm Γ E S T} → SelV t

selV : ∀ {Γ E S T} (t : Tm Γ E S T) → SelV t
selV (ldist {A = One} {One} ∘l r) = sv r
{-# CATCHALL #-}
selV t                            = nsv

selS : ∀ {Γ E S X} → Maybe Bool → Maybe Bool → Tm Γ E S (X ⊗t (One ⊕t One)) → Maybe (Tm Γ E S (One ⊕t One))
selS (just false) (just true)  r = just (lul ∘l ((drop ⊗l lid) ∘l r))
selS (just true)  (just false) r = just (bswap ∘l (lul ∘l ((drop ⊗l lid) ∘l r)))
selS (just false) (just false) r = just (linl ∘l (drop ∘l r))
selS (just true)  (just true)  r = just (linr ∘l (drop ∘l r))
{-# CATCHALL #-}
selS a b r = nothing

selR : ∀ {Γ E S X C} → Bool → Tm Γ E (X ⊗t One) C → Tm Γ E (X ⊗t One) C → Tm Γ E S (X ⊗t (One ⊕t One))
     → Maybe (C ≡ (One ⊕t One)) → Maybe (Tm Γ E S C)
selR true  f g r (just refl) = selS (injOf f) (injOf g) r
{-# CATCHALL #-}
selR fl    f g r m           = nothing

pickT : ∀ {Γ E S C} → Maybe (Tm Γ E S C) → Tm Γ E S C → Tm Γ E S C
pickT (just t) u = t
pickT nothing  u = u

-- ★ `[f , g] ∘ q`, where it is a select, its test
selC : ∀ {Γ E S A B C} (f : Tm Γ E A C) (g : Tm Γ E B C) (q : Tm Γ E S (A ⊕t B)) → SelV q → Tm Γ E S C
selC {C = C} f g _ (sv {X} r) = pickT (selR (flatL X) f g r (isBool C)) (lcase f g ∘l (ldist ∘l r))
selC f g q nsv                = lcase f g ∘l q
