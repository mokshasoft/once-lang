-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.CoreOpt.KnownSelect — plan 0.159 bool L1: ★ A CASE WHOSE ARMS ARE CONSTANT
-- TAGS IS ITS TEST (the coproduct's η), OR ITS NEGATION (its braiding).
--
-- On `Bool = One ⊕ One`, after the distributive law (the bridge's `case` of a test, its context paired
-- with it), arms that only drop their context and inject:
--
--   [inl ∘ k₁ , inr ∘ k₂] ∘ dist ∘ r  =  λ ∘ (drop ⊗ id) ∘ r                   (η: the test itself)
--   [inr ∘ k₁ , inl ∘ k₂] ∘ dist ∘ r  =  [inr , inl] ∘ λ ∘ (drop ⊗ id) ∘ r     (σ: the test negated)
--   [inj ∘ k₁ , inj ∘ k₂] ∘ dist ∘ r  =  inj ∘ drop ∘ r                       (one constant)
--
-- `k₁`, `k₂` are structural (no op, no loop, no copy: `Structural.Pure`), and the context `X` is flat (`flatL`), so
-- each is the one map `X ⊗ One → One` and its drop has no event. The result has no branch: σ's braiding
-- `[inr , inl]` (`Core.BoolSwap`) is a tag flipped, one step in the image (`vz`, `out-z`), so a closure
-- whose body this was is entered in place (`CoreOpt.KnownClosure`'s `branchFree`). No op is added
-- (`CoreOpt.OpsKept` as it is).
--
-- The law is `CoreOpt.KnownSelectLaws`.
--
-- (Tried first for σ: negating the comparison, `eq` ↦ `ne`. It calls an op the term did not, and the
-- image's arith blocks are those of the core BEFORE CoreOpt (`Compile.ImageAndFile.blocksAt`, sound by
-- OpsKept): the `ne` block was missing at the link.)
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.CoreOpt.KnownSelect (fmt : TargetNum) where

open import Data.Bool using (Bool; true; false)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.CoreOpt.Rewrite fmt using (m1; m2)
open import Once.LinCore.CoreOpt.Structural fmt using (Pure; pure?)
open import Once.LinCore.CoreOpt.KnownClosure fmt using (flatL)
open import Once.LinCore.Core.BoolSwap fmt using (bswap; isBool)

------------------------------------------------------------------------
-- 1. The arms
------------------------------------------------------------------------

-- an arm that injects after event-free structure (`CoreOpt.Structural.Pure`): its side (`true` = right)
data Inj {Γ : Cx} : ∀ {E A B} → Bool → Tm Γ E A B → Set where
  in-l : ∀ {E A B} → Inj false (linl {A = A} {B} {E = E})
  in-r : ∀ {E A B} → Inj true (linr {A = A} {B} {E = E})
  in-∘ : ∀ {E A B C b} {f : Tm Γ E B C} {g : Tm Γ E A B} → Inj b f → Pure g → Inj b (f ∘l g)
  in-b : ∀ {E A B b} {f : Tm Γ One A B} → Inj b f → Inj b (blift {E = E} f)

InjT : ∀ {Γ E A B} → Tm Γ E A B → Set
InjT t = Σ Bool (λ b → Inj b t)

injOf : ∀ {Γ E A B} (t : Tm Γ E A B) → Maybe (InjT t)
injOf linl      = just (false , in-l)
injOf linr      = just (true , in-r)
injOf (f ∘l g)  = m2 (λ (b , i) p → b , in-∘ i p) (injOf f) (pure? g)
injOf (blift t) = m1 (λ (b , i) → b , in-b i) (injOf t)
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

-- the select of two constant tags, over its test
selT : ∀ {Γ E S X} → Bool → Bool → Tm Γ E S (X ⊗t (One ⊕t One)) → Tm Γ E S (One ⊕t One)
selT false true  r = lul ∘l ((drop ⊗l lid) ∘l r)
selT true  false r = bswap ∘l (lul ∘l ((drop ⊗l lid) ∘l r))
selT false false r = linl ∘l (drop ∘l r)
selT true  true  r = linr ∘l (drop ∘l r)

selS : ∀ {Γ E S X} {f g : Tm Γ E (X ⊗t One) (One ⊕t One)} → Maybe (InjT f) → Maybe (InjT g) → Tm Γ E S (X ⊗t (One ⊕t One))
     → Maybe (Tm Γ E S (One ⊕t One))
selS (just (a , _)) (just (b , _)) r = just (selT a b r)
selS (just _)       nothing        r = nothing
selS nothing        m              r = nothing

selR : ∀ {Γ E S X C} → Bool → Tm Γ E (X ⊗t One) C → Tm Γ E (X ⊗t One) C → Tm Γ E S (X ⊗t (One ⊕t One))
     → Maybe (C ≡ (One ⊕t One)) → Maybe (Tm Γ E S C)
selR true  f g r (just refl) = selS (injOf f) (injOf g) r
selR true  f g r nothing     = nothing
selR false f g r m           = nothing

pickT : ∀ {Γ E S C} → Maybe (Tm Γ E S C) → Tm Γ E S C → Tm Γ E S C
pickT (just t) u = t
pickT nothing  u = u

-- ★ `[f , g] ∘ q`, where it is a select, its test
selC : ∀ {Γ E S A B C} (f : Tm Γ E A C) (g : Tm Γ E B C) (q : Tm Γ E S (A ⊕t B)) → SelV q → Tm Γ E S C
selC {C = C} f g _ (sv {X} r) = pickT (selR (flatL X) f g r (isBool C)) (lcase f g ∘l (ldist ∘l r))
selC f g q nsv                = lcase f g ∘l q
