-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Denotation.ScopeRefs — a surface term's references IN A SCOPE (plan
-- 0.122 §5.6: the checker proves its term's), moved out of
-- `Denotation.SurfaceRefs` word for word (plan 0.159 T4b): `Refs` is the
-- back end's too, the type checker's scopes are the front end's (D419).
--
-- `InScope ctx e`: each reference in `e` is one the scope declares — a
-- declaration of its signature at its type, an import at its type, a
-- telescope definition at a kinded instance of its schema.
------------------------------------------------------------------------

module Once.Denotation.ScopeRefs where

open import Data.Product using (_×_; Σ)
open import Data.Maybe.Base using (just)
open import Data.String.Base using (String)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
open import Once.Spec.Name using (CanonicalName)
open import Once.Name using (showCanonical; WordName)
open import Once.Spec.Type using (Ty; Type; KCtx)
open import Once.Spec.Surface.Type using (PolyType)
import Once.Spec.Surface.Syntax
open import Once.Type.Core using (wk₀)
open import Once.Type.Instance using (KindedInstance)
open import Once.TypeCheck.Scope using (NamedCtx; Imports; PolyCtx; lookupImport; lookupPolyPrefix)
open import Once.Spec.Context using (Ctx; Usage)
open import Once.Surface.Syntax using (Expr)
open import Once.Denotation.SurfaceRefs using (Refs)

------------------------------------------------------------------------
-- In a scope
------------------------------------------------------------------------

-- A declaration of the scope's signature, at its type, named by a word name
-- (D329: the checker's generator guard; a rendering names a word name alone).
FFIRef : Imports → CanonicalName → Type → Set
FFIRef sg c A = (lookupImport sg (showCanonical c) ≡ just A) × WordName c

-- An import, at its type.
ImpRef : ∀ {m} → Imports → String → Ty m → Set
ImpRef imps x A = Σ Type (λ T → (lookupImport imps x ≡ just T) × (A ≡ wk₀ T))

-- A telescope definition, at a kinded instance of its schema.
PolyRef : ∀ {m} → PolyCtx → KCtx m → String → Ty m → Set
PolyRef polys Δ x A = Σ (PolyType × Once.Spec.Surface.Syntax.Expr × PolyCtx) (λ r → (lookupPolyPrefix polys x ≡ just r) × KindedInstance Δ (Data.Product.proj₁ r) A)
  where import Data.Product

InScope : ∀ {m} → (ctx : NamedCtx m) → ∀ {n} {Γ : Ctx m n} {Ψ : Usage n} {A : Ty m} → Expr Γ Ψ A → Set
InScope ctx = Refs (FFIRef (NamedCtx.sig ctx)) (ImpRef (NamedCtx.imports ctx)) (PolyRef (NamedCtx.polys ctx) (NamedCtx.kinds ctx))
