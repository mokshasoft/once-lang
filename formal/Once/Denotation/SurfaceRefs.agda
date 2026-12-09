-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Denotation.SurfaceRefs — the references of a surface term (plan
-- 0.103 6a‴; plan 0.122 §5.6: the checker proves its term's).
--
-- `Refs Ps Pc Pp e`: every FFI reference, call and spliced telescope
-- reference in `e` satisfies its predicate, and every embedded IR morphism is
-- call-free. In a scope (`Denotation.ScopeRefs.InScope`, the type checker's
-- scopes): each is one the scope declares.
------------------------------------------------------------------------

module Once.Denotation.SurfaceRefs where

open import Data.Unit using (⊤)
open import Data.List using ([])
open import Data.Product using (_×_; Σ)
open import Data.String using (String)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Once.Spec.Name using (CanonicalName)
open import Once.Spec.Type using (Ty; Type; KCtx)
open import Once.Spec.Context using (Ctx; Usage)
open import Once.Surface.Syntax
open import Once.Denotation.Program using (Linked)
open import Once.TypeCheck.Table using (mapIR)

-- `Refs Ps Pc Pp e`: every `closure x : A` in `e` satisfies `Pc x A`, every
-- `poly x A` satisfies `Pp x A`, and every embedded IR morphism is call-free.
Refs : ∀ {m} → (Ps : CanonicalName → Type → Set) (Pc Pp : String → Ty m → Set) → ∀ {n} {Γ : Ctx m n} {Ψ : Usage n} {A : Ty m} → Expr Γ Ψ A → Set
Refs Ps Pc Pp (var _)             = ⊤
Refs Ps Pc Pp (lam _ _ b)         = Refs Ps Pc Pp b
Refs Ps Pc Pp (app f x)           = Refs Ps Pc Pp f × Refs Ps Pc Pp x
Refs Ps Pc Pp (effApp f x)        = Refs Ps Pc Pp f × Refs Ps Pc Pp x
Refs Ps Pc Pp (pair a b)          = Refs Ps Pc Pp a × Refs Ps Pc Pp b
Refs Ps Pc Pp (fst' p)            = Refs Ps Pc Pp p
Refs Ps Pc Pp (snd' p)            = Refs Ps Pc Pp p
Refs Ps Pc Pp (inl' a)            = Refs Ps Pc Pp a
Refs Ps Pc Pp (inr' a)            = Refs Ps Pc Pp a
Refs Ps Pc Pp (case' s l r)       = Refs Ps Pc Pp s × Refs Ps Pc Pp l × Refs Ps Pc Pp r
Refs Ps Pc Pp unit                = ⊤
Refs Ps Pc Pp (absurd e)          = Refs Ps Pc Pp e
Refs Ps Pc Pp (let' e₁ e₂)        = Refs Ps Pc Pp e₁ × Refs Ps Pc Pp e₂
Refs Ps Pc Pp (int _)             = ⊤
Refs Ps Pc Pp (float _)           = ⊤
Refs Ps Pc Pp (num _ _ a)         = Refs Ps Pc Pp a
Refs Ps Pc Pp (coerce _ e)        = Refs Ps Pc Pp e
-- plan 0.105: every FFI reference satisfies `Ps` (in the end: it is declared in
-- the signatures the program is compiled against, D257 amendment 2).
Refs Ps Pc Pp (sigOp {A = A} name _) = Ps name A
Refs Ps Pc Pp {A = A} (closure x) = Pc x A
Refs Ps Pc Pp (poly x T)          = Pp x T
Refs Ps Pc Pp (closed e)          = Refs Ps Pc Pp e
Refs Ps Pc Pp (lift-morphism m)   = Linked [] [] (mapIR m)
Refs Ps Pc Pp (morph-app m a)     = Linked [] [] (mapIR m) × Refs Ps Pc Pp a
Refs Ps Pc Pp (comp' f g)         = Refs Ps Pc Pp f × Refs Ps Pc Pp g
Refs Ps Pc Pp (copair' f g)       = Refs Ps Pc Pp f × Refs Ps Pc Pp g
Refs Ps Pc Pp (fork' f g)         = Refs Ps Pc Pp f × Refs Ps Pc Pp g
Refs Ps Pc Pp (curry' f)          = Refs Ps Pc Pp f
Refs Ps Pc Pp (cata _ alg)        = Refs Ps Pc Pp alg
Refs Ps Pc Pp (ana _ coalg)       = Refs Ps Pc Pp coalg
Refs Ps Pc Pp (loop round)        = Refs Ps Pc Pp round
