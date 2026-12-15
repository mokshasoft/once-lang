-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson
------------------------------------------------------------------------
-- Once.Denotation.SurfaceRefs.Zip — two facts about an expression's references, together (plan 0.159
-- imf-cl: `Bridge.Program.Table.bodies-ok` relates each reference by its grade and its type at once).
------------------------------------------------------------------------

module Once.Denotation.SurfaceRefs.Zip where

open import Data.Unit using (tt)
open import Data.Product using (_×_; _,_)
open import Data.String using (String)
open import Once.Spec.Name using (CanonicalName)
open import Once.Spec.Type using (Ty; Type)
open import Once.Spec.Context using (Ctx; Usage)
open import Once.Surface.Syntax
open import Once.Denotation.SurfaceRefs using (Refs)

Refs-zip : ∀ {m} {Ps Ps′ : CanonicalName → Type → Set} {Pc Pp Pc′ Pp′ : String → Ty m → Set}
         → ∀ {n} {Γ : Ctx m n} {Ψ : Usage n} {A : Ty m} (e : Expr Γ Ψ A) → Refs Ps Pc Pp e → Refs Ps′ Pc′ Pp′ e
         → Refs (λ c B → Ps c B × Ps′ c B) (λ x B → Pc x B × Pc′ x B) (λ x B → Pp x B × Pp′ x B) e
Refs-zip (var _) r s = tt
Refs-zip (lam _ _ b) r s = Refs-zip b r s
Refs-zip (app f x) (a , b) (a′ , b′) = Refs-zip f a a′ , Refs-zip x b b′
Refs-zip (effApp f x) (a , b) (a′ , b′) = Refs-zip f a a′ , Refs-zip x b b′
Refs-zip (pair x y) (a , b) (a′ , b′) = Refs-zip x a a′ , Refs-zip y b b′
Refs-zip (fst' p) r s = Refs-zip p r s
Refs-zip (snd' p) r s = Refs-zip p r s
Refs-zip (inl' x) r s = Refs-zip x r s
Refs-zip (inr' x) r s = Refs-zip x r s
Refs-zip (case' s l r′) (a , b , c) (a′ , b′ , c′) = Refs-zip s a a′ , Refs-zip l b b′ , Refs-zip r′ c c′
Refs-zip unit r s = tt
Refs-zip (absurd e) r s = Refs-zip e r s
Refs-zip (let' e₁ e₂) (a , b) (a′ , b′) = Refs-zip e₁ a a′ , Refs-zip e₂ b b′
Refs-zip (int _) r s = tt
Refs-zip (float _) r s = tt
Refs-zip (num _ _ x) r s = Refs-zip x r s
Refs-zip (coerce _ e) r s = Refs-zip e r s
Refs-zip (sigOp _ _) r s = r , s
Refs-zip (closure x) r s = r , s
Refs-zip (poly x T) r s = r , s
Refs-zip (closed e) r s = Refs-zip e r s
Refs-zip (lift-morphism m) r s = r
Refs-zip (morph-app m x) (a , b) (a′ , b′) = a , Refs-zip x b b′
Refs-zip (comp' f g) (a , b) (a′ , b′) = Refs-zip f a a′ , Refs-zip g b b′
Refs-zip (copair' f g) (a , b) (a′ , b′) = Refs-zip f a a′ , Refs-zip g b b′
Refs-zip (fork' f g) (a , b) (a′ , b′) = Refs-zip f a a′ , Refs-zip g b b′
Refs-zip (curry' f) r s = Refs-zip f r s
Refs-zip (cata _ alg) r s = Refs-zip alg r s
Refs-zip (ana _ coalg) r s = Refs-zip coalg r s
Refs-zip (loop round) r s = Refs-zip round r s
