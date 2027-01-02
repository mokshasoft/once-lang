-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.SigOp.Declared (plan 0.111 S4 (c)) — A SIGOP IS DECLARED: its name, its
-- types and its form are those of a declaration of the signature `σ`.
------------------------------------------------------------------------

module Once.SigOp.Declared where

open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
open import Once.Arith.SigOp.Builders using (arrow-sem)
open import Once.Contract using (ISig)
open import Once.Name using (showCanonical; WordName)
open import Once.SigOp.Info using (SigOpInfo; ffiV; module SigOpInfo)
open import Once.Spec.Grade using (ArrowKind; mk-kind; Zero; One; Many)
open import Once.Spec.Type using (Type; Unit; Base; ∅ₖ; _⇒[_]_)

-- an arrow's argument as the call passes it: erased at quantity zero
argument : ArrowKind → Type → Type
argument (mk-kind Zero _) A = Unit
argument (mk-kind One _)  A = A
argument (mk-kind Many _) A = A

-- the op `si` has the form the declared type `T` gives
data Form {A B : Type} (si : SigOpInfo A B) (T : Type) : Set where
  constant : T ≡ B → Base ∅ₖ B → A ≡ Unit → SigOpInfo.sem si ≡ ffiV → Form si T
  function : ∀ {D k} → T ≡ (D ⇒[ k ] B) → A ≡ argument k D → SigOpInfo.sem si ≡ arrow-sem k → Form si T

DeclaredIn : ISig → ∀ {A B} → SigOpInfo A B → Set
DeclaredIn σ si = Σ Type λ T → ((showCanonical (SigOpInfo.name si) , T) ∈ σ) × WordName (SigOpInfo.name si) × Form si T
