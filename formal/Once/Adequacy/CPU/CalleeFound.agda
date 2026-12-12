-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.CPU.CalleeFound — ★ A CALL REACHES ITS DECLARATION'S CODE
-- (plan 0.111, "the boundary" 4): in a signature with one declaration per
-- name, the callee at a declaration's symbol (`CPU.Callees.callee-at`, the
-- model of the rename and link) is that declaration's. The mangling is
-- injective (D771), so no other declaration has its symbol.
------------------------------------------------------------------------

module Once.Adequacy.CPU.CalleeFound where

open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺)
open import Data.List.Relation.Unary.All using (lookup)
open import Data.List.Relation.Unary.AllPairs using (_∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (Σ; _,_)
open import Data.String using (_≟_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Once.Spec.ABI using (Machine; Convention)
open import Once.Spec.Numerics using (TargetNum)
open import Once.Spec.Signature using (Signature; Event; Decl; module Decl; OneName)
open import Once.Target.Symbol using (once-symbol-path)
open import Once.Target.SymbolInjective using (once-symbol-path-injective)
open import Once.Adequacy.CPU.Callees using (implCallees; find; found; callee-of; callee-at)
import Once.Spec.ABI.Conform as Conform

module _ {Reg : Set} {M : Machine Reg} {κ : Convention Reg} {tn : TargetNum}
         {Sg : Signature} (cs : Conform.Callees Sg M κ tn) (h : List Event) where

  private
    hit : ∀ d ds (inΣ : ∀ {d′} → d′ ∈ (d ∷ ds) → d′ ∈ Sg) {s} (x : Dec (once-symbol-path (Decl.name d) ≡ s)) → once-symbol-path (Decl.name d) ≡ s
        → found cs h d ds inΣ s x ≡ just (callee-of cs h d (inΣ (here refl)))
    hit d ds inΣ (yes _) e = refl
    hit d ds inΣ (no n)  e = ⊥-elim (n e)

    miss : ∀ d ds (inΣ : ∀ {d′} → d′ ∈ (d ∷ ds) → d′ ∈ Sg) {s} (x : Dec (once-symbol-path (Decl.name d) ≡ s)) → ¬ once-symbol-path (Decl.name d) ≡ s
         → found cs h d ds inΣ s x ≡ find cs h ds (λ p → inΣ (there p)) s
    miss d ds inΣ (yes e) n = ⊥-elim (n e)
    miss d ds inΣ (no _)  n = refl

    in-list : ∀ ds (inΣ : ∀ {d} → d ∈ ds → d ∈ Sg) → Unique (map Decl.name ds) → ∀ {d} → d ∈ ds
            → Σ (d ∈ Sg) (λ p → find cs h ds inΣ (once-symbol-path (Decl.name d)) ≡ just (callee-of cs h d p))
    in-list (d ∷ ds) inΣ u (here refl) = inΣ (here refl) , hit d ds inΣ (once-symbol-path (Decl.name d) ≟ _) refl
    in-list (x ∷ ds) inΣ (nx ∷ u) {d} (there m) =
      let (p , e) = in-list ds (λ q → inΣ (there q)) u m
      in p , trans (miss x ds inΣ (once-symbol-path (Decl.name x) ≟ _)
                     (λ same → lookup nx (∈-map⁺ Decl.name m) (once-symbol-path-injective (Decl.name x) (Decl.name d) same))) e

  -- ★ the callee a declaration's symbol names is the declaration's
  callee-found : OneName Sg → ∀ {d} → d ∈ Sg
               → Σ (d ∈ Sg) (λ p → callee-at (implCallees Sg cs) h (once-symbol-path (Decl.name d)) ≡ just (callee-of cs h d p))
  callee-found u m = in-list Sg (λ p → p) u m
