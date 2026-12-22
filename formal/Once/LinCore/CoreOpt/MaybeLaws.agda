-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.CoreOpt.MaybeLaws (was `CoreOptM`, T4b) — plan 0.159, D745: what a `Maybe` delivers, when it
-- delivers (`OkM`), and how `CoreOpt.Rewrite`'s `m1`/`m2`/`>>=` keep it: the shape
-- every law of the pass (`CoreOpt.OpsKept`, `CoreOpt.Laws`, `CoreOpt.Sound`) is stated
-- in, so a failed step needs no proof.
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.CoreOpt.MaybeLaws (fmt : TargetNum) where

open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_)
open import Data.Unit.Base using (⊤; tt)
open import Once.LinCore.CoreOpt.Rewrite fmt using (m1; m2)

OkM : ∀ {X : Set} → (X → Set) → Maybe X → Set
OkM Q (just x) = Q x
OkM Q nothing  = ⊤

ok-map : ∀ {X : Set} {Q R : X → Set} (m : Maybe X) → OkM Q m → (∀ a → Q a → R a) → OkM R m
ok-map (just x) q k = k x q
ok-map nothing  q k = tt

okTriv : ∀ {X : Set} (m : Maybe X) → OkM (λ _ → ⊤) m
okTriv (just x) = tt
okTriv nothing  = tt

m1-ok : ∀ {X Z : Set} {Q₁ : X → Set} {Q : Z → Set} {h : X → Z} (m : Maybe X)
      → OkM Q₁ m → (∀ a → Q₁ a → Q (h a)) → OkM Q (m1 h m)
m1-ok (just x) q k = k x q
m1-ok nothing  q k = tt

m2-ok : ∀ {X Y Z : Set} {Q₁ : X → Set} {Q₂ : Y → Set} {Q : Z → Set} {h : X → Y → Z} (m : Maybe X) (n : Maybe Y)
      → OkM Q₁ m → OkM Q₂ n → (∀ a b → Q₁ a → Q₂ b → Q (h a b)) → OkM Q (m2 h m n)
m2-ok (just x) (just y) q r k = k x y q r
m2-ok (just x) nothing  q r k = tt
m2-ok nothing  n        q r k = tt

bind-ok : ∀ {X Z : Set} {Q₁ : X → Set} {Q : Z → Set} (m : Maybe X) (h : X → Maybe Z)
        → OkM Q₁ m → (∀ a → Q₁ a → OkM Q (h a)) → OkM Q (m >>= h)
bind-ok (just x) h q k = k x q
bind-ok nothing  h q k = tt
