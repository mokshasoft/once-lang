-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.CoreOpt.MonadLaws — plan 0.159 T4d: the monad's laws for `fmap∞` as CoreOpt's proofs use
-- them (`CoreOpt.KnownClosureLaws`, `CoreOpt.ExpMapLaws`), stated once: a map before a bind is the bind
-- of the mapped value (`fmap-bind`), a map after each continuation is the map after the bind
-- (`bind-fmap`), a return mapped (`fmap-ret`), and a mapped computation related to itself by the map
-- (`fmap-R`). Each is `bind-assoc`/`ret-bind`/`bind-return` (`Events.Bisimilarity`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)

module Once.LinCore.CoreOpt.MonadLaws (fmt : TargetNum) (ans : FFIAnswers) where

open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Once.IR.Semantics.Iterative using (T∞; return∞; _>>=∞_; fmap∞)
open import Once.LinCore.Events.Bisimilarity fmt ans
  using (_≈_; ≈-refl; ≈-trans; ≈-sym; >>=-cong; ret-bind; bind-assoc; bind-return; _≈[_]_; ret≈R; >>=-congR; ≈→≈R; ≈R-≈)

fmap-bind : ∀ {X Y Z : Set} (h : X → Y) (m : T∞ X) (k : Y → T∞ Z) → (fmap∞ h m >>=∞ k) ≈ (m >>=∞ λ x → k (h x))
fmap-bind h m k = ≈-trans (bind-assoc m (λ x → return∞ (h x)) k) (>>=-cong ≈-refl (λ x → ret-bind))

bind-fmap : ∀ {X Y Z : Set} (m : T∞ X) (k : X → T∞ Y) (h : Y → Z) → (m >>=∞ λ x → fmap∞ h (k x)) ≈ fmap∞ h (m >>=∞ k)
bind-fmap m k h = ≈-sym (bind-assoc m k (λ y → return∞ (h y)))

fmap-ret : ∀ {X Y : Set} (h : X → Y) (x : X) → return∞ (h x) ≈ fmap∞ h (return∞ x)
fmap-ret h x = ≈-sym ret-bind

private
  -- a value related to its map's preimage
  mapped : ∀ {X Y : Set} {R : Y → X → Set} (h : X → Y) → (∀ x → R (h x) x) → ∀ {x y : X} → x ≡ y → return∞ (h x) ≈[ R ] return∞ y
  mapped h hh {x} refl = ret≈R (hh x)

-- ★ a computation mapped by `h` is related to itself where every value is related to its image
fmap-R : ∀ {X Y : Set} {R : Y → X → Set} (h : X → Y) (m : T∞ X) → (∀ x → R (h x) x) → fmap∞ h m ≈[ R ] m
fmap-R h m hh = ≈R-≈ (>>=-congR (≈→≈R {R = _≡_} (λ _ → refl) (≈-refl {m = m})) (mapped h hh)) bind-return
