-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.Events.RunLog (was `RunLog`, T4b) — the log over runs joined one after the other
-- (`evsOf` a homomorphism of free monoids). Moved out of `RunWord` (plan
-- 0.159, slimming the VCode tops' cone): the register lowering's runs
-- (`VCode.Sim.Contract`, `VCode.Sim.AheadSimulation`) use only these, not the slot lowering's word
-- simulation (`WordStep`, `Global*`) `RunWord` carries. Meaning unchanged.
-- `log-join`/`log-halt` moved word for word, so the VCode tops do not load
-- `WordStep`/`Global*`/`FlatTop`. Measured with `Apex.FlatTheorem`'s move
-- (the then VFlat cone): 615 → 542 modules, 302 → 229 MB, 57 → 45 s, peak
-- 2.55 → 2.0 GB (D750).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ)
open import Data.List.Base using (List; []; _++_; map)
open import Data.List.Properties using (++-assoc; ++-identityʳ; map-++)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong)
open import Once.IR.Semantics.Event using (SigOpEvent)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.Events.RunLog
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Events.Semantics fmt ans bw using (ios; ios-++)
open import Once.LinCore.Core.Values fmt bw using (Trace)
open import Once.LinCore.Machine.OpStep fmt ans bw using (evsOf; ioEvent)

-- the events a trace shows the log: a homomorphism of free monoids
evsOf-++ : ∀ t₁ t₂ → evsOf (t₁ ++ t₂) ≡ evsOf t₁ ++ evsOf t₂
evsOf-++ t₁ t₂ = trans (cong (map ioEvent) (ios-++ t₁ t₂)) (map-++ ioEvent (ios t₁) (ios t₂))

-- the log over two runs, one after the other
log-join : ∀ {a b c : List SigOpEvent} t₁ t₂ → b ≡ a ++ evsOf t₁ → c ≡ b ++ evsOf t₂ → c ≡ a ++ evsOf (t₁ ++ t₂)
log-join {a} t₁ t₂ e₁ e₂ =
  trans e₂ (trans (cong (_++ evsOf t₂) e₁) (trans (++-assoc a (evsOf t₁) (evsOf t₂)) (cong (a ++_) (sym (evsOf-++ t₁ t₂)))))

-- the log over a run whose rest shows nothing
log-halt : ∀ {a b : List SigOpEvent} t₁ {t₂ : Trace} → b ≡ a ++ evsOf t₁ → t₂ ≡ [] → b ≡ a ++ evsOf (t₁ ++ t₂)
log-halt {a} t₁ e refl = trans e (cong (λ z → a ++ evsOf z) (sym (++-identityʳ t₁)))
