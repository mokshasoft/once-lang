-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Compile.Main — a program's `main`: its type (`EffUU`, `Eff Unit Unit`)
-- and the program's own `main`, the call of it (`mainEntry`). Moved out of
-- `Compile` word for word (plan 0.159 T4b), so the back end, whose bridge is
-- stated at main's type and entry, does not load the compile driver and the
-- parser (D419).
------------------------------------------------------------------------

module Once.Compile.Main where

open import Once.Spec.Grade
open import Once.Spec.Type using (Ty; Type; Unit; _⇒[_]_)
open import Once.IR
open import Once.IRTy using (Unit; ⌊_⌋)
open import Once.Spec.Name using (bare)
open import Once.Spec.Sub using (_<:_; sub-arr; sub-unit; sub-void)

-- | `main`'s type, `Eff Unit Unit`.
EffUU : ∀ {m} → Ty m
EffUU = Unit ⇒[ mk-kind Many eff ] Unit

-- D253: `main` is an entry like any other; the program's own `main` is the
-- CALL of it, at `Eff Unit Unit` (D315): a `main` whose answer is `Void` never
-- answers, and the call is converted by `initial` (R7).
mainEntry : ∀ {ty : Type} → ty <: EffUU → IR ⌊ Unit {0} ⌋ ⌊ Unit {0} ⌋
mainEntry (sub-arr a sub-unit g) = Call (bare "main")
mainEntry (sub-arr a sub-void g) = initial ∘ Call (bare "main")
mainEntry sub-void               = initial ∘ Call (bare "main")
