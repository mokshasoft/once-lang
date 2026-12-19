-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson
------------------------------------------------------------------------
-- Once.LinCore.Bridge.Expr.Now.Total — plan 0.159 imf-cl: at a `Total` type every value is in the relation
-- (no pure arrow, no pure stream: nothing there is asked to act at once), so a pure arrow from such a type
-- that is related applies at once to EVERY argument (MeaningProof's `PF`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)

module Once.LinCore.Bridge.Expr.Now.Total (fmt : TargetNum) (ans : FFIAnswers) where

open import Data.Unit.Base using (tt)
open import Data.Product.Base using (_,_)
open import Data.Sum.Base using (inj₁; inj₂)
import Once.Spec.Grade as G
open import Once.Spec.Type using (Ty)
open import Once.IRTy using (⌊_⌋)
open import Once.LinCore.Bridge.Expr.Total using (Total; t-unit; t-void; t-int; t-float; t-var; t-μ; t-*; t-+; t-act; t-eff; t-ν)
open import Once.LinCore.Bridge.Expr.Now fmt ans using (Now; gr)

total-now : ∀ {m} {A : Ty m} → Total A → ∀ v → Now ⌊ A ⌋ (gr A) v
total-now t-unit                    v        = tt
total-now t-void                    v        = tt
total-now t-int                     v        = tt
total-now t-float                   v        = tt
total-now t-var                     v        = tt
total-now t-μ                       v        = tt
total-now (t-* a b)                 (x , y)  = total-now a x , total-now b y
total-now (t-+ a b)                 (inj₁ x) = total-now a x
total-now (t-+ a b)                 (inj₂ y) = total-now b y
total-now (t-act {q = G.Zero})      v        = tt
total-now (t-act {q = G.One})       v        = tt
total-now (t-act {q = G.Many})      v        = tt
total-now (t-eff {q = G.Zero})      v        = tt
total-now (t-eff {q = G.One})       v        = tt
total-now (t-eff {q = G.Many})      v        = tt
total-now t-ν                       v        = tt
