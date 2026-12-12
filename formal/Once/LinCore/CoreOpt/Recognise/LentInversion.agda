-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.CoreOpt.Recognise.LentInversion — plan 0.159 T3b S6b (D768; docs/design/t3b/design.md
-- §4.4, §5): ★ WHAT `Verdict.lentRead` ACCEPTS. A lent fold read as an arm is a fold of a list of
-- `Unit + Unit` (`F` is `BLIST`, so the lent algebra's functor `shapeF F` is `BLIST` too) whose algebra
-- `monoidFold?` reads as the case form (`CaseAlg`, `MonoidInversion.monoidFold-inv`): what the lent arm's
-- proofs take (`LentInv`, `lentRead-inv`).
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.CoreOpt.Recognise.LentInversion (fmt : TargetNum) where

open import Data.Maybe using (Maybe; just; nothing)
open import Data.Bool.Base using (Bool; true)
open import Function.Base using (case_of_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.CoreOpt.Recognise.Monoid fmt using (MonoidFold; mfold; mcase; monoidFold?)
open import Once.LinCore.CoreOpt.Recognise.MonoidInversion fmt using (BLIST; BOOL; CaseAlg; monoid-case; monoidFold-inv)
open import Once.LinCore.CoreOpt.Recognise.Verdict fmt using (BListV; is-blist; blist?; caseOnly; lentVia; lentRead; foldVerdict; forward-monoid; verdict-lent)

-- ★ a lent fold read as an arm
data LentInv {Γ E} (ds : Defs Γ) : ∀ F {A} → Tm Γ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A → MonoidFold → Set where
  lent-case : ∀ {alg c z} → monoidFold? ds BLIST alg ≡ just (mcase c z) → CaseAlg ds alg c z → LentInv ds BLIST {BOOL} alg (mcase c z)

private
  caseInv : ∀ {Γ E A} (ds : Defs Γ) (alg : Tm Γ (LF∙ BLIST (μt BLIST) ⊗t E) (LF∙ BLIST A) A) {m}
          → ∀ r → monoidFold? ds BLIST alg ≡ r → caseOnly r ≡ just m → LentInv ds BLIST alg m
  caseInv ds alg (just (mcase c z)) e refl = case monoidFold-inv ds BLIST alg e of λ where
    (monoid-case ca) → lent-case e ca
  caseInv ds alg (just (mfold c g s hf)) e ()
  caseInv ds alg nothing                 e ()

  viaInv : ∀ {Γ E A} (ds : Defs Γ) {F} {alg : Tm Γ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A} {m}
         → (b : Maybe (BListV F)) → lentVia ds b alg ≡ just m → LentInv ds F alg m
  viaInv ds {alg = alg} (just is-blist) q = caseInv ds alg (monoidFold? ds BLIST alg) refl q
  viaInv ds nothing ()

-- ★ what `lentRead` accepts
lentRead-inv : ∀ {Γ E A} (ds : Defs Γ) F (alg : Tm Γ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A) {m}
             → lentRead ds F alg ≡ just m → LentInv ds F alg m
lentRead-inv ds F alg q = viaInv ds (blist? F) q

-- and the verdict that reads it
verdict-lent-inv : ∀ {Γ E A} (ds : Defs Γ) F (p : lentOn ≡ true) (alg : Tm Γ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A) {m}
                 → foldVerdict ds F (borrows p) alg ≡ forward-monoid m → LentInv ds F alg m
verdict-lent-inv ds F p alg q = lentRead-inv ds F alg (verdict-lent ds F p alg q)
