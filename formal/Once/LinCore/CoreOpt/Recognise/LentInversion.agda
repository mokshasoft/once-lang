-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.CoreOpt.Recognise.LentInversion — plan 0.159 T3b S6b (D768; docs/design/t3b/design.md
-- §4.4, §5): ★ WHAT `Verdict.lentRead` ACCEPTS. A lent fold read as an arm is a fold of a list of
-- `Unit + Unit` or of a base, or (D798) a counter (`F` is `BLIST`, `LIST b` or `NAT`, so the lent algebra's functor `shapeF F` is `F`
-- too) whose algebra `monoidFold?` reads as the case form (`CaseAlg`) or the op form (`MonoidAlg`,
-- `MonoidInversion.monoidFold-inv`): what the lent arms' proofs take (`LentInv`, `lentRead-inv`).
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.CoreOpt.Recognise.LentInversion (fmt : TargetNum) where

open import Data.Maybe using (Maybe; just; nothing)
open import Data.Bool.Base using (Bool; true)
open import Once.LinCore.Core.FlatTypes using (int)
open import Function.Base using (case_of_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.CoreOpt.Recognise.Monoid fmt using (MonoidFold; mfold; mcase; monoidFold?; natFold?)
open import Once.LinCore.CoreOpt.Recognise.MonoidInversion fmt using (LIST; BLIST; BOOL; NAT; CaseAlg; MonoidAlg; NatAlg; monoid-case; monoid-inv; nat-inv; monoidFold-inv; natFold-inv)
open import Once.LinCore.CoreOpt.Recognise.Entry using (g-lit)
open import Once.LinCore.CoreOpt.Recognise.Verdict fmt using (LentV; is-blist; is-list; is-nat; lent?; lentVia; lentRead; foldVerdict; forward-monoid; verdict-lent)

-- ★ a lent fold read as an arm: the case form over `BLIST`, the op form over `LIST b`
data LentInv {Γ E} (ds : Defs Γ) : ∀ F {A} → Tm Γ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A → MonoidFold → Set where
  lent-case : ∀ {alg c z} → monoidFold? ds BLIST alg ≡ just (mcase c z) → CaseAlg ds alg c z → LentInv ds BLIST {BOOL} alg (mcase c z)
  lent-op   : ∀ {b alg c g s hf} → monoidFold? ds (LIST b) alg ≡ just (mfold c g s hf) → MonoidAlg ds {b} alg c g s hf
            → LentInv ds (LIST b) {Bt int} alg (mfold c g s hf)
  -- (D798) the op form over a counter, its operand a literal
  lent-nat  : ∀ {alg c k s hf} → natFold? ds NAT alg ≡ just (mfold c (g-lit k) s hf) → NatAlg ds alg c k s hf
            → LentInv ds NAT {Bt int} alg (mfold c (g-lit k) s hf)

private
  -- what `monoidFold?` reads, at the functor the view found (there `shapeF F` is `F` by computation)
  readB : ∀ {Γ E A} (ds : Defs Γ) (alg : Tm Γ (LF∙ BLIST (μt BLIST) ⊗t E) (LF∙ BLIST A) A) {m}
        → monoidFold? ds BLIST alg ≡ just m → LentInv ds BLIST alg m
  readB ds alg e = case monoidFold-inv ds BLIST alg e of λ where
    (monoid-case ca) → lent-case e ca

  readL : ∀ {Γ E A} (ds : Defs Γ) b (alg : Tm Γ (LF∙ (LIST b) (μt (LIST b)) ⊗t E) (LF∙ (LIST b) A) A) {m}
        → monoidFold? ds (LIST b) alg ≡ just m → LentInv ds (LIST b) alg m
  readL ds b alg e = case monoidFold-inv ds (LIST b) alg e of λ where
    (monoid-inv sa) → lent-op e sa

  readN : ∀ {Γ E A} (ds : Defs Γ) (alg : Tm Γ (LF∙ NAT (μt NAT) ⊗t E) (LF∙ NAT A) A) {m}
        → natFold? ds NAT alg ≡ just m → LentInv ds NAT alg m
  readN ds alg e = case natFold-inv ds NAT alg e of λ where
    (nat-inv na) → lent-nat e na

  viaInv : ∀ {Γ E A} (ds : Defs Γ) {F} {alg : Tm Γ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A} {m}
         → (b : Maybe (LentV F)) → lentVia ds b alg ≡ just m → LentInv ds F alg m
  viaInv ds {alg = alg} (just is-blist)    q = readB ds alg q
  viaInv ds {alg = alg} (just (is-list b)) q = readL ds b alg q
  viaInv ds {alg = alg} (just is-nat)      q = readN ds alg q
  viaInv ds nothing ()

-- ★ what `lentRead` accepts
lentRead-inv : ∀ {Γ E A} (ds : Defs Γ) F (alg : Tm Γ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A) {m}
             → lentRead ds F alg ≡ just m → LentInv ds F alg m
lentRead-inv ds F alg q = viaInv ds (lent? F) q
