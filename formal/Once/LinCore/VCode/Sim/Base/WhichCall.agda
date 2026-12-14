-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Base.WhichCall (was `VBaseCall`, T4b) — plan 0.159 R2b (D710): ★ WHICH CALL THE ARM
-- TAKES. A call's key is a recognised monoid fold (`SumKey`: `kfold` of
-- `LIST` whose algebra `monoidFold?` reads as the op form, `sk`; or, T3b S6a, of `BLIST` read as the
-- case form, `ck`; T3b S6b, a lent fold read by `Recognise.Verdict.lentRead`: of `BLIST`, `lk`; of `LIST b`, `lo`;
-- D798, of a counter, `ln`) or not
-- (`NotSum`), decided on the key (`sum?`): `monoidFold-inv` (`lentRead-inv`) makes the functor `LIST`
-- (`BLIST`) when the reading succeeds. The base simulation's call case dispatches on
-- it: a recognised fold runs its arm (`VCode.Sim.Base.FoldCall.land-sum`, `land-case`), any other
-- call is the lowering's general call (an obligation).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ)
open import Data.Integer.Base using (ℤ)
open import Data.Bool.Base using (Bool)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (_×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥)
open import Function.Base using (case_of_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; int)

module Once.LinCore.VCode.Sim.Base.WhichCall
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF∙; Bt; Sig; μt; _⊗t_; shapeF; lentOn)
open import Data.Bool.Base using (Bool)
open import Once.LinCore.CoreOpt.Recognise.Monoid fmt using (MonoidFold; mfold; mcase; monoidFold?)
open import Once.LinCore.Image.Machine fmt bw using (Key; BSig; kbody1; kbodyω; kfold; kbfold; kobs; kcopy; kfree; ktr1; ktrω; ktro; ktrc; ktrf)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.CoreOpt.Recognise.Entry using (Gen)
open import Once.LinCore.CoreOpt.Recognise.MonoidInversion fmt using (LIST; BLIST; BOOL; NAT; monoidFold-inv; monoid-inv; monoid-case; monoid-nat)
open import Once.LinCore.CoreOpt.Recognise.Verdict fmt using (lentRead)
open import Once.LinCore.CoreOpt.Recognise.LentInversion fmt using (lentRead-inv; lent-case; lent-op; lent-nat)

-- ★ a recognised list sum fold's key
data SumKey : ∀ {σ : BSig} → Key σ → Set where
  sk : ∀ {Γ′} {ds′ : Defs Γ′} {E b} {alg : Tm Γ′ E (LF∙ (LIST b) (Bt int)) (Bt int)} {c : ℤ} {g : Gen} {s : Sig} {hf : Bool} {pa : SrcPath}
     → monoidFold? ds′ (LIST b) alg ≡ just (mfold c g s hf) → SumKey (kfold {at = pa} ds′ (LIST b) alg)
  ck : ∀ {Γ′} {ds′ : Defs Γ′} {E} {alg : Tm Γ′ E (LF∙ BLIST BOOL) BOOL} {c z : Bool} {pa : SrcPath}
     → monoidFold? ds′ BLIST alg ≡ just (mcase c z) → SumKey (kfold {at = pa} ds′ BLIST alg)
  -- (D798) an owned fold of a counter that `monoidFold?` reads (the op form over a literal)
  sn : ∀ {Γ′} {ds′ : Defs Γ′} {E} {alg : Tm Γ′ E (LF∙ NAT (Bt int)) (Bt int)} {c : ℤ} {g : Gen} {s : Sig} {hf : Bool} {pa : SrcPath}
     → monoidFold? ds′ NAT alg ≡ just (mfold c g s hf) → SumKey (kfold {at = pa} ds′ NAT alg)
  -- (T3b S6b) a lent fold of `BLIST` that `Recognise.Verdict.lentRead` reads (the case form)
  lk : ∀ {Γ′} {ds′ : Defs Γ′} {E} {p : lentOn ≡ Data.Bool.Base.true} {alg : Tm Γ′ (LF∙ BLIST (μt BLIST) ⊗t E) (LF∙ BLIST BOOL) BOOL} {c z : Bool} {pa : SrcPath}
     → lentRead ds′ BLIST alg ≡ just (mcase c z) → SumKey (kbfold {at = pa} ds′ BLIST p alg)
  -- (T3b S6b) a lent fold of `LIST b` that it reads (the op form)
  lo : ∀ {Γ′} {ds′ : Defs Γ′} {E b} {p : lentOn ≡ Data.Bool.Base.true} {alg : Tm Γ′ (LF∙ (LIST b) (μt (LIST b)) ⊗t E) (LF∙ (LIST b) (Bt int)) (Bt int)}
         {c : ℤ} {g : Gen} {s : Sig} {hf : Bool} {pa : SrcPath}
     → lentRead ds′ (LIST b) alg ≡ just (mfold c g s hf) → SumKey (kbfold {at = pa} ds′ (LIST b) p alg)
  -- (D798) a lent fold of a counter that it reads (the op form over a literal)
  ln : ∀ {Γ′} {ds′ : Defs Γ′} {E} {p : lentOn ≡ Data.Bool.Base.true} {alg : Tm Γ′ (LF∙ NAT (μt NAT) ⊗t E) (LF∙ NAT (Bt int)) (Bt int)}
         {c : ℤ} {g : Gen} {s : Sig} {hf : Bool} {pa : SrcPath}
     → lentRead ds′ NAT alg ≡ just (mfold c g s hf) → SumKey (kbfold {at = pa} ds′ NAT p alg)

NotSum : ∀ {σ : BSig} → Key σ → Set
NotSum κ = SumKey κ → ⊥

private
  just≢nothing : ∀ {X : Set} {x : X} → just x ≡ nothing → ⊥
  just≢nothing ()

  -- the fold's reading, with its equation
  fold? : ∀ {Γ′} (ds′ : Defs Γ′) F {E A} {pa : SrcPath} (alg : Tm Γ′ E (LF∙ F A) A) (m : Maybe MonoidFold)
        → monoidFold? ds′ F alg ≡ m → SumKey (kfold {at = pa} ds′ F alg) ⊎ NotSum (kfold {at = pa} ds′ F alg)
  fold? ds′ F alg (just (mfold c g s hf)) q = case monoidFold-inv ds′ F alg q of λ where
    (monoid-inv _) → inj₁ (sk q)
    (monoid-nat _) → inj₁ (sn q)
  fold? ds′ F alg (just (mcase c z)) q = case monoidFold-inv ds′ F alg q of λ where
    (monoid-case _) → inj₁ (ck q)
  fold? ds′ F alg nothing q = inj₂ λ where
    (sk q′) → just≢nothing (trans (sym q′) q)
    (ck q′) → just≢nothing (trans (sym q′) q)
    (sn q′) → just≢nothing (trans (sym q′) q)

  -- the lent fold's reading, with its equation
  lfold? : ∀ {Γ′} (ds′ : Defs Γ′) F {E A} {pa : SrcPath} (p : lentOn ≡ Data.Bool.Base.true) (alg : Tm Γ′ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A)
           (m : Maybe MonoidFold) → lentRead ds′ F alg ≡ m → SumKey (kbfold {at = pa} ds′ F p alg) ⊎ NotSum (kbfold {at = pa} ds′ F p alg)
  lfold? ds′ F p alg (just r) q = case lentRead-inv ds′ F alg q of λ where
    (lent-case _ _) → inj₁ (lk q)
    (lent-op _ _)   → inj₁ (lo q)
    (lent-nat _ _)  → inj₁ (ln q)
  lfold? ds′ F p alg nothing q = inj₂ λ where
    (lk q′) → just≢nothing (trans (sym q′) q)
    (lo q′) → just≢nothing (trans (sym q′) q)
    (ln q′) → just≢nothing (trans (sym q′) q)

-- ★ the decision, on the key
sum? : ∀ {σ : BSig} (κ : Key σ) → SumKey κ ⊎ NotSum κ
sum? (kbody1 _ _ _)       = inj₂ λ ()
sum? (kbodyω _ _ _)       = inj₂ λ ()
sum? (kfold ds′ F alg)    = fold? ds′ F alg (monoidFold? ds′ F alg) refl
sum? (kbfold ds′ F p alg) = lfold? ds′ F p alg (lentRead ds′ F alg) refl
sum? (kobs _ _ _)         = inj₂ λ ()
sum? (kcopy _)            = inj₂ λ ()
sum? (kfree _)            = inj₂ λ ()
sum? (ktr1 _ _ _)         = inj₂ λ ()
sum? (ktrω _ _ _)         = inj₂ λ ()
sum? (ktro _ _ _)         = inj₂ λ ()
sum? (ktrc _ _)           = inj₂ λ ()
sum? (ktrf _ _)           = inj₂ λ ()
