-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.MapFields — plan 0.159, the other tree walks, map B14a: ★ A WRITTEN LAYER, FIELD
-- BY FIELD. Where a layer's normal form has fields (`Recognise.Tree.fieldsOf`), what it stands for is a layer whose
-- every field stands for that field's term (`mt-fields`, over the layer's slots `Recursion.Slots.SlotsOf.slots`): a
-- word field the term's word, a child field the term's tree. Read at a field's number (`fmts-nth`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc)
open import Data.List using (List; []; _∷_; _++_; length)
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.VCode.Arm.TreeWrite.MapFields (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (LF; LF∙; LTy; Bt; μt; Kone; _⊕f_)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; sv-pair)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (fieldsOf)
open import Once.LinCore.CoreOpt.NormaliseSound fmt ans bw using (Asg; Mt; m-pair; m-var; m-hidden; m-op; m-condˡ; m-condʳ; m-app)
open import Once.LinCore.Core.Values fmt bw using (MV; mpair; mbase)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat; f-id; f-one; f-b; f-pair)
open import Once.LinCore.VCode.Arm.Recursion.Slots fmt ans bw using (nth; module SlotsOf)

private
  -- (two independent reads, then their join)
  bind2 : ∀ {A : Set} (ma : Maybe (List A)) (mb : Maybe (List A)) {c : List A}
        → (ma >>= λ as → mb >>= λ bs → just (as ++ bs)) ≡ just c
        → Σ (List A) λ as → Σ (List A) λ bs → (ma ≡ just as) × (mb ≡ just bs) × (c ≡ as ++ bs)
  bind2 (just as) (just bs) refl = as , bs , refl , refl , refl
  bind2 (just as) nothing ()
  bind2 nothing mb ()

module MF {G : LF} where
  open SlotsOf {G} using (T; Slot; sb; sk; slots)

  -- a field's term and its slot
  FMt : Asg → SV → Slot → Set
  FMt σ e (sb {b} h) = Mt σ e (Bt b) (mbase h)
  FMt σ e (sk v)     = Mt σ e T v

  data FMts (σ : Asg) : List SV → List Slot → Set where
    []  : FMts σ [] []
    _∷_ : ∀ {e es s ss} → FMt σ e s → FMts σ es ss → FMts σ (e ∷ es) (s ∷ ss)

  fmts-++ : ∀ {σ es ss es′ ss′} → FMts σ es ss → FMts σ es′ ss′ → FMts σ (es ++ es′) (ss ++ ss′)
  fmts-++ []       q = q
  fmts-++ (m ∷ ms) q = m ∷ fmts-++ ms q

  -- ★ a layer whose normal form has fields: each field stands for its term
  mt-fields : ∀ {σ H} (fH : Flat H) {y : SV} {fs : List SV} {p : MV (LF∙ H T)}
            → fieldsOf H y ≡ just fs → Mt σ y (LF∙ H T) p → FMts σ fs (slots fH p)
  mt-fields f-id refl m = m ∷ []
  mt-fields f-one refl m = []
  mt-fields (f-b {b}) {p = mbase h} refl m = m ∷ []
  mt-fields {H = _} (f-pair {G₁} {H₁} fa fb) {sv-pair a c} {fs} {mpair x z} eq (m-pair ma mc) = by (bind2 (fieldsOf G₁ a) (fieldsOf H₁ c) eq)
    where
      by : (Σ (List SV) λ as → Σ (List SV) λ bs → (fieldsOf G₁ a ≡ just as) × (fieldsOf H₁ c ≡ just bs) × (fs ≡ as ++ bs))
         → FMts _ fs (slots fa x ++ slots fb z)
      by (as , bs , ea , eb , refl) = fmts-++ (mt-fields fa ea ma) (mt-fields fb eb mc)
  mt-fields (f-pair fa fb) () (m-var _)
  mt-fields (f-pair fa fb) () m-hidden
  mt-fields (f-pair fa fb) () (m-op _ _ _ _)
  mt-fields (f-pair fa fb) () (m-condˡ _ _)
  mt-fields (f-pair fa fb) () (m-condʳ _ _)
  mt-fields (f-pair fa fb) () (m-app _ _ _)

  -- ★ field `j`'s term stands for field `j`
  fmts-nth : ∀ {σ es ss j e s} → FMts σ es ss → nth es j ≡ just e → nth ss j ≡ just s → FMt σ e s
  fmts-nth {j = zero}  (m ∷ _)  refl refl = m
  fmts-nth {j = suc j} (_ ∷ ms) p    q    = fmts-nth ms p q
