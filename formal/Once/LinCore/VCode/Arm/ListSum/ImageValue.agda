-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.ListSum.ImageValue (was `SumFoldVal`, T4b) — plan 0.159 R2b (D659 O2(b), D683): ★ THE
-- RECOGNISED FOLD'S VALUE. A cons layer's value (`FoldR`'s add) is the
-- word add of the head and the folded tail (`isAdd`: the integer add of the
-- two inputs, either order), so the fold's value on a list is
-- `VCode.Arm.ListSum.Reassociate.rfold` of the constant: what the VCode loop's answer is
-- reassociated to.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ)
open import Data.Bool.Base using (true; false)
open import Data.List.Base using ([]; _∷_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong)
open import Once.Spec.Numerics using (TargetNum; module TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
import Once.IR.Semantics.Trace
open import Once.LinCore.Core.FlatTypes using (Base; int)
open import Once.Spec.Type using (b-Int; b-*)
open import Once.SigOp.Info using (mk-info'; SigOpSem)
import Once.Spec.Type

module Once.LinCore.VCode.Arm.ListSum.ImageValue
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.CoreOpt.Normalise fmt using (sv-op)
open import Once.LinCore.CoreOpt.Rewrite fmt using (isAdd)
open import Once.LinCore.CoreOpt.IsAdd fmt using (IsAdd; add-01; add-10; isAdd-inv)
open import Once.LinCore.CoreOpt.NormaliseSound fmt ans bw using (Mt; m-pair; m-var; m-op)
open import Once.LinCore.VCode.Arm.ListSum.ImageRun fmt ans bw using (addArg; σL; FoldR; f-nil; f-cons)
open import Once.LinCore.VCode.Arm.ListSum.Reassociate (TargetNum.int-bits fmt) using (rfold; addO-⊕)
open import Once.LinCore.Core.Values fmt bw using (MV)
open import Once.LinCore.Events.Semantics fmt ans bw using (er)
open import Once.Spec.Word using (module Width)
open Width (TargetNum.int-bits fmt) using (_⊕_; norm; modulus; modulus≢0)
open import Data.Nat.Properties using (+-comm)
import Data.Nat.DivMod
open import Data.Integer.Base using (+_; -[1+_])

private
  ret-inj : ∀ {X : Set} {a b : X} → Once.IR.Semantics.Trace.ret a ≡ Once.IR.Semantics.Trace.ret b → a ≡ b
  ret-inj refl = refl

-- ★ a cons layer's add: the word add of the head and the folded tail
cons-val : ∀ (s : Sig) → isAdd s ≡ true → ∀ hf {h a} {w : MV (Bt int)} → Mt (σL h a) (sv-op s (addArg hf)) (Bt int) w
         → er w ≡ h ⊕ a
cons-val (sig (mk-info' n e bA cB)) isa hf mt = go e (isAdd-inv e isa) bA hf mt
  where
    go : ∀ {A B} (e : SigOpSem A B) → IsAdd e → (bA : Once.Spec.Type.Base Once.Spec.Type.∅ₖ A) {cB : Once.Spec.Type.Base Once.Spec.Type.∅ₖ B} → ∀ hf {h a} {w : MV (Bt int)}
       → Mt (σL h a) (sv-op (sig (mk-info' n e bA cB)) (addArg hf)) (Bt int) w → er w ≡ h ⊕ a
    go _ add-01 (b-* b-Int b-Int) {b-Int} true (m-op refl (m-pair (m-var refl) (m-var refl)) ey q) = trans q (sym (ret-inj ey))
    go _ add-01 (b-* b-Int b-Int) {b-Int} false (m-op refl (m-pair {x = x₀} {y = x₁} (m-var refl) (m-var refl)) ey q) =
      trans (trans q (sym (ret-inj ey))) (cong norm (+-comm (er x₀) (er x₁)))
    go _ add-10 (b-* b-Int b-Int) {b-Int} true (m-op refl (m-pair {x = x₀} {y = x₁} (m-var refl) (m-var refl)) ey q) =
      trans (trans q (sym (ret-inj ey))) (cong norm (+-comm (er x₁) (er x₀)))
    go _ add-10 (b-* b-Int b-Int) {b-Int} false (m-op refl (m-pair (m-var refl) (m-var refl)) ey q) = trans q (sym (ret-inj ey))

-- ★★ the recognised fold's value on a list: the image's right fold of the constant, either operand order
fold-val : ∀ {s hf c xs r} → isAdd s ≡ true → FoldR s hf c xs r → r ≡ rfold true (lit c) xs
fold-val isa f-nil                   = refl
fold-val isa (f-cons {h = h} fr mt)  = trans (cons-val _ isa _ mt) (cong (h ⊕_) (fold-val isa fr))

-- the order the arm's answer is written in does not change it
rfold-hf : ∀ hf c xs → rfold hf c xs ≡ rfold true c xs
rfold-hf hf c []       = refl
rfold-hf hf c (h ∷ xs) = trans (addO-⊕ hf h (rfold hf c xs)) (cong (h ⊕_) (rfold-hf hf c xs))

-- the fold's values are words already (each layer a word add, the constant a literal): `norm` keeps them
private
  nn : ∀ x → norm (norm x) ≡ norm x
  nn x = Data.Nat.DivMod.m%n%n≡m%n x modulus

rfold-normed : ∀ c xs → norm (rfold true (lit {int} c) xs) ≡ rfold true (lit {int} c) xs
rfold-normed c []       = base c
  where
    base : ∀ c → norm (lit {int} c) ≡ lit {int} c
    base (+_ n)   = nn n
    base -[1+ n ] = nn _
rfold-normed c (h ∷ xs) = nn _

-- ★★ the VCode answer's number (`VCode.Arm.ListSum.Answer.Ans.answer-rfold`: `norm (rfold hf (fromℤ c) xs)`) is the fold's value
fold-ans : ∀ {s hf c xs r} → isAdd s ≡ true → FoldR s hf c xs r → norm (rfold hf (lit {int} c) xs) ≡ r
fold-ans {hf = hf} {c} {xs} isa fr =
  trans (cong norm (rfold-hf hf (lit {int} c) xs)) (trans (rfold-normed c xs) (sym (fold-val isa fr)))
