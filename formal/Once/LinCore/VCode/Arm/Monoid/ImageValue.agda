-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Monoid.ImageValue (was `SumFoldVal`, T4b) — plan 0.159 R2b (D659 O2(b), D683): ★ THE
-- RECOGNISED FOLD'S VALUE. A cons layer's value (`FoldR`'s op) is the table entry's op of the head
-- and the folded tail (`Recognise.Table.isOp`), so the fold's value on a list is the entry's
-- monoid's `OrderedFold.rfold` of the constant: what the VCode loop's answer is reassociated to.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ)
open import Data.Bool.Base using (true; false)
open import Data.List.Base using ([]; _∷_; map)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong)
open import Once.Spec.Numerics using (TargetNum; module TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
import Once.IR.Semantics.Trace
open import Once.LinCore.Core.FlatTypes using (Base; int)
open import Once.Spec.Type using (b-Int; b-*)
open import Once.SigOp.Info using (mk-info'; SigOpSem)
import Once.Spec.Type

module Once.LinCore.VCode.Arm.Monoid.ImageValue
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.CoreOpt.Normalise fmt using (sv-op)
open import Once.LinCore.CoreOpt.Recognise.Entry using (Entry; plus)
open import Once.LinCore.CoreOpt.Recognise.Table fmt using (isOp; isOp-inv)
open import Once.LinCore.CoreOpt.IsAdd fmt using (IsAdd; add-01; add-10)
open import Once.LinCore.CoreOpt.NormaliseSound fmt ans bw using (Mt; m-pair; m-var; m-lit; m-op)
open import Once.LinCore.VCode.Arm.Monoid.ImageRun fmt ans bw using (σL; genV; FoldR; f-nil; f-cons)
open import Once.LinCore.CoreOpt.Recognise.MonoidInversion fmt using (GenAt; at-head; at-lit; opArg)
open import Once.LinCore.VCode.Arm.Monoid.WordOp (TargetNum.int-bits fmt) using (op; op-normed; fromℤ-normed; wordMonoid)
import Once.LinCore.VCode.Arm.Monoid.OrderedFold
open import Algebra.Bundles using (CommutativeMonoid)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Once.LinCore.Core.Values fmt bw using (MV)
open import Once.LinCore.Events.Semantics fmt ans bw using (er)
open import Once.Spec.Word using (module Width)
open Width (TargetNum.int-bits fmt) using (_⊕_; norm)
open import Data.Nat.Properties using (+-comm)

private
  ret-inj : ∀ {X : Set} {a b : X} → Once.IR.Semantics.Trace.ret a ≡ Once.IR.Semantics.Trace.ret b → a ≡ b
  ret-inj refl = refl

-- ★ a cons layer's op: the entry's op on the generated operand's and the folded tail's words
cons-val : ∀ o (s : Sig) → isOp o s ≡ true → ∀ {g b} (G : GenAt g b) hf {h a} {w : MV (Bt int)} → Mt (σL h a) (sv-op s (opArg g hf)) (Bt int) w
         → norm (er w) ≡ norm (op o (genV G h) a) × norm (er w) ≡ er w
cons-val plus (sig (mk-info' n e bA cB)) isa G hf {h} {a} mt =
  let q = go e (isOp-inv plus (sig (mk-info' n e bA cB)) isa) bA G hf mt in cong norm q , trans (cong norm q) (trans (op-normed plus (genV G h) a) (sym q))
  where
    go : ∀ {A B} (e : SigOpSem A B) → IsAdd e → (bA : Once.Spec.Type.Base Once.Spec.Type.∅ₖ A) {cB : Once.Spec.Type.Base Once.Spec.Type.∅ₖ B} → ∀ {g b} (G : GenAt g b) hf {h a} {w : MV (Bt int)}
       → Mt (σL h a) (sv-op (sig (mk-info' n e bA cB)) (opArg g hf)) (Bt int) w → er w ≡ genV G h ⊕ a
    go _ add-01 (b-* b-Int b-Int) {b-Int} at-head true (m-op refl (m-pair (m-var refl) (m-var refl)) ey q) = trans q (sym (ret-inj ey))
    go _ add-01 (b-* b-Int b-Int) {b-Int} at-head false (m-op refl (m-pair {x = x₀} {y = x₁} (m-var refl) (m-var refl)) ey q) =
      trans (trans q (sym (ret-inj ey))) (cong norm (+-comm (er x₀) (er x₁)))
    go _ add-10 (b-* b-Int b-Int) {b-Int} at-head true (m-op refl (m-pair {x = x₀} {y = x₁} (m-var refl) (m-var refl)) ey q) =
      trans (trans q (sym (ret-inj ey))) (cong norm (+-comm (er x₁) (er x₀)))
    go _ add-10 (b-* b-Int b-Int) {b-Int} at-head false (m-op refl (m-pair (m-var refl) (m-var refl)) ey q) = trans q (sym (ret-inj ey))
    go _ add-01 (b-* b-Int b-Int) {b-Int} at-lit true (m-op refl (m-pair m-lit (m-var refl)) ey q) = trans q (sym (ret-inj ey))
    go _ add-01 (b-* b-Int b-Int) {b-Int} at-lit false (m-op refl (m-pair {x = x₀} {y = x₁} (m-var refl) m-lit) ey q) =
      trans (trans q (sym (ret-inj ey))) (cong norm (+-comm (er x₀) (er x₁)))
    go _ add-10 (b-* b-Int b-Int) {b-Int} at-lit true (m-op refl (m-pair {x = x₀} {y = x₁} m-lit (m-var refl)) ey q) =
      trans (trans q (sym (ret-inj ey))) (cong norm (+-comm (er x₁) (er x₀)))
    go _ add-10 (b-* b-Int b-Int) {b-Int} at-lit false (m-op refl (m-pair (m-var refl) m-lit) ey q) = trans q (sym (ret-inj ey))

-- ★★ the recognised fold's value on a list: the image's right fold of the constant over the elements' operands,
-- in either operand order, and a word
fold-val : ∀ {o s g b hf c xs r} → isOp o s ≡ true → (G : GenAt g b) → FoldR g s hf c xs r
         → norm r ≡ norm (Once.LinCore.VCode.Arm.Monoid.OrderedFold.rfold (wordMonoid o) hf (lit {int} c) (map (genV G) xs)) × norm r ≡ r
fold-val {o} {c = c} isa G f-nil = refl , fromℤ-normed c
fold-val {o} {s} {hf = hf} isa G (f-cons {h = h} {a = a} fr mt) =
  let (p , q) = cons-val o s isa G hf mt
      private
        module M = CommutativeMonoid (wordMonoid o) using (sym; trans; ∙-congˡ)
  in trans p (M.trans (M.∙-congˡ {genV G h} (proj₁ (fold-val {o} isa G fr))) (M.sym (Once.LinCore.VCode.Arm.Monoid.OrderedFold.addO-∙ (wordMonoid o) hf (genV G h) _))) , q

-- ★★ the VCode answer's number (`VCode.Arm.Monoid.Answer.Ans.answer-rfold`: `norm (rfold hf (fromℤ c) xs)`) is the fold's value
fold-ans : ∀ {o s g b hf c xs r} → isOp o s ≡ true → (G : GenAt g b) → FoldR g s hf c xs r → norm (Once.LinCore.VCode.Arm.Monoid.OrderedFold.rfold (wordMonoid o) hf (lit {int} c) (map (genV G) xs)) ≡ r
fold-ans {o} isa G fr = let (p , q) = fold-val {o} isa G fr in trans (sym p) q
