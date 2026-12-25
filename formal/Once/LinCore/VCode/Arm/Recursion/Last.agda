-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Recursion.Last — plan 0.159 arm 2 B (R4c): ★ A NODE WORD READ SECOND KEEPS THE VALUE
-- (`TreeRecCode.fieldsLast`): an integer add or multiply whose first operand is a node's word and whose second is not
-- takes them the other way round (so the word's load folds into the op), and the op commutes (`Expr.add-comm`,
-- `mul-comm`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ)
open import Data.Bool.Base using (Bool; true; false; _∧_; _∨_; not; if_then_else_)
open import Data.List.Base using (List)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers; ret)
open import Once.LinCore.Core.FlatTypes using (Base)
open import Once.SigOp.Info using (SigOpSem; mk-info')
open import Once.Spec.Type using (b-Int; b-*)
open import Once.Spec.Name using (CanonicalName)

module Once.LinCore.VCode.Arm.Recursion.Last (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (Sig; sig; sdom; scod; ⌜_⌝; toF; Bt)
open import Once.LinCore.Core.Meaning fmt ans using (opF)
open import Once.LinCore.Core.Values fmt bw using (MV; mbase; mvF)
open import Once.LinCore.Events.Semantics fmt ans bw using (er)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; sv-unit; sv-pair; sv-inl; sv-inr; sv-var; sv-hidden; sv-lit; sv-op;
  sv-lam1; sv-lamω; sv-lamωᶜ; sv-ct; sv-in; sv-cond; sv-app)
open import Once.LinCore.CoreOpt.NormaliseSound fmt ans bw using (Mt; Asg; m-unit; m-pair; m-inl; m-inr; m-var; m-hidden; m-app; m-lit; m-op;
  m-lam1; m-lamω; m-lamωᶜ; m-ct; m-in; m-condˡ; m-condʳ)
open import Once.LinCore.CoreOpt.IsAdd fmt using (IsAdd; add-01; add-10; isAdd-inv)
open import Once.LinCore.CoreOpt.IsMul fmt using (IsMul; mul-01; mul-10; isMul-inv)
open import Once.LinCore.CoreOpt.Rewrite fmt using (isAddSem; isMulSem)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.CoreOpt.Recognise.Recursion fmt using (rets)
open import Once.LinCore.VCode.Arm.Recursion.Expr fmt ans bw using (add-comm; mul-comm)
open import Once.LinCore.VCode.Arm.Recursion.Fold0 fmt ans bw using (∧₁)

module FL (σ : Asg) (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (own : Bool) (xT wC w : ℕ) (ks : List ℕ) (g : CanonicalName) (nils nodes : List SV) where
  open Lowering U ncty using (module TreeRecCode)
  module TR = TreeRecCode own xT wC w ks g nils nodes rets

  -- an add or a multiply, its operands the other way round: the same answer
  swapC : ∀ n {A B} (e : SigOpSem A B) bA {cB} → IsAdd e ⊎ IsMul e → ∀ {a b x y B′} {w : MV B′}
        → Mt σ (sv-pair a b) ⌜ sdom (sig (mk-info' n e bA cB)) ⌝ x
        → opF (sig (mk-info' n e bA cB)) (toF (sdom (sig (mk-info' n e bA cB))) (er x)) ≡ ret y
        → (eB : ⌜ scod (sig (mk-info' n e bA cB)) ⌝ ≡ B′) → er w ≡ er (subst MV eB (mvF (scod (sig (mk-info' n e bA cB))) y))
        → Mt σ (sv-op (sig (mk-info' n e bA cB)) (sv-pair b a)) B′ w
  swapC n e (b-* b-Int b-Int) {b-Int} (inj₁ ia) (m-pair {x = mbase u} {y = mbase u₂} da db) eo eB ew =
    m-op eB (m-pair db da) (trans (add-comm n e ia u₂ u) eo) ew
  swapC n e (b-* b-Int b-Int) {b-Int} (inj₂ im) (m-pair {x = mbase u} {y = mbase u₂} da db) eo eB ew =
    m-op eB (m-pair db da) (trans (mul-comm n e im u₂ u) eo) ew

  private
    am : ∀ {A B} (e : SigOpSem A B) → (isAddSem e ∨ isMulSem e) ≡ true → IsAdd e ⊎ IsMul e
    am e q = by (isAddSem e) refl q
      where
        by : ∀ t → isAddSem e ≡ t → (t ∨ isMulSem e) ≡ true → IsAdd e ⊎ IsMul e
        by true  qa _ = inj₁ (isAdd-inv e qa)
        by false qa q′ = inj₂ (isMul-inv e q′)

  mutual
    -- ★★ the swap keeps the value
    fl-mt : ∀ {e A v} → Mt σ e A v → Mt σ (TR.fieldsLast e) A v
    fl-mt (m-op {s = s} {sx = sv-pair a b} eB ma eo ew) = lastOp s eB ma eo ew
    fl-mt (m-op {sx = sv-unit} eB ma eo ew) = m-op eB (fl-mt ma) eo ew
    fl-mt (m-op {sx = sv-inl _} eB ma eo ew) = m-op eB (fl-mt ma) eo ew
    fl-mt (m-op {sx = sv-inr _} eB ma eo ew) = m-op eB (fl-mt ma) eo ew
    fl-mt (m-op {sx = sv-var _} eB ma eo ew) = m-op eB (fl-mt ma) eo ew
    fl-mt (m-op {sx = sv-hidden} eB ma eo ew) = m-op eB (fl-mt ma) eo ew
    fl-mt (m-op {sx = sv-lit _} eB ma eo ew) = m-op eB (fl-mt ma) eo ew
    fl-mt (m-op {sx = sv-op _ _} eB ma eo ew) = m-op eB (fl-mt ma) eo ew
    fl-mt (m-op {sx = sv-lam1 _ _ _} eB ma eo ew) = m-op eB (fl-mt ma) eo ew
    fl-mt (m-op {sx = sv-lamω _ _ _} eB ma eo ew) = m-op eB (fl-mt ma) eo ew
    fl-mt (m-op {sx = sv-lamωᶜ _ _ _} eB ma eo ew) = m-op eB (fl-mt ma) eo ew
    fl-mt (m-op {sx = sv-ct _} eB ma eo ew) = m-op eB (fl-mt ma) eo ew
    fl-mt (m-op {sx = sv-in _} eB ma eo ew) = m-op eB (fl-mt ma) eo ew
    fl-mt (m-op {sx = sv-cond _ _ _} eB ma eo ew) = m-op eB (fl-mt ma) eo ew
    fl-mt (m-op {sx = sv-app _ _} eB ma eo ew) = m-op eB (fl-mt ma) eo ew
    fl-mt (m-pair a b) = m-pair (fl-mt a) (fl-mt b)
    fl-mt m-unit = m-unit
    fl-mt d@(m-inl _) = d
    fl-mt d@(m-inr _) = d
    fl-mt d@(m-var _) = d
    fl-mt m-hidden = m-hidden
    fl-mt m-lit = m-lit
    fl-mt d@(m-lam1 _) = d
    fl-mt d@(m-lamω _) = d
    fl-mt d@(m-lamωᶜ _) = d
    fl-mt d@(m-ct _) = d
    fl-mt d@(m-in _) = d
    fl-mt d@(m-condˡ _ _) = d
    fl-mt d@(m-condʳ _ _) = d
    fl-mt d@(m-app _ _ _) = d

    -- (a pair's operands, each swapped within)
    flP : ∀ {a b D x} → Mt σ (sv-pair a b) D x → Mt σ (sv-pair (TR.fieldsLast a) (TR.fieldsLast b)) D x
    flP (m-pair da db) = m-pair (fl-mt da) (fl-mt db)

    lastOp : ∀ s {a b x y B′} {w : MV B′} (eB : ⌜ scod s ⌝ ≡ B′) → Mt σ (sv-pair a b) ⌜ sdom s ⌝ x
           → opF s (toF (sdom s) (er x)) ≡ ret y → er w ≡ er (subst MV eB (mvF (scod s) y))
           → Mt σ (TR.swapF s (TR.fieldsLast a) (TR.fieldsLast b)) B′ w
    lastOp (sig (mk-info' n e bA cB)) {a} {b} {B′ = B′} {w} eB ma eo ew =
      by ((isAddSem e ∨ isMulSem e) ∧ TR.fieldV (TR.fieldsLast a) ∧ not (TR.fieldV (TR.fieldsLast b))) refl
      where
        s = sig (mk-info' n e bA cB)
        by : ∀ t → ((isAddSem e ∨ isMulSem e) ∧ TR.fieldV (TR.fieldsLast a) ∧ not (TR.fieldV (TR.fieldsLast b))) ≡ t
           → Mt σ (if t then sv-op s (sv-pair (TR.fieldsLast b) (TR.fieldsLast a)) else sv-op s (sv-pair (TR.fieldsLast a) (TR.fieldsLast b))) B′ w
        by true  q = swapC n e bA (am e (∧₁ (isAddSem e ∨ isMulSem e) q)) (flP ma) eo eB ew
        by false q = m-op eB (flP ma) eo ew
