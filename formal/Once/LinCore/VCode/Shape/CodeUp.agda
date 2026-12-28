-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Shape.CodeUp — plan 0.159, the other tree walks, prune B P3e: ★ A CODE'S NAMES ARE FRESH UPWARD.
-- A normal form's code (`Lowering.svCE`) and an in-place write's (`TreeWrite.goW`, `inPlace`) take their names from a
-- counter, and leave it no lower than they found it: so a code begun past the fields' names stays past them (the
-- prune's test at its own names, its waiting child's name above every field), with no run to read it from.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _≤_; _+_)
import Data.Nat.Properties
open import Data.Bool.Base using (Bool; true; false)
open import Data.List using (List; []; _∷_; _++_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.LinCore.Core.FlatTypes using (Base)
open import Data.List.Membership.Propositional using (_∈_)

module Once.LinCore.VCode.Shape.CodeUp (fmt : TargetNum) (bw : Base → ℕ) where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.CoreOpt.Normalise fmt
  using (SV; sv-unit; sv-pair; sv-inl; sv-inr; sv-var; sv-hidden; sv-lit; sv-op; sv-lam1; sv-lamω; sv-lamωᶜ; sv-ct; sv-in; sv-cond; sv-app)
open import Once.LinCore.Core.Syntax fmt using (Sig)
open import Once.LinCore.VCode.Syntax fmt using (VIns)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; freshV)
open import Once.LinCore.Lower fmt bw using (cmpOf)
import Once.Arith.SigOp.Compare
import Once.LinCore.Core.Values
import Once.LinCore.Core.Syntax
open import Once.LinCore.CoreOpt.Rewrite fmt using (isAdd; isMul)

private
  -- (the counter after `n` names)
  freshV-up : ∀ n c → c ≤ proj₂ (freshV n c)
  freshV-up 0             c = Data.Nat.Properties.≤-refl
  freshV-up (Data.Nat.suc n) c = Data.Nat.Properties.≤-trans (Data.Nat.Properties.n≤1+n c) (freshV-up n (Data.Nat.suc c))

  just-inj : ∀ {X : Set} {a b : X} → just a ≡ just b → a ≡ b
  just-inj refl = refl

module CU (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) where
  open Lowering U ncty using (svCE; svCL; svC2; svCat; svOp; svOpC; svVar; opCode; module TreeWrite; module TreeNames; envF)

  private
    R : Set
    R = List (VIns ℕ) × List ℕ × ℕ

    -- the code's end at `c` or past it
    Up : ℕ → Maybe R → Set
    Up c r = ∀ {is vs c′} → r ≡ just (is , vs , c′) → c ≤ c′

    var-up : ∀ m c → Up c (svVar m c)
    var-up (just x) c refl = Data.Nat.Properties.≤-refl
    var-up nothing  c ()

    cat-up : ∀ is as c r → Up c r → Up c (svCat is as r)
    cat-up is as c (just (js , bs , c″)) u refl = u refl
    cat-up is as c nothing u ()

    c2-up : ∀ c r b en → Up c r → (∀ c₁ → Up c₁ (svCE b en c₁)) → Up c (svC2 r b en)
    c2-up c (just (is , as , c₁)) b en u ub q = Data.Nat.Properties.≤-trans (u refl) (cat-up is as c₁ (svCE b en c₁) (ub c₁) q)
    c2-up c nothing b en u ub ()

    op-code-up : ∀ s ns c k → c ≤ proj₂ (proj₂ (opCode s ns c k))
    op-code-up s ns c nothing  = freshV-up (Once.LinCore.Core.Values.wsz fmt bw (Once.LinCore.Core.Syntax.⌜ fmt ⌝ (Once.LinCore.Core.Syntax.scod fmt s))) c
    op-code-up s ns c (just o) = freshV-up 2 c

    op-up : ∀ s c r → Up c r → Up c (svOp s r)
    op-up s c (just (is , as , c₁)) u refl = Data.Nat.Properties.≤-trans (u refl) (op-code-up s as c₁ (cmpOf s))
    op-up s c nothing u ()

    if-up : ∀ c (b : Bool) {x y : Maybe R} → Up c x → Up c y → Up c (Data.Bool.Base.if b then x else y)
    if-up c true  ux uy = ux
    if-up c false ux uy = uy

  -- ★ a normal form's code: its names from `c` on
  mutual
    svCE-up : ∀ e en c → Up c (svCE e en c)
    svCE-up (sv-var n) en c q = var-up (en n) c q
    svCE-up (sv-lit v) en c refl = Data.Nat.Properties.n≤1+n c
    svCE-up sv-unit en c refl = Data.Nat.Properties.≤-refl
    svCE-up (sv-pair a b) en c q = c2-up c (svCE a en c) b en (svCE-up a en c) (λ c₁ → svCE-up b en c₁) q
    svCE-up (sv-op s a) en c q = op-up s c (svCL s a en c) (svCL-up s a en c) q
    svCE-up (sv-inl a0) en c ()
    svCE-up (sv-inr a0) en c ()
    svCE-up sv-hidden en c ()
    svCE-up (sv-lam1 a0 a1 a2) en c ()
    svCE-up (sv-lamω a0 a1 a2) en c ()
    svCE-up (sv-lamωᶜ a0 a1 a2) en c ()
    svCE-up (sv-ct a0) en c ()
    svCE-up (sv-in a0) en c ()
    svCE-up (sv-cond a0 a1 a2) en c ()
    svCE-up (sv-app a0 a1) en c ()

    svCL-up : ∀ s a en c → Up c (svCL s a en c)
    svCL-up s (sv-pair (sv-lit l) b) en c =
      if-up c (isAdd s Data.Bool.Base.∨ isMul s)
        (c2-up c (svCE b en c) (sv-lit l) en (svCE-up b en c) (λ c₁ → svCE-up (sv-lit l) en c₁))
        (c2-up c (svCE (sv-lit l) en c) b en (svCE-up (sv-lit l) en c) (λ c₁ → svCE-up b en c₁))
    svCL-up s sv-unit en c q = svCE-up sv-unit en c q
    svCL-up s (sv-pair sv-unit b) en c q = svCE-up (sv-pair sv-unit b) en c q
    svCL-up s (sv-pair (sv-pair a0 a1) b) en c q = svCE-up (sv-pair (sv-pair a0 a1) b) en c q
    svCL-up s (sv-pair (sv-inl a0) b) en c q = svCE-up (sv-pair (sv-inl a0) b) en c q
    svCL-up s (sv-pair (sv-inr a0) b) en c q = svCE-up (sv-pair (sv-inr a0) b) en c q
    svCL-up s (sv-pair (sv-var a0) b) en c q = svCE-up (sv-pair (sv-var a0) b) en c q
    svCL-up s (sv-pair sv-hidden b) en c q = svCE-up (sv-pair sv-hidden b) en c q
    svCL-up s (sv-pair (sv-op a0 a1) b) en c q = svCE-up (sv-pair (sv-op a0 a1) b) en c q
    svCL-up s (sv-pair (sv-lam1 a0 a1 a2) b) en c q = svCE-up (sv-pair (sv-lam1 a0 a1 a2) b) en c q
    svCL-up s (sv-pair (sv-lamω a0 a1 a2) b) en c q = svCE-up (sv-pair (sv-lamω a0 a1 a2) b) en c q
    svCL-up s (sv-pair (sv-lamωᶜ a0 a1 a2) b) en c q = svCE-up (sv-pair (sv-lamωᶜ a0 a1 a2) b) en c q
    svCL-up s (sv-pair (sv-ct a0) b) en c q = svCE-up (sv-pair (sv-ct a0) b) en c q
    svCL-up s (sv-pair (sv-in a0) b) en c q = svCE-up (sv-pair (sv-in a0) b) en c q
    svCL-up s (sv-pair (sv-cond a0 a1 a2) b) en c q = svCE-up (sv-pair (sv-cond a0 a1 a2) b) en c q
    svCL-up s (sv-pair (sv-app a0 a1) b) en c q = svCE-up (sv-pair (sv-app a0 a1) b) en c q
    svCL-up s (sv-inl a0) en c q = svCE-up (sv-inl a0) en c q
    svCL-up s (sv-inr a0) en c q = svCE-up (sv-inr a0) en c q
    svCL-up s (sv-var a0) en c q = svCE-up (sv-var a0) en c q
    svCL-up s sv-hidden en c q = svCE-up sv-hidden en c q
    svCL-up s (sv-lit a0) en c q = svCE-up (sv-lit a0) en c q
    svCL-up s (sv-op a0 a1) en c q = svCE-up (sv-op a0 a1) en c q
    svCL-up s (sv-lam1 a0 a1 a2) en c q = svCE-up (sv-lam1 a0 a1 a2) en c q
    svCL-up s (sv-lamω a0 a1 a2) en c q = svCE-up (sv-lamω a0 a1 a2) en c q
    svCL-up s (sv-lamωᶜ a0 a1 a2) en c q = svCE-up (sv-lamωᶜ a0 a1 a2) en c q
    svCL-up s (sv-ct a0) en c q = svCE-up (sv-ct a0) en c q
    svCL-up s (sv-in a0) en c q = svCE-up (sv-in a0) en c q
    svCL-up s (sv-cond a0 a1 a2) en c q = svCE-up (sv-cond a0 a1 a2) en c q
    svCL-up s (sv-app a0 a1) en c q = svCE-up (sv-app a0 a1) en c q

  -- ★ an in-place write's code: its names from `c` on
  module W (x wC p : ℕ) (qs : List ℕ) (fs : List SV) where
    open TreeWrite x wC p qs fs using (put; goW; inPlace; changed)
    open TreeNames x using (flds)

    WUp : ℕ → Maybe (List (VIns ℕ) × ℕ) → Set
    WUp c r = ∀ {is c′} → r ≡ just (is , c′) → c ≤ c′

    -- (a code's instructions extended, its counter kept)
    map-up : ∀ c (f : List (VIns ℕ) × ℕ → List (VIns ℕ) × ℕ) → (∀ q → proj₂ (f q) ≡ proj₂ q) → ∀ r → WUp c r → WUp c (Data.Maybe.Base.map f r)
    map-up c f fk (just q) ur e = subst (c ≤_) (trans (sym (fk q)) (cong proj₂ (just-inj e))) (ur refl)
    map-up c f fk nothing ur ()

    put-up : ∀ c₀ i c m k → Up c m → (∀ c₁ → WUp c₁ (k c₁)) → WUp c (put c₀ i m k)
    put-up c₀ i c (just (is , (v ∷ []) , c₁)) k u uk q = Data.Nat.Properties.≤-trans (u refl) (map-up c₁ _ (λ _ → refl) (k c₁) (uk c₁) q)
    put-up c₀ i c (just (is , [] , c₁)) k u uk ()
    put-up c₀ i c (just (is , (v ∷ w ∷ vs) , c₁)) k u uk ()
    put-up c₀ i c nothing k u uk ()

    goW-up : ∀ ws c → WUp c (goW ws c)
    goW-up []             c refl = Data.Nat.Properties.≤-refl
    goW-up ((i , e) ∷ ws) c q = put-up x i c (svCE e (envF flds) c) (goW ws) (svCE-up e (envF flds) c) (goW-up ws) q

    inPlace-up : ∀ have c → WUp c (inPlace have c)
    inPlace-up have c = map-up c _ (λ _ → refl) (goW changed c) (goW-up changed c)
