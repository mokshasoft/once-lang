-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWalk.Env — plan 0.159, the other tree walks W6: ★ A NODE'S TERM'S CODE AT ITS FIELDS. The
-- walk compiles a term over every field's name (`Lowering.envF flds`: field `i` at `flds + i`); an own term
-- (`CoreOpt.Recognise.Tree.own`) has only fields below the node's `n` as variables, so its code is the same over the
-- names of those fields alone (`envB n`: `svCE-own`), whose names are all below `flds + n` (`below-envB`), as
-- `Arm.Recursion.Expr.xrun` asks.
------------------------------------------------------------------------

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _<_; _≤_; _<ᵇ_)
import Data.Nat.Properties
open import Data.Bool.Base using (Bool; true; false; _∧_; _∨_; not; if_then_else_)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.VCode.Arm.TreeWalk.Env (fmt : TargetNum) (bw : Base → ℕ) where

open import Data.List.Membership.Propositional using (_∈_)
open import Once.LinCore.Image.Universe fmt bw using (Univ; module Univ; cty)
open import Once.LinCore.CoreOpt.Normalise fmt using (pureSig; SV; sv-var; sv-lit; sv-unit; sv-pair; sv-op)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (has; own)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.CoreOpt.Rewrite fmt using (isAdd; isMul)

private
  ∧-l : ∀ a {b} → a ∧ b ≡ true → a ≡ true
  ∧-l true  e = refl
  ∧-l false ()

  ∧-r : ∀ a {b} → a ∧ b ≡ true → b ≡ true
  ∧-r true  e = e
  ∧-r false ()

-- ★ the names of the fields below `n`
envB : ℕ → ℕ → ℕ → Maybe ℕ
envB n w i = if i <ᵇ n then just (w + i) else nothing

-- its names are below `w + n`
below-envB : ∀ n w {k x} → envB n w k ≡ just x → x < w + n
below-envB n w {k} {x} e = by (k <ᵇ n) refl e
  where
    by : ∀ b → (k <ᵇ n) ≡ b → (if b then just (w + k) else nothing) ≡ just x → x < w + n
    by true  q refl = Data.Nat.Properties.+-monoʳ-< w (Data.Nat.Properties.<ᵇ⇒< k n (subst Data.Bool.Base.T (sym q) _))
    by false q ()

module EC (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) where
  open Lowering U ncty using (envF; svCE; svCL; svC2; svCat; svOp)

  -- svC2 over equal parts
  c2-cong : ∀ {m m′} b {en en′} → m ≡ m′ → (∀ c → svCE b en c ≡ svCE b en′ c) → svC2 m b en ≡ svC2 m′ b en′
  c2-cong {just (is , as , c)} b refl q = cong (svCat is as) (q c)
  c2-cong {nothing}            b refl q = refl

  mutual
    -- ★ an own term's code over every field's name is its code over those below `n`
    svCE-own : ∀ {ks n} e w c → own ks n e ≡ true → svCE e (envF w) c ≡ svCE e (envB n w) c
    svCE-own {ks} {n} (sv-var i) w c o =
      cong (λ b → Lowering.svVar U ncty b c) (sym (cong (λ t → if t then just (w + i) else nothing) (∧-l (i <ᵇ n) o)))
    svCE-own (sv-lit _) w c o = refl
    svCE-own sv-unit w c o = refl
    svCE-own {ks} {n} (sv-pair a b) w c o =
      c2-cong b (svCE-own a w c (∧-l (own ks n a) o)) (λ c′ → svCE-own b w c′ (∧-r (own ks n a) o))
    svCE-own {ks} {n} (sv-op s a) w c o = cong (svOp s) (svCL-own s a w c (∧-r (pureSig s) o))

    svCL-own : ∀ {ks n} s a w c → own ks n a ≡ true → svCL s a (envF w) c ≡ svCL s a (envB n w) c
    svCL-own {ks} {n} s (sv-pair (sv-lit l) b) w c o =
      cong₂ (λ X Y → if isAdd s ∨ isMul s then X else Y)
            (c2-cong (sv-lit l) (svCE-own b w c (∧-r (own ks n (sv-lit l)) o)) (λ _ → refl))
            (c2-cong b refl (λ c′ → svCE-own b w c′ (∧-r (own ks n (sv-lit l)) o)))
    svCL-own {ks} {n} s (sv-var i) w c o = svCE-own {ks} {n} (sv-var i) w c o
    svCL-own s (sv-lit l) w c o = refl
    svCL-own s sv-unit w c o = refl
    svCL-own {ks} {n} s (sv-pair (sv-var i) b) w c o = svCE-own {ks} {n} (sv-pair (sv-var i) b) w c o
    svCL-own {ks} {n} s (sv-pair sv-unit b) w c o = svCE-own {ks} {n} (sv-pair sv-unit b) w c o
    svCL-own {ks} {n} s (sv-pair (sv-pair a₁ a₂) b) w c o = svCE-own {ks} {n} (sv-pair (sv-pair a₁ a₂) b) w c o
    svCL-own {ks} {n} s (sv-pair (sv-op t a₁) b) w c o = svCE-own {ks} {n} (sv-pair (sv-op t a₁) b) w c o
    svCL-own {ks} {n} s (sv-op t a₁) w c o = svCE-own {ks} {n} (sv-op t a₁) w c o
