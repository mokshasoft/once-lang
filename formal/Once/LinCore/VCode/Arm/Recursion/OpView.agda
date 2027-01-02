-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Recursion.OpView — plan 0.159: ★ WHAT AN OP IS, SEEN ONCE. The facts about a single op the
-- expression's run (`Expr.xrun`, `Sunk.xrunP`) reads, kept apart from the run: the target's word add and multiply
-- commute (`add-comm`, `mul-comm`), so a sum's or a product's literal may be moved after the other operand
-- (`swapOp`); a test — an integer comparison whose compare block is a register op — has its compare, its pure block
-- and its truth's words (`TestV`, `testV`). These split an op's signature (its base types' derivations), which is
-- costly to check; here they are checked once.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ)
import Data.Nat
import Data.Nat.Properties
open import Data.Bool.Base using (Bool; true; false; _∧_; _∨_)
open import Data.Maybe.Base using (Maybe; just; nothing)
import Data.Maybe.Base
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Empty using (⊥)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum; module TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers; ret)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit; funit; _f+_)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr)
open import Once.SigOp.Info using (SigOpSem; mk-info'; primV)
open import Once.Spec.Type using (Int; _*_; b-Int; b-*; b-+; b-Unit)
import Once.Spec.Word

module Once.LinCore.VCode.Arm.Recursion.OpView (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (Sig; sig; module Sig; sdom; scod; ⌜_⌝; toF; Bt; _⊗t_; lit)
open import Once.LinCore.Core.Meaning fmt ans using (opF)
open import Once.LinCore.Core.Values fmt bw using (MV; mone; mpair; mbase; minl; minr; mvF)
open import Once.LinCore.Events.Semantics fmt ans bw using (er)
open import Once.LinCore.CoreOpt.Rewrite fmt using (isAdd; isMul; isAddSem; isMulSem)
open import Once.LinCore.CoreOpt.IsAdd fmt using (IsAdd; add-01; add-10; isAdd-inv)
open import Once.LinCore.CoreOpt.IsMul fmt using (IsMul; mul-01; mul-10; isMul-inv)
open import Once.LinCore.Image.Universe fmt bw using (Univ)
open import Once.LinCore.Lower fmt bw using (cmpOf; opSig)
open import Once.LinCore.VCode.Arm.Recursion.Range fmt ans using (cmpS; cmpView; IsCmp; is-cmp)
open import Once.Arith.SigOp.Compare using (CmpAt; int-c)
open import Once.Arith.Prim using (p-cmp)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (module Step)

------------------------------------------------------------------------
-- 1. The word add and multiply commute
------------------------------------------------------------------------

private
  normW : ℕ → ℕ
  normW = Once.Spec.Word.Width.norm (TargetNum.int-bits fmt)

add-comm : ∀ n (e : SigOpSem (Int * Int) Int) → IsAdd e → (a b : ℕ)
         → opF (sig (mk-info' n e (b-* b-Int b-Int) b-Int)) (a , b) ≡ opF (sig (mk-info' n e (b-* b-Int b-Int) b-Int)) (b , a)
add-comm n _ add-01 a b = cong (λ z → ret (normW z)) (Data.Nat.Properties.+-comm a b)
add-comm n _ add-10 a b = cong (λ z → ret (normW z)) (Data.Nat.Properties.+-comm b a)

mul-comm : ∀ n (e : SigOpSem (Int * Int) Int) → IsMul e → (a b : ℕ)
         → opF (sig (mk-info' n e (b-* b-Int b-Int) b-Int)) (a , b) ≡ opF (sig (mk-info' n e (b-* b-Int b-Int) b-Int)) (b , a)
mul-comm n _ mul-01 a b = cong (λ z → ret (normW z)) (Data.Nat.Properties.*-comm a b)
mul-comm n _ mul-10 a b = cong (λ z → ret (normW z)) (Data.Nat.Properties.*-comm b a)

------------------------------------------------------------------------
-- 2. Small facts
------------------------------------------------------------------------

∧₁ : ∀ a {b} → a ∧ b ≡ true → a ≡ true
∧₁ true  _ = refl
∧₁ false ()

∧₂ : ∀ a {b} → a ∧ b ≡ true → b ≡ true
∧₂ true  q = q
∧₂ false ()

------------------------------------------------------------------------
-- 3. An op seen: a swap, a test
------------------------------------------------------------------------

-- (plan 0.159 height B H6) ★ a test: an integer comparison whose compare block is a register op (`opCode`'s compare
-- branch: the block's sigop, then its truth)
module TS {FS : FrameSemantics} (ldConst : ∀ {b} → Lit b → AbstractInstr) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (pureW)

  testS : Sig → Bool
  testS s = cmpS s ∧ pureW (opSig s (cmpOf s))

module OV {FS : FrameSemantics} (U : Univ) (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) where
  open Rel {FS} U wordOf using (VW)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (pureW)
  open TS {FS} ldConst using (testS)

  -- (H6) a truth's words: its value read off the contract's
  res-b : ∀ {B} (eB : ⌜ funit f+ funit ⌝ ≡ B) {w : MV B} {y} → er w ≡ er (subst MV eB (mvF (funit f+ funit) y))
        → ∀ {rd ws} → VW rd (mvF (funit f+ funit) y) ws → VW rd w ws
  res-b refl {minl mone} {inj₁ _} _ v = v
  res-b refl {minr mone} {inj₂ _} _ v = v
  res-b refl {minl _} {inj₂ _} () v
  res-b refl {minr _} {inj₁ _} () v

  -- ★ a sum or a product with its literal moved: the operands as the machine has them, the same answer
  private
    swap-add : ∀ n (e : SigOpSem (Int * Int) Int) → IsAdd e → ∀ {bl} (l : Lit bl) {B}
               (eD : ⌜ sdom (sig (mk-info' n e (b-* b-Int b-Int) b-Int)) ⌝ ≡ Bt bl ⊗t B)
               {x₀ : MV ⌜ sdom (sig (mk-info' n e (b-* b-Int b-Int) b-Int)) ⌝} {xb : MV B}
             → subst MV eD x₀ ≡ mpair (mbase (lit l)) xb → ∀ {y₀} → opF (sig (mk-info' n e (b-* b-Int b-Int) b-Int)) (toF (sdom (sig (mk-info' n e (b-* b-Int b-Int) b-Int))) (er x₀)) ≡ ret y₀
             → Σ (MV ⌜ sdom (sig (mk-info' n e (b-* b-Int b-Int) b-Int)) ⌝) λ x′ → (opF (sig (mk-info' n e (b-* b-Int b-Int) b-Int)) (toF (sdom (sig (mk-info' n e (b-* b-Int b-Int) b-Int))) (er x′)) ≡ ret y₀)
                 × (∀ {rd ws} → VW rd (mpair xb (mbase (lit l))) ws → VW rd x′ ws)
    swap-add n e ia l refl {xb = mbase u} refl eo = mpair (mbase u) (mbase (lit l)) , trans (sym (add-comm n e ia (lit l) u)) eo , λ v → v

    swap-mul : ∀ n (e : SigOpSem (Int * Int) Int) → IsMul e → ∀ {bl} (l : Lit bl) {B}
               (eD : ⌜ sdom (sig (mk-info' n e (b-* b-Int b-Int) b-Int)) ⌝ ≡ Bt bl ⊗t B)
               {x₀ : MV ⌜ sdom (sig (mk-info' n e (b-* b-Int b-Int) b-Int)) ⌝} {xb : MV B}
             → subst MV eD x₀ ≡ mpair (mbase (lit l)) xb → ∀ {y₀} → opF (sig (mk-info' n e (b-* b-Int b-Int) b-Int)) (toF (sdom (sig (mk-info' n e (b-* b-Int b-Int) b-Int))) (er x₀)) ≡ ret y₀
             → Σ (MV ⌜ sdom (sig (mk-info' n e (b-* b-Int b-Int) b-Int)) ⌝) λ x′ → (opF (sig (mk-info' n e (b-* b-Int b-Int) b-Int)) (toF (sdom (sig (mk-info' n e (b-* b-Int b-Int) b-Int))) (er x′)) ≡ ret y₀)
                 × (∀ {rd ws} → VW rd (mpair xb (mbase (lit l))) ws → VW rd x′ ws)
    swap-mul n e im l refl {xb = mbase u} refl eo = mpair (mbase u) (mbase (lit l)) , trans (sym (mul-comm n e im (lit l) u)) eo , λ v → v

    SwapT : Sig → Set
    SwapT s = ∀ {bl} (l : Lit bl) {B} (eD : ⌜ sdom s ⌝ ≡ Bt bl ⊗t B) {x₀ : MV ⌜ sdom s ⌝} {xb : MV B}
            → subst MV eD x₀ ≡ mpair (mbase (lit l)) xb → ∀ {y₀} → opF s (toF (sdom s) (er x₀)) ≡ ret y₀
            → Σ (MV ⌜ sdom s ⌝) λ x′ → (opF s (toF (sdom s) (er x′)) ≡ ret y₀) × (∀ {rd ws} → VW rd (mpair xb (mbase (lit l))) ws → VW rd x′ ws)

    swap-a : ∀ n {A B} (e : SigOpSem A B) bA {cB} → IsAdd e → SwapT (sig (mk-info' n e bA cB))
    swap-a n e (b-* b-Int b-Int) {b-Int} add-01 = swap-add n e add-01
    swap-a n e (b-* b-Int b-Int) {b-Int} add-10 = swap-add n e add-10

    swap-m : ∀ n {A B} (e : SigOpSem A B) bA {cB} → IsMul e → SwapT (sig (mk-info' n e bA cB))
    swap-m n e (b-* b-Int b-Int) {b-Int} mul-01 = swap-mul n e mul-01
    swap-m n e (b-* b-Int b-Int) {b-Int} mul-10 = swap-mul n e mul-10

    swap-by : ∀ n {A B} (e : SigOpSem A B) bA {cB} t → isAddSem e ≡ t
            → (t ∨ isMulSem e) ≡ true → SwapT (sig (mk-info' n e bA cB))
    swap-by n e bA true  qa _ = swap-a n e bA (isAdd-inv e qa)
    swap-by n e bA false _  q = swap-m n e bA (isMul-inv e q)

  swapOp : ∀ s → (isAdd s ∨ isMul s) ≡ true → SwapT s
  swapOp (sig (mk-info' n e bA cB)) q = swap-by n e bA (isAddSem e) refl q

  -- (H6)
  ∨-r : ∀ a {b} → a ≡ false → a ∨ b ≡ true → b ≡ true
  ∨-r false refl q = q

  cmpIs : ∀ {A B} (e : SigOpSem A B) → Data.Maybe.Base.is-just (cmpView e) ≡ true → IsCmp e
  cmpIs e q = by (cmpView e) q
    where
      by : (mc : Maybe (IsCmp e)) → Data.Maybe.Base.is-just mc ≡ true → IsCmp e
      by (just ic) _ = ic
      by nothing ()

  -- (H6) ★ a test seen: its compare, its block pure, its truth's words, not a swap
  record TestV (s : Sig) : Set where
    field
      o   : CmpAt (Sig.sA s)
      ec  : cmpOf s ≡ just o
      pw  : pureW (opSig s (just o)) ≡ true
      nsw : (isAdd s ∨ isMul s) ≡ false
      fv  : ∀ {y₀ B} (eB : ⌜ scod s ⌝ ≡ B) {w : MV B} → er w ≡ er (subst MV eB (mvF (scod s) y₀))
          → ∀ {rd ws} → VW rd (mvF (scod s) y₀) ws → VW rd w ws

  testV′ : ∀ n {A B} (e : SigOpSem A B) bA cB → IsCmp e → testS (sig (mk-info' n e bA cB)) ≡ true → TestV (sig (mk-info' n e bA cB))
  testV′ n _ bA (b-+ b-Unit b-Unit) (is-cmp o) ts = record
    { o = int-c o ; ec = refl ; pw = ∧₂ (cmpS (sig (mk-info' n (primV (p-cmp o)) bA (b-+ b-Unit b-Unit)))) ts ; nsw = refl
    ; fv = λ { refl ew → res-b refl ew } }

  testV : ∀ s → testS s ≡ true → TestV s
  testV (sig (mk-info' n e bA cB)) ts = testV′ n e bA cB (cmpIs e (∧₁ (cmpS (sig (mk-info' n e bA cB))) ts)) ts

  t≢f : true ≡ false → ⊥
  t≢f ()
