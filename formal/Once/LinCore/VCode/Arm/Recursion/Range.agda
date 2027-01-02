-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Recursion.Range — plan 0.159 arm 2 B (R4c): ★ AN INTEGER IS A WORD. `Once.Spec.Word`: "the
-- carrier is ℕ, a value in [0, 2^bits)"; the core keeps it so (an op's answer `norm`ed or `fromℤ`, a literal `fromℤ`, a
-- world's answer read at the target, `Boundary.atTarget`). D823's nil fold (x + 0 = x) is exact only on such a value:
-- so the node's proof reads the binary word ops (`IsBin`: add, subtract, multiply, remainder, either operand order),
-- whose answer is a word when their operands are (`w2-range`), and their meaning (`bin-ret`). (Division and the
-- comparisons are left out: their answers −2^(bits−1) and 1 are words only at a width of at least one bit.)
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; _≡ᵇ_)
open import Data.Bool.Base using (Bool; true; false; if_then_else_; _∧_; _∨_)
open import Data.Maybe.Base using (Maybe; just; nothing; is-just)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers; ret)
open import Once.SigOp.Info using (SigOpSem; SigOpInfo; module SigOpInfo; mk-info'; blockV; primV)
open import Once.Arith.Prim using (p-cmp)
open import Once.Spec.Type using (Int; _*_; b-Int; b-*)
open import Once.Arith.Machine.IR using (MArithIR; ainput; aadd; asub; amul; amod; shape-as-type; numtype-as-type)
open import Once.Arith.Machine.Shape using (shape-int; shape-pair; here-int; go-fst; go-snd)
open import Once.Arith.Type using (NInt)
import Once.Spec.Word
import Data.Nat.DivMod
import Data.Nat.Base

module Once.LinCore.VCode.Arm.Recursion.Range (fmt : TargetNum) (ans : FFIAnswers) where

open import Once.LinCore.Core.Syntax fmt using (Sig; sig; module Sig)
open import Once.LinCore.Core.Meaning fmt ans using (opF)
open import Once.LinCore.VCode.Arm.Monoid.WordOp (TargetNum.int-bits fmt) using (norm-norm; fromℤ-normed)

module W = Once.Spec.Word.Width (TargetNum.int-bits fmt)

-- ★ a word: `norm` keeps it
InR : ℕ → Set
InR u = W.norm u ≡ u

------------------------------------------------------------------------
-- 1. The binary word ops
------------------------------------------------------------------------

data Op2 : Set where
  o-add o-sub o-mul o-mod : Op2

ir2 : ∀ {sh} → Op2 → MArithIR sh NInt → MArithIR sh NInt → MArithIR sh NInt
ir2 o-add = aadd
ir2 o-sub = asub
ir2 o-mul = amul
ir2 o-mod = amod

-- the op's word
w2 : Op2 → ℕ → ℕ → ℕ
w2 o-add a b = a W.⊕ b
w2 o-sub a b = a W.⊖ b
w2 o-mul a b = a W.⊗ b
w2 o-mod a b = a W.%ˢ b

II : _
II = shape-as-type (shape-pair shape-int shape-int)

data IsBin : ∀ {A B} → SigOpSem A B → Set where
  bin-01 : ∀ o → IsBin {II} {numtype-as-type NInt} (blockV {sh = shape-pair shape-int shape-int} (ir2 o (ainput (go-fst here-int)) (ainput (go-snd here-int))) refl refl)
  bin-10 : ∀ o → IsBin {II} {numtype-as-type NInt} (blockV {sh = shape-pair shape-int shape-int} (ir2 o (ainput (go-snd here-int)) (ainput (go-fst here-int))) refl refl)

-- ★ the view: a binary word op's evidence, else none
binView : ∀ {A B} (e : SigOpSem A B) → Maybe (IsBin e)
binView (blockV {n = NInt} (aadd (ainput (go-fst here-int)) (ainput (go-snd here-int))) refl refl) = just (bin-01 o-add)
binView (blockV {n = NInt} (asub (ainput (go-fst here-int)) (ainput (go-snd here-int))) refl refl) = just (bin-01 o-sub)
binView (blockV {n = NInt} (amul (ainput (go-fst here-int)) (ainput (go-snd here-int))) refl refl) = just (bin-01 o-mul)
binView (blockV {n = NInt} (amod (ainput (go-fst here-int)) (ainput (go-snd here-int))) refl refl) = just (bin-01 o-mod)
binView (blockV {n = NInt} (aadd (ainput (go-snd here-int)) (ainput (go-fst here-int))) refl refl) = just (bin-10 o-add)
binView (blockV {n = NInt} (asub (ainput (go-snd here-int)) (ainput (go-fst here-int))) refl refl) = just (bin-10 o-sub)
binView (blockV {n = NInt} (amul (ainput (go-snd here-int)) (ainput (go-fst here-int))) refl refl) = just (bin-10 o-mul)
binView (blockV {n = NInt} (amod (ainput (go-snd here-int)) (ainput (go-fst here-int))) refl refl) = just (bin-10 o-mod)
{-# CATCHALL #-}
binView _ = nothing

-- a sigop that is one
binS : Sig → Bool
binS s = is-just (binView (SigOpInfo.sem (Sig.info s)))

-- (plan 0.159 height B H6) ★ an integer comparison: its operands integers, its answer a truth (a sum: no integer of
-- its own, so no range fact), computed by the compare block (`Lower.cmpOf`, `opCode`'s compare branch)
data IsCmp : ∀ {A B} → SigOpSem A B → Set where
  is-cmp : ∀ o → IsCmp (primV (p-cmp o))

cmpView : ∀ {A B} (e : SigOpSem A B) → Maybe (IsCmp e)
cmpView (primV (p-cmp o)) = just (is-cmp o)
{-# CATCHALL #-}
cmpView _ = nothing

cmpS : Sig → Bool
cmpS s = is-just (cmpView (SigOpInfo.sem (Sig.info s)))

-- a sigop whose operands' integers are words: a binary word op's, a comparison's
rngS : Sig → Bool
rngS s = binS s ∨ cmpS s

-- the op's word at its operands, in their order
binW : ∀ {A B} {e : SigOpSem A B} → IsBin e → ℕ → ℕ → ℕ
binW (bin-01 o) a b = w2 o a b
binW (bin-10 o) a b = w2 o b a

-- ★ its meaning
bin-ret : ∀ n (e : SigOpSem (Int * Int) Int) (ib : IsBin e) (a b : ℕ)
        → opF (sig (mk-info' n e (b-* b-Int b-Int) b-Int)) (a , b) ≡ ret (binW ib a b)
bin-ret n _ (bin-01 o-add) a b = refl
bin-ret n _ (bin-01 o-sub) a b = refl
bin-ret n _ (bin-01 o-mul) a b = refl
bin-ret n _ (bin-01 o-mod) a b = refl
bin-ret n _ (bin-10 o-add) a b = refl
bin-ret n _ (bin-10 o-sub) a b = refl
bin-ret n _ (bin-10 o-mul) a b = refl
bin-ret n _ (bin-10 o-mod) a b = refl

------------------------------------------------------------------------
-- 2. ★ Its answer is a word when its operands are
------------------------------------------------------------------------

private
  if-inR : ∀ c {x y} → InR x → InR y → InR (if c then x else y)
  if-inR true  px py = px
  if-inR false px py = py

-- 0 is a word
zero-inR : InR 0
zero-inR = Data.Nat.DivMod.m<n⇒m%n≡m {{W.modulus≢0}} (Data.Nat.Base.>-nonZero⁻¹ W.modulus {{W.modulus≢0}})

w2-range : ∀ o a b → InR a → InR b → InR (w2 o a b)
w2-range o-add a b _ _ = norm-norm _
w2-range o-sub a b _ _ = norm-norm _
w2-range o-mul a b _ _ = norm-norm _
w2-range o-mod a b ra _ =
  if-inR (b ≡ᵇ 0) ra (if-inR ((a ≡ᵇ W.intMin) ∧ (b ≡ᵇ W.negOne)) zero-inR (fromℤ-normed (W.tmodℤ (W.toℤ a) (W.toℤ b))))

binW-range : ∀ {A B} {e : SigOpSem A B} (ib : IsBin e) a b → InR a → InR b → InR (binW ib a b)
binW-range (bin-01 o) a b ra rb = w2-range o a b ra rb
binW-range (bin-10 o) a b ra rb = w2-range o b a rb ra
