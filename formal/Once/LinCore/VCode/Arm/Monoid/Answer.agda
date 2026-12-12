-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Monoid.Answer (was `ListSum.Answer`, `VSumAns`) — plan 0.159 R2b (D659 O2, D668), T3b S4
-- (D768): ★ THE ARM'S ANSWER AS NUMBERS. With a table entry's op (`VCode.Arm.Monoid.Op.op-ans`), the
-- loop's accumulator over `Int` heads is `OrderedFold.lfold` at the entry's monoid (`acc-lfold`),
-- and the nil block's answer is the constant taken last, or the accumulator itself at the unit
-- (`nilIf-ans`). With `OrderedFold.reassoc` the call's `Answer` is the image's right fold, modulo
-- `2 ^ bits`.
------------------------------------------------------------------------

open import Data.Nat using (ℕ; zero; suc)
import Data.Nat
open import Data.Integer.Base using (ℤ)
import Data.Integer
open import Data.Bool.Base using (Bool; true; false)
open import Data.List.Base using (List; []; _∷_; map)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Once.Spec.Numerics using (TargetNum; module TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit; int)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.Type using (fits-int)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product.Base using (_,_)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no; does)
open import Once.LinCore.CoreOpt.Recognise.Entry using (Entry; unitLit; Gen)
import Once.Spec.Word as OnceWord

module Once.LinCore.VCode.Arm.Monoid.Answer
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (Sig)
open import Once.LinCore.CoreOpt.Recognise.Table fmt using (isOp)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module Step)
open import Once.LinCore.VCode.Arm.Monoid.Loop fmt ans bw using (module L)
open import Once.LinCore.VCode.Arm.Monoid.Function fmt ans bw using (module C)
import Once.LinCore.VCode.Arm.Monoid.Op
import Once.LinCore.VCode.Arm.Monoid.WordOp
import Once.LinCore.VCode.Arm.Monoid.OrderedFold
import Once.LinCore.VCode.Emit.RegisterSigop

module A {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
         (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W)
  open Once.LinCore.VCode.Emit.RegisterSigop fmt {FS} using (module RegAns)
  open RegAns ldConst using (RegEx; rAns)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; module Mem)
  open L {FS} U ncty wordOf ldConst fr P using (module Arm; argsOf)
  open C {FS} U ncty wordOf ldConst fr P using (module NC)
  open Once.LinCore.VCode.Arm.Monoid.Op fmt {FS} using (bitsF; op-ans)
  open Once.LinCore.VCode.Arm.Monoid.WordOp bitsF using (wordMonoid; fromℤ-normed; module Folds)
  open OnceWord.Width bitsF using (fromℤ; norm)

  lit : ℕ → W
  lit = SV-Lit fits-int

  module Ans (o : Entry) (s : Sig) (iso : isOp o s ≡ true) (hFirst : Bool) (wE : ℕ) (g : Gen) (kW : W) (IntW : W → Set) (fsF : ℕ)
             (rx : ∀ h a m → IntW h → IntW a → LocState.halted (Mem.loc m) ≡ false → AllocState.frame-slots (Mem.alloc m) ≡ fsF
                 → RegEx s (argsOf hFirst h a) m)
             (rint : ∀ h a → IntW h → IntW a → IntW (rAns s (argsOf hFirst h a)))
             (litW : ∀ {b} → Lit b → W)
             (lit-int : ∀ (c : ℤ) → litW {int} c ≡ lit (fromℤ c)) where
    open Arm s hFirst wE g kW IntW fsF rx rint using (accOf)
    open NC s hFirst wE (unitLit o) litW using (nilAns; isU; ansIf)
    open Once.LinCore.VCode.Arm.Monoid.OrderedFold (wordMonoid o) using (addO; lfold; rfold; reassoc; reassoc-unit)
    open Folds o using (addO-normed; lfold-normed)

    -- one op on literals is `addO`, in the algebra's operand order
    add-lit : ∀ h a → rAns s (argsOf hFirst (lit h) (lit a)) ≡ lit (addO hFirst h a)
    add-lit h a = go hFirst
      where
        go : ∀ hf → rAns s (argsOf hf (lit h) (lit a)) ≡ lit (addO hf h a)
        go true  = op-ans ldConst o s iso h a
        go false = op-ans ldConst o s iso a h

    -- ★ the loop's accumulator is the left fold
    acc-lfold : ∀ a xs → accOf (lit a) (map lit xs) ≡ lit (lfold hFirst a xs)
    acc-lfold a []       = refl
    acc-lfold a (x ∷ xs) = trans (cong (λ t → accOf t (map lit xs)) (add-lit x a)) (acc-lfold (addO hFirst x a) xs)

    -- the loop's start: the unit's word
    z₀ : ℕ
    z₀ = fromℤ (unitLit o)

    -- the nil block's answer as a number
    nilIfW : Bool → ℤ → ℕ → ℕ
    nilIfW true  c a = a
    nilIfW false c a = addO hFirst (fromℤ c) a

    nilIf-ans : ∀ b c a → ansIf b c (lit a) ≡ lit (nilIfW b c a)
    nilIf-ans true  c a = refl
    nilIf-ans false c a = trans (cong (λ t → rAns s (argsOf hFirst t (lit a))) (lit-int c)) (add-lit _ a)

    nilW : ℤ → ℕ → ℕ
    nilW c = nilIfW (isU c) c

    -- ★★ the call's answer (`VCode.Arm.Monoid.Function.Call.Answer`) on `Int` heads, as a number
    answer : ∀ c xs → nilAns c (accOf (litW {int} (unitLit o)) (map lit xs)) ≡ lit (nilW c (lfold hFirst z₀ xs))
    answer c xs = trans (cong (λ t → nilAns c (accOf t (map lit xs))) (lit-int (unitLit o)))
                        (trans (cong (nilAns c) (acc-lfold z₀ xs)) (nilIf-ans (isU c) c _))

    -- ★★ O2's number: the call's answer is the image's right fold over the constant, modulo `2 ^ bits`
    answer-rfold : ∀ c xs → norm (nilW c (lfold hFirst z₀ xs)) ≡ norm (rfold hFirst (fromℤ c) xs)
    answer-rfold c xs = go (c Data.Integer.≟ unitLit o)
      where
        go : (d : Dec (c ≡ unitLit o)) → norm (nilIfW (does d) c (lfold hFirst z₀ xs)) ≡ norm (rfold hFirst (fromℤ c) xs)
        go (yes refl) = reassoc-unit hFirst xs
        go (no _)     = reassoc hFirst (fromℤ c) xs

    -- the arm's answer number is a word already
    nilW-normed : ∀ c xs → norm (nilW c (lfold hFirst z₀ xs)) ≡ nilW c (lfold hFirst z₀ xs)
    nilW-normed c xs = go (isU c)
      where
        go : ∀ b → norm (nilIfW b c (lfold hFirst z₀ xs)) ≡ nilIfW b c (lfold hFirst z₀ xs)
        go true  = lfold-normed hFirst z₀ xs (fromℤ-normed (unitLit o))
        go false = addO-normed hFirst (fromℤ c) _

    -- ★★ D697: the call's answer word EXACTLY, given the image's fold value (`VCode.Arm.Monoid.ImageValue.fold-ans`)
    answer-exact : ∀ c xs {r} → norm (rfold hFirst (fromℤ c) xs) ≡ r
                 → nilAns c (accOf (litW {int} (unitLit o)) (map lit xs)) ≡ lit r
    answer-exact c xs e =
      trans (answer c xs) (cong lit (trans (sym (nilW-normed c xs)) (trans (answer-rfold c xs) e)))
