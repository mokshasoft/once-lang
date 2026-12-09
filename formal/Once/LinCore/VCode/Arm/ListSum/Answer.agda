-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.ListSum.Answer (was `VSumAns`, T4b) — plan 0.159 R2b (D659 O2, D668): ★ THE ARM'S
-- ANSWER AS NUMBERS. With the recognised add (`VCode.Arm.ListSum.Add.add-ans`), the
-- loop's accumulator over `Int` heads is `VCode.Arm.ListSum.Reassociate.lfold` (`acc-lfold`),
-- and the nil block's answer is the constant added last, or the
-- accumulator itself at 0 (`nil-ans`). Together with `VCode.Arm.ListSum.Reassociate.reassoc`
-- this gives the call's `Answer` as the image's right fold, modulo `2 ^ bits`.
------------------------------------------------------------------------

open import Data.Nat using (ℕ; zero; suc)
import Data.Nat
open import Data.Integer.Base using (ℤ; +_; -[1+_])
open import Data.Bool.Base using (Bool; true; false)
open import Data.List.Base using (List; []; _∷_; map)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong)
import Relation.Binary.PropositionalEquality
open import Once.Spec.Numerics using (TargetNum; module TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit; int)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.Type using (fits-int)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product.Base using (_,_)
open import Data.Nat.DivMod using (m*n%n≡0; m%n%n≡m%n)
import Once.Spec.Word as OnceWord

module Once.LinCore.VCode.Arm.ListSum.Answer
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (Sig)
open import Once.LinCore.CoreOpt.Rewrite fmt using (isAdd)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module Step)
open import Once.LinCore.VCode.Arm.ListSum.Loop fmt ans bw using (module L)
open import Once.LinCore.VCode.Arm.ListSum.Function fmt ans bw using (module C)
import Once.LinCore.VCode.Arm.ListSum.Add
import Once.LinCore.VCode.Arm.ListSum.Reassociate
import Once.LinCore.VCode.Emit.RegisterSigop

module A {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
         (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W)
  open Once.LinCore.VCode.Emit.RegisterSigop fmt {FS} using (module RegAns)
  open RegAns ldConst using (RegEx; rAns)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; module Mem)
  open L {FS} U ncty wordOf ldConst fr P using (module Arm; argsOf)
  open C {FS} U ncty wordOf ldConst fr P using (module NC)
  open Once.LinCore.VCode.Arm.ListSum.Add fmt {FS} using (bitsF; add-ans)
  open Once.LinCore.VCode.Arm.ListSum.Reassociate bitsF using (addO; lfold; rfold; reassoc; reassoc0)
  open OnceWord.Width bitsF using (fromℤ; norm; modulus; modulus≢0)

  lit : ℕ → W
  lit = SV-Lit fits-int

  module Ans (s : Sig) (sadd : isAdd s ≡ true) (hFirst : Bool) (wE : ℕ) (IntW : W → Set) (fsF : ℕ)
             (rx : ∀ h a m → IntW h → IntW a → LocState.halted (Mem.loc m) ≡ false → AllocState.frame-slots (Mem.alloc m) ≡ fsF
                 → RegEx s (argsOf hFirst h a) m)
             (rint : ∀ h a → IntW h → IntW a → IntW (rAns s (argsOf hFirst h a)))
             (litW : ∀ {b} → Lit b → W)
             (lit-int : ∀ (c : ℤ) → litW {int} c ≡ lit (fromℤ c)) where
    open Arm s hFirst wE IntW fsF rx rint using (accOf)
    open NC s hFirst wE litW using (nilAns)

    -- one add on literals is `addO`, in the algebra's operand order
    add-lit : ∀ h a → rAns s (argsOf hFirst (lit h) (lit a)) ≡ lit (addO hFirst h a)
    add-lit h a = go hFirst
      where
        go : ∀ hf → rAns s (argsOf hf (lit h) (lit a)) ≡ lit (addO hf h a)
        go true  = add-ans ldConst s sadd h a
        go false = add-ans ldConst s sadd a h

    -- ★ the loop's accumulator is the left fold
    acc-lfold : ∀ a xs → accOf (lit a) (map lit xs) ≡ lit (lfold hFirst a xs)
    acc-lfold a []       = refl
    acc-lfold a (x ∷ xs) = trans (cong (λ t → accOf t (map lit xs)) (add-lit x a)) (acc-lfold (addO hFirst x a) xs)

    -- the nil block's answer as a number
    nilW : ℤ → ℕ → ℕ
    nilW (+_ zero) a = a
    {-# CATCHALL #-}
    nilW c         a = addO hFirst (fromℤ c) a

    nil-ans : ∀ c a → nilAns c (lit a) ≡ lit (nilW c a)
    nil-ans (+_ zero)    a = refl
    nil-ans (+_ (suc n)) a = trans (cong (λ t → rAns s (argsOf hFirst t (lit a))) (lit-int (+_ (suc n)))) (add-lit _ a)
    nil-ans -[1+ n ]     a = trans (cong (λ t → rAns s (argsOf hFirst t (lit a))) (lit-int -[1+ n ])) (add-lit _ a)

    -- ★★ the call's answer (`VCode.Arm.ListSum.Function.Call.Answer`) on `Int` heads, as a number
    answer : ∀ c xs → nilAns c (accOf (litW {int} (+_ zero)) (map lit xs)) ≡ lit (nilW c (lfold hFirst (fromℤ (+_ zero)) xs))
    answer c xs = trans (cong (λ t → nilAns c (accOf t (map lit xs))) (lit-int (+_ zero)))
                        (trans (cong (nilAns c) (acc-lfold (fromℤ (+_ zero)) xs)) (nil-ans c _))

    private
      z0 : fromℤ (+_ zero) ≡ 0
      z0 = m*n%n≡0 0 modulus

    -- ★★ O2's number: the call's answer is the image's right fold over the constant, modulo `2 ^ bits`
    answer-rfold : ∀ c xs → norm (nilW c (lfold hFirst (fromℤ (+_ zero)) xs)) ≡ norm (rfold hFirst (fromℤ c) xs)
    answer-rfold (+_ zero) xs = trans (cong (λ t → norm (lfold hFirst t xs)) z0)
                                  (trans (reassoc0 hFirst xs) (cong (λ t → norm (rfold hFirst t xs)) (Relation.Binary.PropositionalEquality.sym z0)))
    answer-rfold (+_ (suc n)) xs = trans (cong (λ t → norm (addO hFirst (fromℤ (+_ (suc n))) (lfold hFirst t xs))) z0) (reassoc hFirst _ xs)
    answer-rfold -[1+ n ] xs     = trans (cong (λ t → norm (addO hFirst (fromℤ -[1+ n ]) (lfold hFirst t xs))) z0) (reassoc hFirst _ xs)

    private
      nn : ∀ x → norm (norm x) ≡ norm x
      nn x = m%n%n≡m%n x modulus

      addO-n : ∀ hf a b → norm (addO hf a b) ≡ addO hf a b
      addO-n true  a b = nn (a Data.Nat.+ b)
      addO-n false a b = nn (b Data.Nat.+ a)

      lfold-n : ∀ a xs → norm a ≡ a → norm (lfold hFirst a xs) ≡ lfold hFirst a xs
      lfold-n a []       e = e
      lfold-n a (x ∷ xs) e = lfold-n (addO hFirst x a) xs (addO-n hFirst x a)

    -- the arm's answer number is a word already
    nilW-normed : ∀ c xs → norm (nilW c (lfold hFirst (fromℤ (+_ zero)) xs)) ≡ nilW c (lfold hFirst (fromℤ (+_ zero)) xs)
    nilW-normed (+_ zero)    xs = lfold-n _ xs (nn 0)
    nilW-normed (+_ (suc n)) xs = addO-n hFirst _ _
    nilW-normed -[1+ n ]     xs = addO-n hFirst _ _

    -- ★★ D697: the call's answer word EXACTLY, given the image's fold value (`VCode.Arm.ListSum.ImageValue.fold-ans`)
    answer-exact : ∀ c xs {r} → norm (rfold hFirst (fromℤ c) xs) ≡ r
                 → nilAns c (accOf (litW {int} (+_ zero)) (map lit xs)) ≡ lit r
    answer-exact c xs e =
      trans (answer c xs) (cong lit (trans (Relation.Binary.PropositionalEquality.sym (nilW-normed c xs)) (trans (answer-rfold c xs) e)))
