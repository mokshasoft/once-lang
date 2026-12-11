-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Monoid.Blocks (was `ListSum.Blocks`, `VSumBlocks`, T4b) — plan 0.159 R2b (D700): ★ THE ARM'S FUNCTION IS
-- THE ONE ITS RUN READS. `VCode.Compile.Lower.monoidFoldFun`'s entry, parameters and four
-- blocks are the code `VCode.Arm.Monoid.Function.Call` takes, block by block. They are equal
-- by computation once the operand order (`hFirst`) and the constant (`c`)
-- are split: VLower's local `args`/`nilEnd` and the loop's `argsOf`/
-- `nilEnd′` are stuck on them differently.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_)
import Data.Nat
open import Data.Integer.Base using (ℤ; +_; -[1+_])
open import Data.Bool.Base using (true; false)
open import Data.List.Base using (List; []; _∷_; _++_; upTo)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit; int)
open import Once.LinCore.CoreOpt.Recognise.Entry using (Entry; plus; unitLit; Gen; g-head; g-lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore

module Once.LinCore.VCode.Arm.Monoid.Blocks
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (Sig)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; vblock; vlit; jmp; vfreec; brt; _⨾_; module Machine)
open import Once.LinCore.CoreOpt.Recognise.Monoid fmt using (mfold)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.VCode.Arm.Monoid.Loop fmt ans bw using (module L)
open import Once.LinCore.VCode.Arm.Monoid.Function fmt ans bw using (module C)

module SB {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W)
  open Lowering U ncty using (monoidFoldFun; genEntry)
  open L {FS} U ncty wordOf ldConst fr P using (module Arm)
  open C {FS} U ncty wordOf ldConst fr P using (module NC; litOf)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (blockAt)

  module _ (j wE wC : ℕ) (c : ℤ) (g : Gen) (s : Sig) where

    sum-entry : ∀ o hf → VFun.entry (monoidFoldFun j wE wC (mfold c g s hf)) ≡ vlit {b = int} (wE + 1) (unitLit o) ⨾ genEntry wE g (jmp 0 (wE + 1 ∷ wE ∷ []))
    sum-entry plus hf = refl

    sum-params : ∀ hf → VFun.params (monoidFoldFun j wE wC (mfold c g s hf)) ≡ upTo wE ++ wE ∷ []
    sum-params hf = refl

    sum-head : ∀ hf → blockAt (VFun.blocks (monoidFoldFun j wE wC (mfold c g s hf)) ) 0
                 ≡ just (vblock (wE + 2 ∷ wE + 3 ∷ []) (brt (wE + 3) 3 (wE + 2 ∷ []) 1 (wE + 2 ∷ wE + 3 ∷ wE + 3 ∷ [])))
    sum-head hf = refl

    sum-cons : ∀ hf (kW : W) (IntW : W → Set) fsF rx rint
             → blockAt (VFun.blocks (monoidFoldFun j wE wC (mfold c g s hf))) 1
               ≡ just (vblock (wE + 4 ∷ wE + 5 ∷ wE + 6 ∷ []) (Arm.consBody s hf wE g kW IntW fsF rx rint))
    sum-cons true  kW IntW fsF rx rint = refl
    sum-cons false kW IntW fsF rx rint = refl

    sum-end : ∀ hf → blockAt (VFun.blocks (monoidFoldFun j wE wC (mfold c g s hf))) 2
                ≡ just (vblock (wE + 10 ∷ wE + 11 ∷ wE + 12 ∷ []) (vfreec (wE + 11) (wE + 12) wC ⨾ jmp 3 (wE + 10 ∷ [])))
    sum-end hf = refl

  sum-nil : ∀ o j wE wC c g s hf (litW : ∀ {b} → Lit b → W)
          → blockAt (VFun.blocks (monoidFoldFun j wE wC (mfold c g s hf))) 3 ≡ just (vblock (wE + 13 ∷ []) (NC.nilEnd′ s hf wE (unitLit o) litW c))
  sum-nil plus j wE wC (+_ zero) g s hf    litW = refl
  sum-nil plus j wE wC (+_ (suc n)) g s true  litW = refl
  sum-nil plus j wE wC (+_ (suc n)) g s false litW = refl
  sum-nil plus j wE wC -[1+ n ] g s true  litW = refl
  sum-nil plus j wE wC -[1+ n ] g s false litW = refl
