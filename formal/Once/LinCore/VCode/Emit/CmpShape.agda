-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.CmpShape — plan 0.159 (plan 0.165 C1): the comparison the emission
-- branches on, as a SigOp.
--
-- `VCode.Compile.Emit.cmpOfE` reads one shape off a SigOp's body: one
-- comparison `o` of the argument's two `Int` words. `cmp-inv` inverts it
-- (`CmpS`, the body that shape), and `cmp-val` reads the register SigOp's
-- answer on two words there: the 0/1 word `cmp-bit` of the comparison at the
-- target's width, the words the flat machine's `cmpTest` compares.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ)
open import Data.List using (List; []; _∷_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Bool using (true; _∧_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.LinCore.Core.FlatTypes using (Lit)
open import Once.Type using (fits-int; fits-float; fits-in-reg?)
open import Once.Arith.CmpOp using (CmpOp; cmp-bit)
open import Once.Arith.Machine.Shape using (here-int; here-flt; go-fst; go-snd)
open import Once.Arith.Machine.IR using (alit; aflit; ainput; aadd; asub; amul; adiv; amod; aneg; acmp; afcmp; ai2f)
open import Once.SigOp.Info using (SigOpSem; SigOpInfo; mk-info'; blockV; primV; ffiV; callsV; emitsV; haltsV; effect-of; effect)
import Once.Spec.Type
import Once.LinCore.VCode.Compile.Emit

module Once.LinCore.VCode.Emit.CmpShape (fmt : TargetNum) {FS : FrameSemantics} where

open FlatMachine {FS} using (present)

-- the body one comparison of the argument's two words
data CmpS : ∀ {A B} → SigOpSem A B → CmpOp → Set where
  cs : ∀ o → CmpS (blockV (acmp o (ainput (go-fst here-int)) (ainput (go-snd here-int))) refl refl) o

module CmpInv (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps)
              (owner : _) (B : ℕ) (fb : ℕ) (col : ℕ → ℕ) (us : List ℕ) where
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (module InFun; pureE; wordsB; regK; kind)
  open InFun owner B fb col us using (cmpOfE)

  -- ★ the emission's reading, inverted
  cmp-inv : ∀ {A Bt} (s : SigOpSem A Bt) o → cmpOfE s ≡ just o → CmpS s o
  cmp-inv (blockV (acmp o (ainput (go-fst here-int)) (ainput (go-snd here-int))) refl refl) .o refl = cs o

  -- the comparison a register SigOp: pure, its argument words, its answer one register
  cmp-reg : ∀ {A Bt} n (s : SigOpSem A Bt) bA cB o → CmpS s o
          → (pureE (effect (mk-info' n s bA cB)) ∧ wordsB bA ∧ regK (kind cB)) ≡ true
  cmp-reg n _ (Once.Spec.Type.b-* Once.Spec.Type.b-Int Once.Spec.Type.b-Int) Once.Spec.Type.b-Int o (cs .o) = refl

-- ★ the answer on two words: the comparison's 0/1 word at the target's width
cmp-val : ∀ {A Bt} n (s : SigOpSem A Bt) bA cB o → CmpS s o → ∀ (ws : List (StoredValue FS))
        → present (decodeWs bA ws) ≡ true
        → Σ ℕ λ n₁ → Σ ℕ λ n₂ → Σ (List (StoredValue FS)) λ rest → ws ≡ SV-Lit fits-int n₁ ∷ SV-Lit fits-int n₂ ∷ rest
          × rSigopVal (mk-info' n s bA cB) (effect-of s) (fits-in-reg? Bt) (decodeWs bA ws)
            ≡ SV-Lit fits-int (cmp-bit (TargetNum.int-bits (fs-numerics FS)) o n₁ n₂)
cmp-val n _ (Once.Spec.Type.b-* Once.Spec.Type.b-Int Once.Spec.Type.b-Int) Once.Spec.Type.b-Int o (cs .o)
        (SV-Lit fits-int n₁ ∷ SV-Lit fits-int n₂ ∷ rest) pd = n₁ , n₂ , rest , refl , refl
