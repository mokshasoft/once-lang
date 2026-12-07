-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VSumAdd — plan 0.159 R2b (D659 O2, D667): ★ THE RECOGNISED
-- ADD IS THE WORD ADD. `CoreOpt.isAdd s` holds only of the integer add of
-- the two inputs, either order (`IsAdd`, `isAdd-inv`). The register answer
-- (`RegAns.rAns`) of such a SigOp on two `Int` words is their wrapping sum
-- at the target's width (`add-ans`). This connects the arm's add facts
-- to `VSumArith`'s reassociation.
------------------------------------------------------------------------

open import Data.Nat using (ℕ)
import Data.Nat
open import Data.Nat.Properties using (+-comm)
open import Data.Bool using (Bool; true; false)
open import Data.List using (List; []; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; trans)
open import Data.Product using (Σ; _,_)
open import Once.Spec.Numerics using (TargetNum; module TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics)
open import Once.CCC.Machine.SMCore using (StoredValue; SV-Lit; AbstractInstr)
open import Once.Type using (fits-int)
open import Once.Spec.Type using (b-Int; b-*)
open import Once.LinCore.Flat using (Lit)
open import Once.SigOp.Info using (SigOpSem; blockV; ffiV; callsV; emitsV; haltsV; primV; mk-info')
open import Once.Arith.Machine.IR using (MArithIR; alit; aflit; ainput; aadd; asub; amul; adiv; amod; aneg; ai2f; acmp; afcmp; shape-as-type; numtype-as-type)
open import Once.Arith.Machine.Shape using (shape-int; shape-pair; here-int; go-fst; go-snd)
open import Once.Arith.Type using (NInt; NFloat)
import Once.Spec.Word as OnceWord

module Once.LinCore.VSumAdd (fmt : TargetNum) {FS : FrameSemantics} where

open import Once.LinCore.Core fmt using (Sig; sig)
open import Once.LinCore.CoreOpt fmt using (isAdd; isAddSem)
open import Once.LinCore.AddInv fmt using (IsAdd; add-01; add-10; isAdd-inv)
open import Once.LinCore.EmitRSig fmt {FS} using (module RegAns)

bitsF : ℕ
bitsF = TargetNum.int-bits (fs-numerics FS)

open OnceWord.Width bitsF using (norm; _⊕_)

module _ (ldConst : ∀ {b} → Lit b → AbstractInstr) where
  open RegAns ldConst using (rAns)

  lits : ℕ → ℕ → List (StoredValue FS)
  lits x y = SV-Lit fits-int x ∷ SV-Lit fits-int y ∷ []

  -- ★★ THE RECOGNISED ADD'S ANSWER on two `Int` words: their wrapping sum
  add-ans : ∀ (s : Sig) → isAdd s ≡ true → ∀ x y → rAns s (lits x y) ≡ SV-Lit fits-int (x ⊕ y)
  add-ans (sig (mk-info' n e bA cB)) h x y = go e bA (isAdd-inv e h)
    where
      go : ∀ {A B} (e : SigOpSem A B) bA {cB} → IsAdd e → rAns (sig (mk-info' n e bA cB)) (lits x y) ≡ SV-Lit fits-int (x ⊕ y)
      go _ (b-* b-Int b-Int) add-01 = refl
      go _ (b-* b-Int b-Int) add-10 = cong (λ t → SV-Lit fits-int (norm t)) (+-comm y x)

  -- an `Int` word: a literal at the `Int` fit
  IntW : StoredValue FS → Set
  IntW w = Σ ℕ λ v → w ≡ SV-Lit fits-int v

  -- ★ the add keeps words `Int` words (the arm's `rint`, either operand order)
  add-int : ∀ (s : Sig) → isAdd s ≡ true → ∀ {u v} → IntW u → IntW v → IntW (rAns s (u ∷ v ∷ []))
  add-int s h (x , refl) (y , refl) = x ⊕ y , add-ans s h x y
