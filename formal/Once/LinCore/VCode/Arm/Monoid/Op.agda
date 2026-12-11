-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Monoid.Op (was `ListSum.Add`, `VSumAdd`; T3b S4) — plan 0.159 R2b (D659 O2, D667): ★ A
-- TABLE ENTRY'S REGISTER ANSWER. The register answer (`RegAns.rAns`) of a SigOp that is the entry
-- (`Recognise.Table.isOp`) on two `Int` words is the entry's op on them (`WordOp.op`) at the
-- target's width (`op-ans`); so it keeps words `Int` words (`op-int`), and it is not in memory
-- (`op-nim`).
------------------------------------------------------------------------

open import Data.Nat.Base using (ℕ)
open import Data.Nat.Properties using (+-comm)
open import Data.Bool.Base using (true; false)
open import Data.List.Base using (List; []; _∷_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong)
open import Data.Product.Base using (Σ; _,_)
open import Once.Spec.Numerics using (TargetNum; module TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics)
open import Once.CCC.Machine.SMCore using (StoredValue; SV-Lit; AbstractInstr)
open import Once.CCC.Machine.SMCore using (in-memory?)
open import Once.LinCore.CoreOpt.Recognise.Entry using (Entry; plus)
open import Once.Type using (fits-int)
open import Once.Spec.Type using (b-Int; b-*)
open import Once.LinCore.Core.FlatTypes using (Lit)
open import Once.SigOp.Info using (SigOpSem; mk-info')
import Once.Spec.Word as OnceWord

module Once.LinCore.VCode.Arm.Monoid.Op (fmt : TargetNum) {FS : FrameSemantics} where

open import Once.LinCore.Core.Syntax fmt using (Sig; module Sig; sig)
open import Once.LinCore.CoreOpt.Recognise.Table fmt using (isOp; isOp-inv)
open import Once.LinCore.CoreOpt.IsAdd fmt using (IsAdd; add-01; add-10)
open import Once.LinCore.VCode.Emit.RegisterSigop fmt {FS} using (module RegAns)

bitsF : ℕ
bitsF = TargetNum.int-bits (fs-numerics FS)

open OnceWord.Width bitsF using (norm)
open import Once.LinCore.VCode.Arm.Monoid.WordOp bitsF using (op)

-- ★ an entry's answer is not in memory
op-nim : ∀ e (s : Sig) → isOp e s ≡ true → in-memory? (Sig.sB s) ≡ false
op-nim plus (sig (mk-info' n e bA cB)) h = go e (isOp-inv plus (sig (mk-info' n e bA cB)) h)
  where
    go : ∀ {A B} (e : SigOpSem A B) → IsAdd e → in-memory? B ≡ false
    go _ add-01 = refl
    go _ add-10 = refl

module _ (ldConst : ∀ {b} → Lit b → AbstractInstr) where
  open RegAns ldConst using (rAns)

  lits : ℕ → ℕ → List (StoredValue FS)
  lits x y = SV-Lit fits-int x ∷ SV-Lit fits-int y ∷ []

  -- ★★ AN ENTRY'S ANSWER on two `Int` words: the op of them
  op-ans : ∀ o (s : Sig) → isOp o s ≡ true → ∀ x y → rAns s (lits x y) ≡ SV-Lit fits-int (op o x y)
  op-ans plus (sig (mk-info' n e bA cB)) h x y = go e bA (isOp-inv plus (sig (mk-info' n e bA cB)) h)
    where
      go : ∀ {A B} (e : SigOpSem A B) bA {cB} → IsAdd e → rAns (sig (mk-info' n e bA cB)) (lits x y) ≡ SV-Lit fits-int (op plus x y)
      go _ (b-* b-Int b-Int) add-01 = refl
      go _ (b-* b-Int b-Int) add-10 = cong (λ t → SV-Lit fits-int (norm t)) (+-comm y x)

  -- an `Int` word: a literal at the `Int` fit
  IntW : StoredValue FS → Set
  IntW w = Σ ℕ λ v → w ≡ SV-Lit fits-int v

  -- ★ an entry keeps words `Int` words (the arm's `rint`, either operand order)
  op-int : ∀ o (s : Sig) → isOp o s ≡ true → ∀ {u v} → IntW u → IntW v → IntW (rAns s (u ∷ v ∷ []))
  op-int o s h (x , refl) (y , refl) = op o x y , op-ans o s h x y
