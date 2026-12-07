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
open import Once.LinCore.EmitRSig fmt {FS} using (module RegAns)

bitsF : ℕ
bitsF = TargetNum.int-bits (fs-numerics FS)

open OnceWord.Width bitsF using (norm; _⊕_)

II : _
II = shape-as-type (shape-pair shape-int shape-int)

-- ★ what the recogniser accepts: the add of the two inputs, head first or accumulator first
data IsAdd : ∀ {A B} → SigOpSem A B → Set where
  add-01 : IsAdd {II} {numtype-as-type NInt} (blockV {sh = shape-pair shape-int shape-int} (aadd (ainput (go-fst here-int)) (ainput (go-snd here-int))) refl refl)
  add-10 : IsAdd {II} {numtype-as-type NInt} (blockV {sh = shape-pair shape-int shape-int} (aadd (ainput (go-snd here-int)) (ainput (go-fst here-int))) refl refl)

isAdd-inv : ∀ {A B} (e : SigOpSem A B) → isAddSem e ≡ true → IsAdd e
isAdd-inv ffiV ()
isAdd-inv callsV ()
isAdd-inv (emitsV _) ()
isAdd-inv (haltsV _) ()
isAdd-inv (primV _) ()
isAdd-inv (blockV {n = NFloat} _ _ _) ()
isAdd-inv (blockV {n = NInt} (alit _) _ _) ()
isAdd-inv (blockV {n = NInt} (ainput _) _ _) ()
isAdd-inv (blockV {n = NInt} (asub _ _) _ _) ()
isAdd-inv (blockV {n = NInt} (amul _ _) _ _) ()
isAdd-inv (blockV {n = NInt} (adiv _ _) _ _) ()
isAdd-inv (blockV {n = NInt} (amod _ _) _ _) ()
isAdd-inv (blockV {n = NInt} (aneg _) _ _) ()
isAdd-inv (blockV {n = NInt} (acmp _ _ _) _ _) ()
isAdd-inv (blockV {n = NInt} (afcmp _ _ _) _ _) ()
isAdd-inv (blockV {n = NInt} (aadd (alit _) _) _ _) ()
isAdd-inv (blockV {n = NInt} (aadd (aadd _ _) _) _ _) ()
isAdd-inv (blockV {n = NInt} (aadd (asub _ _) _) _ _) ()
isAdd-inv (blockV {n = NInt} (aadd (amul _ _) _) _ _) ()
isAdd-inv (blockV {n = NInt} (aadd (adiv _ _) _) _ _) ()
isAdd-inv (blockV {n = NInt} (aadd (amod _ _) _) _ _) ()
isAdd-inv (blockV {n = NInt} (aadd (aneg _) _) _ _) ()
isAdd-inv (blockV {n = NInt} (aadd (acmp _ _ _) _) _ _) ()
isAdd-inv (blockV {n = NInt} (aadd (afcmp _ _ _) _) _ _) ()
isAdd-inv (blockV {n = NInt} (aadd (ainput here-int) _) _ _) ()
isAdd-inv (blockV {n = NInt} (aadd (ainput (go-fst (go-fst _))) _) _ _) ()
isAdd-inv (blockV {n = NInt} (aadd (ainput (go-fst (go-snd _))) _) _ _) ()
isAdd-inv (blockV {n = NInt} (aadd (ainput (go-snd (go-fst _))) _) _ _) ()
isAdd-inv (blockV {n = NInt} (aadd (ainput (go-snd (go-snd _))) _) _ _) ()
isAdd-inv (blockV {n = NInt} (aadd (ainput (go-fst here-int)) r) eA eB) h = inv-r0 r eA eB h
  where
    inv-r0 : ∀ {A B r′} (r : MArithIR (shape-pair shape-int r′) NInt) (eA : A ≡ shape-as-type (shape-pair shape-int r′)) (eB : B ≡ numtype-as-type NInt)
           → isAddSem (blockV (aadd (ainput (go-fst here-int)) r) eA eB) ≡ true → IsAdd (blockV (aadd (ainput (go-fst here-int)) r) eA eB)
    inv-r0 (alit _) _ _ ()
    inv-r0 (aadd _ _) _ _ ()
    inv-r0 (asub _ _) _ _ ()
    inv-r0 (amul _ _) _ _ ()
    inv-r0 (adiv _ _) _ _ ()
    inv-r0 (amod _ _) _ _ ()
    inv-r0 (aneg _) _ _ ()
    inv-r0 (acmp _ _ _) _ _ ()
    inv-r0 (afcmp _ _ _) _ _ ()
    inv-r0 (ainput (go-fst _)) _ _ ()
    inv-r0 (ainput (go-snd (go-fst _))) _ _ ()
    inv-r0 (ainput (go-snd (go-snd _))) _ _ ()
    inv-r0 (ainput (go-snd here-int)) refl refl refl = add-01
isAdd-inv (blockV {n = NInt} (aadd (ainput (go-snd here-int)) r) eA eB) h = inv-r1 r eA eB h
  where
    inv-r1 : ∀ {A B l′} (r : MArithIR (shape-pair l′ shape-int) NInt) (eA : A ≡ shape-as-type (shape-pair l′ shape-int)) (eB : B ≡ numtype-as-type NInt)
           → isAddSem (blockV (aadd (ainput (go-snd here-int)) r) eA eB) ≡ true → IsAdd (blockV (aadd (ainput (go-snd here-int)) r) eA eB)
    inv-r1 (alit _) _ _ ()
    inv-r1 (aadd _ _) _ _ ()
    inv-r1 (asub _ _) _ _ ()
    inv-r1 (amul _ _) _ _ ()
    inv-r1 (adiv _ _) _ _ ()
    inv-r1 (amod _ _) _ _ ()
    inv-r1 (aneg _) _ _ ()
    inv-r1 (acmp _ _ _) _ _ ()
    inv-r1 (afcmp _ _ _) _ _ ()
    inv-r1 (ainput (go-snd _)) _ _ ()
    inv-r1 (ainput (go-fst (go-fst _))) _ _ ()
    inv-r1 (ainput (go-fst (go-snd _))) _ _ ()
    inv-r1 (ainput (go-fst here-int)) refl refl refl = add-10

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
