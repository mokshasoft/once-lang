-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.CoreOpt.IsAdd (was `AddInv`, T4b) — plan 0.159 R2b (D667, D683): ★ WHAT `isAdd`
-- ACCEPTS. `CoreOpt.Rewrite.isAdd s` holds only of the integer add of the two
-- inputs, either order (`IsAdd`, `isAdd-inv`). Shared by the register side
-- (`VCode.Arm.ListSum.Add`) and the core side (`VCode.Arm.ListSum.ImageValue`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Bool.Base using (true)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Once.Spec.Numerics using (TargetNum)
open import Once.SigOp.Info using (SigOpSem; blockV; ffiV; callsV; emitsV; haltsV; primV)
open import Once.Arith.Machine.IR using (MArithIR; alit; ainput; aadd; asub; amul; adiv; amod; aneg; acmp; afcmp; shape-as-type; numtype-as-type)
open import Once.Arith.Machine.Shape using (shape-int; shape-pair; here-int; go-fst; go-snd)
open import Once.Arith.Type using (NInt; NFloat)

module Once.LinCore.CoreOpt.IsAdd (fmt : TargetNum) where

open import Once.LinCore.CoreOpt.Rewrite fmt using (isAddSem)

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

