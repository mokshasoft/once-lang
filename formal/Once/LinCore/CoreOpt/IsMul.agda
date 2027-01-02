-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.CoreOpt.IsMul — plan 0.159 arm 2 B (R4d): ★ WHAT `isMul` ACCEPTS, as `CoreOpt.IsAdd` for the add.
-- `CoreOpt.Rewrite.isMul s` holds only of the integer multiply of the two inputs, either order (`IsMul`,
-- `isMul-inv`). Read where a product's literal operand is moved after the other (`Lowering.svCL`): the multiply
-- commutes (`Arm.Recursion.Expr`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Bool.Base using (true)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Once.Spec.Numerics using (TargetNum)
open import Once.SigOp.Info using (SigOpSem; blockV; ffiV; callsV; emitsV; haltsV; primV)
open import Once.Arith.Machine.IR using (MArithIR; alit; ainput; amul; asub; aadd; adiv; amod; aneg; acmp; afcmp; shape-as-type; numtype-as-type)
open import Once.Arith.Machine.Shape using (shape-int; shape-pair; here-int; go-fst; go-snd)
open import Once.Arith.Type using (NInt; NFloat)

module Once.LinCore.CoreOpt.IsMul (fmt : TargetNum) where

open import Once.LinCore.CoreOpt.Rewrite fmt using (isMulSem)

II : _
II = shape-as-type (shape-pair shape-int shape-int)

-- ★ what the recogniser accepts: the add of the two inputs, head first or accumulator first
data IsMul : ∀ {A B} → SigOpSem A B → Set where
  mul-01 : IsMul {II} {numtype-as-type NInt} (blockV {sh = shape-pair shape-int shape-int} (amul (ainput (go-fst here-int)) (ainput (go-snd here-int))) refl refl)
  mul-10 : IsMul {II} {numtype-as-type NInt} (blockV {sh = shape-pair shape-int shape-int} (amul (ainput (go-snd here-int)) (ainput (go-fst here-int))) refl refl)

isMul-inv : ∀ {A B} (e : SigOpSem A B) → isMulSem e ≡ true → IsMul e
isMul-inv ffiV ()
isMul-inv callsV ()
isMul-inv (emitsV _) ()
isMul-inv (haltsV _) ()
isMul-inv (primV _) ()
isMul-inv (blockV {n = NFloat} _ _ _) ()
isMul-inv (blockV {n = NInt} (alit _) _ _) ()
isMul-inv (blockV {n = NInt} (ainput _) _ _) ()
isMul-inv (blockV {n = NInt} (asub _ _) _ _) ()
isMul-inv (blockV {n = NInt} (aadd _ _) _ _) ()
isMul-inv (blockV {n = NInt} (adiv _ _) _ _) ()
isMul-inv (blockV {n = NInt} (amod _ _) _ _) ()
isMul-inv (blockV {n = NInt} (aneg _) _ _) ()
isMul-inv (blockV {n = NInt} (acmp _ _ _) _ _) ()
isMul-inv (blockV {n = NInt} (afcmp _ _ _) _ _) ()
isMul-inv (blockV {n = NInt} (amul (alit _) _) _ _) ()
isMul-inv (blockV {n = NInt} (amul (amul _ _) _) _ _) ()
isMul-inv (blockV {n = NInt} (amul (asub _ _) _) _ _) ()
isMul-inv (blockV {n = NInt} (amul (aadd _ _) _) _ _) ()
isMul-inv (blockV {n = NInt} (amul (adiv _ _) _) _ _) ()
isMul-inv (blockV {n = NInt} (amul (amod _ _) _) _ _) ()
isMul-inv (blockV {n = NInt} (amul (aneg _) _) _ _) ()
isMul-inv (blockV {n = NInt} (amul (acmp _ _ _) _) _ _) ()
isMul-inv (blockV {n = NInt} (amul (afcmp _ _ _) _) _ _) ()
isMul-inv (blockV {n = NInt} (amul (ainput here-int) _) _ _) ()
isMul-inv (blockV {n = NInt} (amul (ainput (go-fst (go-fst _))) _) _ _) ()
isMul-inv (blockV {n = NInt} (amul (ainput (go-fst (go-snd _))) _) _ _) ()
isMul-inv (blockV {n = NInt} (amul (ainput (go-snd (go-fst _))) _) _ _) ()
isMul-inv (blockV {n = NInt} (amul (ainput (go-snd (go-snd _))) _) _ _) ()
isMul-inv (blockV {n = NInt} (amul (ainput (go-fst here-int)) r) eA eB) h = inv-r0 r eA eB h
  where
    inv-r0 : ∀ {A B r′} (r : MArithIR (shape-pair shape-int r′) NInt) (eA : A ≡ shape-as-type (shape-pair shape-int r′)) (eB : B ≡ numtype-as-type NInt)
           → isMulSem (blockV (amul (ainput (go-fst here-int)) r) eA eB) ≡ true → IsMul (blockV (amul (ainput (go-fst here-int)) r) eA eB)
    inv-r0 (alit _) _ _ ()
    inv-r0 (amul _ _) _ _ ()
    inv-r0 (asub _ _) _ _ ()
    inv-r0 (aadd _ _) _ _ ()
    inv-r0 (adiv _ _) _ _ ()
    inv-r0 (amod _ _) _ _ ()
    inv-r0 (aneg _) _ _ ()
    inv-r0 (acmp _ _ _) _ _ ()
    inv-r0 (afcmp _ _ _) _ _ ()
    inv-r0 (ainput (go-fst _)) _ _ ()
    inv-r0 (ainput (go-snd (go-fst _))) _ _ ()
    inv-r0 (ainput (go-snd (go-snd _))) _ _ ()
    inv-r0 (ainput (go-snd here-int)) refl refl refl = mul-01
isMul-inv (blockV {n = NInt} (amul (ainput (go-snd here-int)) r) eA eB) h = inv-r1 r eA eB h
  where
    inv-r1 : ∀ {A B l′} (r : MArithIR (shape-pair l′ shape-int) NInt) (eA : A ≡ shape-as-type (shape-pair l′ shape-int)) (eB : B ≡ numtype-as-type NInt)
           → isMulSem (blockV (amul (ainput (go-snd here-int)) r) eA eB) ≡ true → IsMul (blockV (amul (ainput (go-snd here-int)) r) eA eB)
    inv-r1 (alit _) _ _ ()
    inv-r1 (amul _ _) _ _ ()
    inv-r1 (asub _ _) _ _ ()
    inv-r1 (aadd _ _) _ _ ()
    inv-r1 (adiv _ _) _ _ ()
    inv-r1 (amod _ _) _ _ ()
    inv-r1 (aneg _) _ _ ()
    inv-r1 (acmp _ _ _) _ _ ()
    inv-r1 (afcmp _ _ _) _ _ ()
    inv-r1 (ainput (go-snd _)) _ _ ()
    inv-r1 (ainput (go-fst (go-fst _))) _ _ ()
    inv-r1 (ainput (go-fst (go-snd _))) _ _ ()
    inv-r1 (ainput (go-fst here-int)) refl refl refl = mul-10

