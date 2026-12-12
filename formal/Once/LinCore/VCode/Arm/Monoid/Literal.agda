-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Monoid.Literal (was `ListSum.Literal`, `VSumLit`, T4b) — plan 0.159 R2b (D702): ★ THE ARM'S LITERAL FACTS ON
-- EVERY MACHINE. With the compiler's literal load (`Compile.Loader.ldConst`) and a
-- base value's word its literal (`Machine.Literals.wordOf`), at the machine's own
-- format (`fmt = fs-numerics`), the literal facts of `VCode.Sim.Step.FoldCall.SumArch`
-- hold generically: the load's answer is the literal's word, it keeps the
-- memory, and the widths agree by definition. What stays per arch is the
-- add's register run (`rx`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ)
import Data.Nat
open import Data.Integer.Base using (ℤ)
open import Data.Bool.Base using (false)
open import Data.List.Base using (List)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi)
open import Once.CCC.Machine.SMCore
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit; int; float)
open import Once.Spec.Numerics using (TargetNum)
open import Once.Spec.Word using (module Width)
open import Once.Type using (fits-int)

module Once.LinCore.VCode.Arm.Monoid.Literal (Mach : FrameSemantics) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax (fs-numerics Mach) using (lit)
open import Once.LinCore.Image.Universe (fs-numerics Mach) bw using (Univ; cty)
open import Once.LinCore.VCode.Syntax (fs-numerics Mach) using (VFun; module Step)
open import Once.LinCore.Machine.Literals Mach bw using (ldConst; wordOf)
open import Once.LinCore.VCode.Arm.Monoid.Loop (fs-numerics Mach) (fs-ffi Mach) bw using (module L)

module LL (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (fr : VFun ℕ → ℕ) (P : List (VFun ℕ)) where
  open Step {Mach} {ℕ} Data.Nat._≟_ ldConst using (Mem; mem; module Mem; run; outOf)
  open L {Mach} U ncty wordOf ldConst fr P using (Kept)

  -- a literal's word: the base value's word of its value
  litW : ∀ {b} → Lit b → StoredValue Mach
  litW v = wordOf (lit v)

  lit-out : ∀ {b} (v : Lit b) m → LocState.halted (Mem.loc m) ≡ false → outOf (run (ldConst v) m) ≡ litW v
  lit-out {int}   z (mem s al) h = refl
  lit-out {float} d (mem s al) h = refl

  lit-kept : ∀ {b} (v : Lit b) m → LocState.halted (Mem.loc m) ≡ false → Kept m (run (ldConst v) m)
  lit-kept {int}   z (mem s al) h = record { k-heap = λ l → refl ; k-al = refl ; k-hlt = h ; k-log = refl ; k-flt = refl ; k-lft = refl }
  lit-kept {float} d (mem s al) h = record { k-heap = λ l → refl ; k-al = refl ; k-hlt = h ; k-log = refl ; k-flt = refl ; k-lft = refl }

  lit-int : ∀ (c : ℤ) → litW {int} c ≡ SV-Lit fits-int (Width.fromℤ (TargetNum.int-bits (fs-numerics Mach)) c)
  lit-int c = refl

  w-int : ∀ (n : ⟦ int ⟧b) → wordOf {int} n ≡ SV-Lit fits-int n
  w-int n = refl
