-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Apex.OwedMachine (was `VOwedApexM`, T4b) — plan 0.159 R2b: ★ THE MACHINE'S FACTS that
-- `VCode.Sim.Base.Assembly.BB.Owed` asks at the apex, at the instance's constants
-- (`Machine.Literals.ldConst`, `Machine.Literals.wordOf`) on a machine `Mach`, its
-- format the core's (`fmt = fs-numerics Mach`):
--
--   * `o-lit` (D732): the literal load writes the literal's word (`lit-ok`);
--   * `arch`'s arch-free parts (`VCode.Sim.Step.FoldCall.SumArch`): the literals
--     (`VCode.Arm.ListSum.Literal`), an `Int`'s word, the widths agreeing (`bits`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ)
import Data.Nat
open import Data.List.Base using (List)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi)
open import Once.CCC.Machine.SMCore
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; int; float)
open import Once.Spec.Numerics using (TargetNum)
open import Once.Type using (fits-int)

module Once.LinCore.VCode.Apex.OwedMachine (Mach : FrameSemantics) (bw : Base → ℕ) where

open import Once.LinCore.Image.Universe (fs-numerics Mach) bw using (Univ; module Univ; cty)
open import Once.LinCore.VCode.Syntax (fs-numerics Mach) using (VFun; module Step)
open import Once.LinCore.Machine.Literals Mach bw using (ldConst; wordOf)
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Arm.ListSum.Add

module M (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
         (fr : VFun ℕ → ℕ) (Pv : List (VFun ℕ)) where
  open Step {Mach} {ℕ} Data.Nat._≟_ ldConst using (Mem; mem; module Mem; run)
  open Once.LinCore.VCode.Machine.LoadCell.L (fs-numerics Mach) (fs-ffi Mach) bw {Mach} U ncty wordOf ldConst fr Pv using (LitOK)

  -- ★ o-lit (D732): the machine's literal load writes the literal's word, nothing else
  lit-ok : LitOK
  lit-ok {int}   z (mem s al) h = refl
  lit-ok {float} d (mem s al) h = refl

  -- the arm's width is the machine's: the core's format is the machine's
  bits : Once.LinCore.VCode.Arm.ListSum.Add.bitsF (fs-numerics Mach) {Mach} ≡ TargetNum.int-bits (fs-numerics Mach)
  bits = refl

  -- an `Int`'s word is its literal
  w-int : ∀ (n : ⟦ int ⟧b) → wordOf {int} n ≡ SV-Lit fits-int n
  w-int n = refl
