-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

{-# OPTIONS --guardedness #-}

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.LitSeg — plan 0.159: the program's facts of a literal folded into the register SigOp
-- after it (`vlit d n ⨾ vop s as (r ∷ []) ⨾ c′`), for `VCode.Emit.Step`: the emission's decision taken apart
-- (`regK-inv`), the literal's name dead past the SigOp (`dead`: used once, there, `UsedOnce.dead-seq`), the
-- SigOp's operands within the buffer (`buf`). The two steps are `AssembleLit.LitStep`'s.
------------------------------------------------------------------------

open import Data.Nat using (ℕ; _≤_; _<ᵇ_)
open import Data.Bool using (Bool; true; false; _∧_; _∨_; if_then_else_)
open import Data.List using (List; []; _∷_; length)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Integer using (+_)
import Data.Nat
import Data.Nat.Properties
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; cong; subst; subst₂)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.LinCore.Core.FlatTypes using (Lit; int)

module Once.LinCore.VCode.Emit.LitSeg (fmt : TargetNum) {FS : FrameSemantics} where

import Once.LinCore.VCode.Check.Soundness
import Once.LinCore.VCode.Check.UsedOnce
import Once.LinCore.VCode.Compile.Emit
import Once.LinCore.VCode.Emit.Placed
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; vlit; vop; _⨾_)
open import Once.LinCore.VCode.Compile.Alloc fmt using (memN; lookupL; livesF; paramsOf; loud; module Walk)
open import Once.LinCore.VCode.Emit.Names fmt using (≡ᵇ⇒≡′; refl-ᵇ)
open import Once.LinCore.VCode.Emit.SuspendedCallers fmt {FS} using (module Calls)
open import Once.LinCore.VCode.Emit.Assemble fmt {FS} using (module Assemble)

private
  ∧-l = Once.LinCore.VCode.Check.Soundness.∧-l fmt
  ∧-r = Once.LinCore.VCode.Check.Soundness.∧-r fmt

module LitSegJ (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (VP : List (VFun ℕ)) (k : ℕ) (ro : RegOps) (image : AbstractTrace) where
  open Assemble ldConst fr VP k ro image using (module CE; module CFu)
  open Calls ldConst fr VP k ro image using (FunP; module FunP)
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (sizeC; bufI; countN; usesF)
  private
    module UO = Once.LinCore.VCode.Check.UsedOnce.Gen fmt {FS} ldConst k ro

  -- the register SigOp's decision: one answer, the body inline at the literals seen, the operands placed
  RegK : FunP → List ℕ → Bool → Maybe (AbstractTrace × List ROpnd) → Set
  RegK P rs b M = Σ ℕ λ r → Σ AbstractTrace λ c₀ → Σ (List ROpnd) λ ars → rs ≡ r ∷ [] × b ≡ true × M ≡ just (c₀ , ars)

  regK-inv : ∀ P rs b M → CFu.regK P rs (if b then M else nothing) ≡ true → RegK P rs b M
  regK-inv P (r ∷ [])      true  (just (c₀ , ars)) q = r , c₀ , ars , refl , refl , refl
  regK-inv P (r ∷ [])      true  nothing           ()
  regK-inv P (r ∷ [])      false M                 ()
  regK-inv P []            b     M                 ()
  regK-inv P (r ∷ r′ ∷ rs) b     M                 ()

  module _ (P : FunP) {d n s as rs c′}
           (pos : Once.LinCore.VCode.Emit.Placed.Pos fmt (FunP.fn P) (vlit {b = int} d (+ n) ⨾ vop s as rs ⨾ c′)) where
    private
      fn = FunP.fn P

    dead : (CE.once P d ∧ memN d as ∧ (n <ᵇ 2147483648)) ≡ true → memN d (proj₁ (Walk.walk loud (FunP.LI P) (FunP.Pm P) c′)) ≡ false
    dead cd = subst₂ (λ LI′ Pm′ → memN d (proj₁ (Walk.walk loud LI′ Pm′ c′)) ≡ false) (sym (FunP.liE P)) (sym (FunP.pmE P))
                (UO.H.dead-seq d fn pos
                  (subst (λ u → countN d u ≡ 1) (FunP.usE P) (≡ᵇ⇒≡′ (∧-l {CE.once P d} cd)))
                  (cong (λ b → b ∨ false) (refl-ᵇ d))
                  (∧-l {memN d as} (∧-r {CE.once P d} cd)))

    buf : length as ≤ FunP.B P
    buf = Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m+n (length as) (length rs))
            (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m⊔n (bufI (vop s as rs)) (proj₂ (sizeC c′)))
              (Data.Nat.Properties.≤-trans
                (Once.LinCore.VCode.Emit.Placed.Sizes.code-buf fmt ldConst k ro fn
                  (Once.LinCore.VCode.Emit.Placed.pos-tail fmt {ℕ} {fn} {vlit {b = int} d (+ n)} {vop s as rs ⨾ c′} pos))
                (FunP.fnbuf P)))
