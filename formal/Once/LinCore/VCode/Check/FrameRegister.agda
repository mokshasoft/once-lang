-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Check.FrameRegister — plan 0.159 step 4a (3d): NO NAME IN THE FRAME'S REGISTER. A function that pushes
-- and has a frame (`Emit.EmitAt.regFramed`, D810) is coloured past that register (`SkipRegister.skip`), so the function's
-- entry sets it without touching a parameter (`Emit.Enter`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.VCode.Check.FrameRegister (fmt : TargetNum) where

open import Data.Nat.Base using (ℕ; suc; _∸_; _<_; _<ᵇ_; s≤s)
open import Data.Nat.Properties using (<ᵇ⇒<; <⇒<ᵇ; <-irrefl; n<1+n)
open import Data.Bool.Base using (true; false; if_then_else_; T)
open import Data.Product.Base using (proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; refl; sym; subst)
open import Once.Spec.Name using (CanonicalName)
open import Once.CCC.Machine.SMCore using (AbstractInstr; RegOps)
open import Once.LinCore.Core.FlatTypes using (Lit)
open import Once.LinCore.VCode.Syntax fmt using (VFun)
open import Once.LinCore.VCode.Compile.SkipRegister using (skip)
import Once.LinCore.VCode.Compile.Emit

-- the colours moved past the register are not it
skip-off : ∀ k c → skip k c ≢ k ∸ 1
skip-off k c = go (c <ᵇ k ∸ 1) refl
  where
    go : ∀ b → (c <ᵇ k ∸ 1) ≡ b → (if b then c else suc c) ≢ k ∸ 1
    go true  e q = <-irrefl q (<ᵇ⇒< c (k ∸ 1) (subst T (sym e) tt))
    go false e q = subst T e (<⇒<ᵇ (subst (c <_) q (n<1+n c)))

module Col (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps) (H : CanonicalName → ℕ) where
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (colA)
  open Once.LinCore.VCode.Compile.Emit.EmitAt fmt ldConst k ro H using (colOf; allocOf; allocF; allocB; regFramed)

  private
    -- (a name of no colour reads 0: the register's number only where it is the one register, `1 < k`)
    zero-off : 1 < k → 0 ≢ k ∸ 1
    zero-off (s≤s (s≤s _)) ()

  opaque
    unfolding allocOf allocF

    -- ★ of a function with a frame register
    off : ∀ f → regFramed f ≡ true → 1 < k → ∀ n → colOf f n ≢ k ∸ 1
    off f q l n = subst (λ b → colA (if b then allocF f else allocB f) n ≢ k ∸ 1) (sym q) (go (proj₁ (allocF f) n <ᵇ proj₂ (allocF f)))
      where
        go : ∀ b → (if b then proj₁ (allocF f) n else 0) ≢ k ∸ 1
        go true  = skip-off k _
        go false = zero-off l
