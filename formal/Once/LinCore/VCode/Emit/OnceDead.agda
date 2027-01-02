{-# OPTIONS --guardedness #-}

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.OnceDead:
-- Plan 0.159: a name used once is dead after its use, for the running function (`VCode.Check.UsedOnce` at
-- `SuspendedCallers.FunP`'s tables). What every fold of the emission asks of the name it does not write:
-- past the instruction that uses it, and in both arms of the branch that tests it.
------------------------------------------------------------------------

import Once.Spec.Name
open import Data.Nat using (ℕ)
open import Data.Bool using (Bool; true; false; if_then_else_; _∨_)
open import Data.List using (List; []; _∷_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; cong; subst; subst₂)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.LinCore.Core.FlatTypes using (Lit)

module Once.LinCore.VCode.Emit.OnceDead (fmt : TargetNum) {FS : FrameSemantics} where

import Once.LinCore.VCode.Check.UsedOnce
import Once.LinCore.VCode.Compile.Emit
open import Once.LinCore.VCode.Emit.Placed fmt using (Pos)
open import Once.LinCore.VCode.Syntax fmt using (VFun; brt; _⨾_)
open import Once.LinCore.VCode.Compile.Alloc fmt using (memN; useI; defI; none; module Walk)
open import Once.LinCore.VCode.Emit.Names fmt using (≡ᵇ⇒≡′; refl-ᵇ)
open import Once.LinCore.VCode.Emit.SuspendedCallers fmt {FS} using (module Calls)
open import Once.LinCore.VCode.Emit.Assemble fmt {FS} using (module Assemble)

-- a name is in its own singleton
self : ∀ n → memN n (n ∷ []) ≡ true
self n = cong (λ b → b ∨ false) (refl-ᵇ n)

module OnceDeadJ (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (VP : List (VFun ℕ)) (k : ℕ) (ro : RegOps) (H : Once.Spec.Name.CanonicalName → ℕ) (image : AbstractTrace) where
  open Assemble ldConst fr VP k ro H image using (module CE)
  open Calls ldConst fr VP k ro H image using (FunP; module FunP)
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (countN; usesF)
  private
    module UO = Once.LinCore.VCode.Check.UsedOnce.Gen fmt {FS} ldConst k ro using (module H)

  module _ (P : FunP) {h : ℕ} (on : CE.once P h ≡ true) where
    private
      cnt : countN h (usesF (FunP.fn P)) ≡ 1
      cnt = subst (λ u → countN h u ≡ 1) (FunP.usE P) (≡ᵇ⇒≡′ on)

    -- past the instruction that uses it
    dead-past : ∀ {i i′ c} → Pos (FunP.fn P) (i ⨾ i′ ⨾ c) → memN h (defI i) ≡ true → memN h (useI i′) ≡ true
              → memN h (proj₁ (Walk.walk none (FunP.LI P) (FunP.Pm P) c)) ≡ false
    dead-past {c = c} pos d u =
      subst₂ (λ LI′ Pm′ → memN h (proj₁ (Walk.walk none LI′ Pm′ c)) ≡ false) (sym (FunP.liE P)) (sym (FunP.pmE P))
             (UO.H.dead-seq h (FunP.fn P) pos cnt d u)

    -- in both arms of the branch that tests it
    dead-arms : ∀ {i l₀ a₀ l₁ a₁} → Pos (FunP.fn P) (i ⨾ brt h l₀ a₀ l₁ a₁) → memN h (defI i) ≡ true
              → ∀ b → memN h (Walk.jlive none (FunP.LI P) (FunP.Pm P) (if b then l₀ else l₁) (if b then a₀ else a₁)) ≡ false
    dead-arms {l₀ = l₀} {a₀} {l₁} {a₁} pos d = by
      where
        D = UO.H.dead-brt h (FunP.fn P) pos cnt d
        tr : ∀ l a → _ → memN h (Walk.jlive none (FunP.LI P) (FunP.Pm P) l a) ≡ false
        tr l a q = subst₂ (λ LI′ Pm′ → memN h (Walk.jlive none LI′ Pm′ l a) ≡ false) (sym (FunP.liE P)) (sym (FunP.pmE P)) q
        by : ∀ b → memN h (Walk.jlive none (FunP.LI P) (FunP.Pm P) (if b then l₀ else l₁) (if b then a₀ else a₁)) ≡ false
        by true  = tr l₀ a₀ (proj₁ D)
        by false = tr l₁ a₁ (proj₂ D)
