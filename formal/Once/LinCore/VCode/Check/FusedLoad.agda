-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Check.FusedLoad (was `VPvFuse`, T4b) — plan 0.159, D743 item 4 (`pv`): ★ THE FUSED-LOAD
-- CHECK HOLDS OF EVERY FUNCTION (`fz-ok`: `allSF (FzD f) f ≡ true`).
--
-- A load is fused (D635) only when its name `h` has ONE use in the whole
-- function (`once`), in the sigop next. Then `h` is never live after that
-- sigop: count, per code, a fused spot and `h` live at its head — neither
-- more than the code's uses of `h` (`W`). Summed over the function's codes
-- the uses are one and the spot takes it, so no block has `h` live at its
-- head, in any liveness round (`Rounds.keep`), nor after the sigop.
-- Nothing here reads the lowering: the check holds of every `VFun`.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics)

module Once.LinCore.VCode.Check.FusedLoad (fmt : TargetNum) {FS : FrameSemantics} where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; _≡ᵇ_; z≤n; s≤s)
open import Data.Nat.Properties using (≤-trans; ≤-refl; ≤-reflexive; +-mono-≤; +-monoʳ-≤; +-monoˡ-≤; +-assoc; +-comm; +-identityʳ;
  m≤m+n; m≤n+m; m+n≤o⇒m≤o; +-cancelʳ-≤; ≡ᵇ⇒≡)
open import Data.Bool using (Bool; true; false; not; _∧_; _∨_; if_then_else_; T)
open import Data.Bool.ListAction using (all)
open import Data.List.Base using (List; []; _∷_; _++_; foldr; map; length)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.CCC.Machine.SMCore using (AbstractInstr; RegOps)
open import Once.CCC.Label using (EntryId)
open import Once.LinCore.Core.FlatTypes using (Lit)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; VBlock; module VBlock; VCode; VIns; _⨾_; jmp; brt; ret; leave;
  vmov; vld; vst; vaddr; valloc; vfree; vfreec; vlit; vtag; vcode; vop; vnz; vz; vcall; vcallc)
open import Once.LinCore.VCode.Compile.Alloc fmt using (memN; unionN; minusN; useI; defI; loud; module Walk; lookupL; paramsOf; livesF)
open import Once.LinCore.VCode.Check.Soundness fmt using (allS; allSF)
open import Once.LinCore.VCode.Emit.Placed fmt using (Suffix; here; there; BlockIn; bhere; bthere; Pos)
open import Once.LinCore.VCode.Check.LivenessRounds fmt using (stepL; rounds-ind)
open import Once.LinCore.VCode.Emit.Names fmt using (minus-mem; refl-ᵇ)
import Once.LinCore.VCode.Emit.Joint
import Once.LinCore.VCode.Compile.Emit
import Once.LinCore.VCode.Check.UsedOnce

----------------------------------------------------------------------
-- Bool and ℕ facts
----------------------------------------------------------------------

private
  ∧-l : ∀ {a b} → a ∧ b ≡ true → a ≡ true
  ∧-l {true} _ = refl

  ∧-r : ∀ {a b} → a ∧ b ≡ true → b ≡ true
  ∧-r {true} e = e

  ∧-i : ∀ {a b} → a ≡ true → b ≡ true → a ∧ b ≡ true
  ∧-i refl e = e

  ∨-i : ∀ {a} b → a ≡ true → a ∨ b ≡ true
  ∨-i b refl = refl

  ∨-r : ∀ a {b} → b ≡ true → a ∨ b ≡ true
  ∨-r true  _ = refl
  ∨-r false e = e

  t≢f : true ≡ false → ∀ {A : Set} → A
  t≢f ()

  eqb : ∀ {a b} → (a ≡ᵇ b) ≡ true → a ≡ b
  eqb {a} {b} e = ≡ᵇ⇒≡ a b (subst T (sym e) tt)

  pred≤ : ∀ {x y} → suc x ≤ suc y → x ≤ y
  pred≤ (s≤s q) = q

  swap3 : ∀ a b c → a + (b + c) ≡ b + (a + c)
  swap3 a b c = trans (sym (+-assoc a b c)) (trans (cong (_+ c) (+-comm a b)) (+-assoc b a c))

  inner : ∀ a s c l → (a + s) + (c + l) ≡ (a + c) + (s + l)
  inner a s c l = trans (+-assoc a s (c + l)) (trans (cong (a +_) (swap3 s c l)) (sym (+-assoc a c (s + l))))

----------------------------------------------------------------------
-- ★ every position's check, from the check at each position
----------------------------------------------------------------------

allS-suf : ∀ (p : VIns ℕ → VCode ℕ → Bool) {c₀} → (∀ {i c} → Suffix (i ⨾ c) c₀ → p i c ≡ true) → ∀ c → Suffix c c₀ → allS p c ≡ true
allS-suf p q (i ⨾ c)             s = ∧-i (q s) (allS-suf p q c (there s))
allS-suf p q (jmp l as)          s = refl
allS-suf p q (brt t l₀ a₀ l₁ a₁) s = refl
allS-suf p q (ret xs)            s = refl
allS-suf p q leave               s = refl

allS-blocks : ∀ (p : VIns ℕ → VCode ℕ → Bool) (f : VFun ℕ) → (∀ {i c} → Pos f (i ⨾ c) → p i c ≡ true)
            → ∀ bs → (∀ {b} → BlockIn b bs → BlockIn b (VFun.blocks f)) → all (λ b → allS p (VBlock.body b)) bs ≡ true
allS-blocks p f q []       inj = refl
allS-blocks p f q (b ∷ bs) inj =
  ∧-i (allS-suf p (λ s → q (inj₂ (b , inj bhere , s))) (VBlock.body b) here) (allS-blocks p f q bs (λ bi → inj (bthere bi)))

allSF-pos : ∀ (p : VIns ℕ → VCode ℕ → Bool) (f : VFun ℕ) → (∀ {i c} → Pos f (i ⨾ c) → p i c ≡ true) → allSF p f ≡ true
allSF-pos p f q = ∧-i (allS-suf p (λ s → q (inj₁ s)) (VFun.entry f) here) (allS-blocks p f q (VFun.blocks f) (λ bi → bi))

----------------------------------------------------------------------
-- ★ THE COUNT, over an emission's uses
----------------------------------------------------------------------

module Gen (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps) where
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (usesC; usesF; countN; regSig)

  open Once.LinCore.VCode.Check.UsedOnce.Gen fmt {FS} ldConst k ro using (module H)

  ----------------------------------------------------------------------
  -- ★★ THE CHECK, of every function: `allSF (FzD f) f ≡ true` for any emission parameters
  ----------------------------------------------------------------------

  module Fz (owner : EntryId) (B fb : ℕ) (col : ℕ → ℕ) (f : VFun ℕ) where
    private
      module FC = Once.LinCore.VCode.Emit.Joint.FuseCheck fmt {FS} ldConst k ro owner B fb col (usesF f) (lookupL (livesF f)) (paramsOf (VFun.blocks f))
      module FU = Once.LinCore.VCode.Emit.Joint.Fusion fmt {FS} ldConst k ro owner B fb col (usesF f)
      module IF = Once.LinCore.VCode.Compile.Emit.Emit.InFun fmt ldConst k ro owner B fb col (usesF f)

      fz-b : ∀ rs b M → FU.fz rs b M ≡ true → b ≡ true
      fz-b []            b M ()
      fz-b (r ∷ [])      b M e = ∧-l {b} e
      fz-b (r ∷ r′ ∷ rs) b M ()

      vldAt : ∀ h p j s as rs c₁ → Pos f (vld h p j ⨾ vop s as rs ⨾ c₁) → FC.fzDeadI (vld h p j) (vop s as rs ⨾ c₁) ≡ true
      vldAt h p j s as rs c₁ pos = go (FU.fusedAt h p j (vop s as rs ⨾ c₁)) refl
        where
          go : ∀ b → FU.fusedAt h p j (vop s as rs ⨾ c₁) ≡ b → not b ∨ FC.restDead h (vop s as rs ⨾ c₁) ≡ true
          go false _ = refl
          go true  e = cong not (H.dead-seq h f pos (eqb (∧-l {IF.once h} e₃)) (∨-i false (refl-ᵇ h)) (∧-r {IF.once h} e₃))
            where
              e₀ : IF.fuse? h p s as ≡ true
              e₀ = fz-b rs (IF.fuse? h p s as) _ e
              e₃ : IF.once h ∧ memN h as ≡ true
              e₃ = ∧-r {IF.inReg p} (∧-r {regSig s} e₀)

    fzAt : ∀ {i c} → Pos f (i ⨾ c) → FC.fzDeadI i c ≡ true
    fzAt {vmov d s} _ = refl
    fzAt {vld h p j} {vop s as rs ⨾ c₁} pos = vldAt h p j s as rs c₁ pos
    fzAt {vld h p j} {vmov d s ⨾ c} _ = refl
    fzAt {vld h p j} {vld d q i ⨾ c} _ = refl
    fzAt {vld h p j} {vst q i s ⨾ c} _ = refl
    fzAt {vld h p j} {vaddr d q i ⨾ c} _ = refl
    fzAt {vld h p j} {valloc d i ⨾ c} _ = refl
    fzAt {vld h p j} {vfree q i ⨾ c} _ = refl
    fzAt {vld h p j} {vfreec g l i ⨾ c} _ = refl
    fzAt {vld h p j} {vlit d v ⨾ c} _ = refl
    fzAt {vld h p j} {vtag d t ⨾ c} _ = refl
    fzAt {vld h p j} {vcode d ℓ ⨾ c} _ = refl
    fzAt {vld h p j} {vnz d s ⨾ c} _ = refl
    fzAt {vld h p j} {vz d s ⨾ c} _ = refl
    fzAt {vld h p j} {vcall g as rs ⨾ c} _ = refl
    fzAt {vld h p j} {vcallc x w as rs ⨾ c} _ = refl
    fzAt {vld h p j} {jmp l as} _ = refl
    fzAt {vld h p j} {brt t l₀ a₀ l₁ a₁} _ = refl
    fzAt {vld h p j} {ret xs} _ = refl
    fzAt {vld h p j} {leave} _ = refl
    fzAt {vst p j s} _ = refl
    fzAt {vaddr d p j} _ = refl
    fzAt {valloc d j} _ = refl
    fzAt {vfree p j} _ = refl
    fzAt {vfreec g l j} _ = refl
    fzAt {vlit d v} _ = refl
    fzAt {vtag d t} _ = refl
    fzAt {vcode d ℓ} _ = refl
    fzAt {vop s as rs} _ = refl
    fzAt {vnz d s} _ = refl
    fzAt {vz d s} _ = refl
    fzAt {vcall g as rs} _ = refl
    fzAt {vcallc x w as rs} _ = refl

    -- ★ the fused-load check holds of `f`
    fz-ok : allSF FC.fzDeadI f ≡ true
    fz-ok = allSF-pos FC.fzDeadI f fzAt
