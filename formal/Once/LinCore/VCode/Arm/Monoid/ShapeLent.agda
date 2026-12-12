-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Monoid.ShapeLent — plan 0.159 T3b S6b (D768): ★ THE BORROWED CASE FORM'S SHAPE
-- (`VCode.Compile.Lower.lentFoldFun … (mcase c z)`, its blocks `LentCaseCode`), as `Arm.Monoid.ShapeCase`
-- is the owned one's: its entry closed, its blocks' parameters distinct, its jumps' targets there with
-- their arity, no direct call, no sigop. No name is live across blocks, so every block's scope is its
-- parameters. The names are `wE + i`, read as `Shape.Names.nm i`; the list is the first parameter
-- (`nm 0`), the environment's words after it.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≡ᵇ_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.VCode.Arm.Monoid.ShapeLent (fmt : TargetNum) {FS : FrameSemantics} (bw : Base → ℕ) where

open import Data.Bool.Base using (Bool; true; false; _∧_; _∨_)
open import Data.Bool.ListAction using (all)
open import Data.List using (List; []; _∷_; _++_)
import Data.List
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong₂)
open import Once.CCC.Machine.SMCore using (AbstractInstr)
open import Once.LinCore.Core.FlatTypes using (Lit)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty; module Univ)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; VBlock; module VBlock)
open import Once.LinCore.VCode.Compile.Alloc fmt using (blockAt; lookupL; livesF)
open import Once.LinCore.VCode.Check.Soundness fmt using (uniqB; targetsF; callsF; allIF)
open import Once.LinCore.VCode.Check.DefinedBeforeUse fmt using (Closed; Sub)
open import Once.LinCore.VCode.Shape.Scope fmt using (Sc; BlocksSc; closed-of; ⟨_⟩)
open import Once.LinCore.VCode.Arm.Monoid.Shape fmt {FS} bw using (module Names)
open import Once.LinCore.CoreOpt.Recognise.Monoid fmt using (mcase)
import Once.LinCore.VCode.Compile.Lower
import Once.LinCore.VCode.Emit.Vop

private
  orL : ∀ a {b} → a ∨ false ≡ true → a ∨ b ≡ true
  orL true  _ = refl
  orL false ()

  -- the first name is among the names it heads
  sub-hd : ∀ x ys → Sub (x ∷ []) (x ∷ ys)
  sub-hd x ys n m = orL (n ≡ᵇ x) m

module LentCase (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) where
  open Once.LinCore.VCode.Compile.Lower.Lowering fmt bw U ncty using (lentFoldFun)

  module At (j wE : ℕ) where
    open Names wE

    F : Bool → Bool → VFun ℕ
    F c z = lentFoldFun j wE (mcase c z)

    -- no name live across blocks
    S₀ : ℕ → List ℕ
    S₀ _ = []

    sc-entry : ∀ c z → Sc S₀ (VFun.params (F c z)) (VFun.entry (F c z))
    sc-entry c z = ⟨ sub-hd wE (Data.List.upTo wE) ⟩ , ⟨ (λ _ ()) ⟩

    -- ★ the blocks: the head, the cons, the next node, the nil, the zero
    blk : ∀ l c z {b} → blockAt (VFun.blocks (F c z)) l ≡ just b → Sc S₀ (VBlock.params b ++ S₀ l) (VBlock.body b)
    blk 0 c z refl = mn 1 (1 ∷ []) refl , (⟨ (λ _ ()) ⟩ , ⟨ (λ _ ()) ⟩) , (⟨ sb (1 ∷ []) (1 ∷ []) refl ⟩ , ⟨ (λ _ ()) ⟩)
    blk 1 c z refl =
      ⟨ sb (2 ∷ []) (2 ∷ []) refl ⟩
      , (mn 3 (3 ∷ 2 ∷ []) refl
        , (⟨ sb (2 ∷ []) (3 ∷ 2 ∷ []) refl ⟩ , ⟨ (λ _ ()) ⟩)
        , (⟨ sb (2 ∷ []) (3 ∷ 2 ∷ []) refl ⟩ , ⟨ (λ _ ()) ⟩))
    blk 2 c z refl =
      ⟨ sb (4 ∷ []) (4 ∷ []) refl ⟩
      , (mn 5 (5 ∷ 4 ∷ []) refl
        , (⟨ (λ _ ()) ⟩ , ⟨ (λ _ ()) ⟩)
        , (⟨ sb (5 ∷ []) (5 ∷ 4 ∷ []) refl ⟩ , ⟨ (λ _ ()) ⟩))
    blk 3 c z refl = ⟨ (λ _ ()) ⟩ , ⟨ sb (6 ∷ []) (6 ∷ []) refl ⟩
    blk 4 c z refl = ⟨ (λ _ ()) ⟩ , ⟨ sb (8 ∷ []) (8 ∷ 7 ∷ []) refl ⟩
    blk (suc (suc (suc (suc (suc l))))) c z ()

    sc-blocks : ∀ c z → BlocksSc S₀ (VFun.blocks (F c z))
    sc-blocks c z l = blk l c z

    -- ★ closed
    closed : ∀ c z → Closed (lookupL (livesF (F c z))) (F c z)
    closed c z = closed-of (F c z) S₀ (sc-blocks c z) (sc-entry c z)

    -- ★ every block's parameters distinct
    uniq : ∀ c z → all (λ b → uniqB (VBlock.params b)) (VFun.blocks (F c z)) ≡ true
    uniq c z = cong₂ _∧_ (uniq-nm (1 ∷ []))
                 (cong₂ _∧_ (uniq-nm (2 ∷ []))
                   (cong₂ _∧_ (uniq-nm (4 ∷ []))
                     (cong₂ _∧_ (uniq-nm (7 ∷ [])) refl)))

    -- ★ the jumps' targets
    targets : ∀ c z → targetsF (F c z) ≡ true
    targets false false = refl
    targets false true  = refl
    targets true  false = refl
    targets true  true  = refl

    -- ★ no direct call
    calls : ∀ VP c z → callsF VP (F c z) ≡ true
    calls VP false false = refl
    calls VP false true  = refl
    calls VP true  false = refl
    calls VP true  true  = refl

  -- ★ no sigop
  module VopAt (ldConst : ∀ {b} → Lit b → AbstractInstr) (j wE : ℕ) where
    open Once.LinCore.VCode.Emit.Vop.VopShape fmt {FS} ldConst using (vopI)

    allI-lent : ∀ c z → allIF vopI (lentFoldFun j wE (mcase c z)) ≡ true
    allI-lent false false = refl
    allI-lent false true  = refl
    allI-lent true  false = refl
    allI-lent true  true  = refl
