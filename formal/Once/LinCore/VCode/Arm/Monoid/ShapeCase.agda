-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Monoid.ShapeCase — plan 0.159 T3b S6a (D768): ★ THE DRAIN ARM'S SHAPE
-- (`VCode.Compile.Lower.caseFoldFun`), as `Arm.Monoid.Shape.Sum` is the op form's: its entry closed,
-- its blocks' parameters distinct, its jumps' targets there with their arity, no direct call, no
-- sigop. No name is live across blocks (each block's parameters are all it reads), so every
-- block's scope is its parameters. The names are `wE + i`, read as `Shape.Names.nm i`.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.VCode.Arm.Monoid.ShapeCase (fmt : TargetNum) {FS : FrameSemantics} (bw : Base → ℕ) where

open import Data.Bool.Base using (Bool; true; false; _∧_)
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
open import Once.LinCore.VCode.Check.DefinedBeforeUse fmt using (Closed)
open import Once.LinCore.VCode.Shape.Scope fmt using (Sc; BlocksSc; closed-of; ⟨_⟩; sub-++ʳ)
open import Once.LinCore.VCode.Arm.Monoid.Shape fmt {FS} bw using (module Names)
import Once.LinCore.VCode.Compile.Lower
import Once.LinCore.VCode.Emit.Vop

module Case (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) where
  open Once.LinCore.VCode.Compile.Lower.Lowering fmt bw U ncty using (caseFoldFun)

  module At (j wE wC : ℕ) where
    open Names wE

    F : Bool → Bool → VFun ℕ
    F c z = caseFoldFun j wE wC c z

    -- no name live across blocks
    S₀ : ℕ → List ℕ
    S₀ _ = []

    sc-entry : ∀ c z → Sc S₀ (VFun.params (F c z)) (VFun.entry (F c z))
    sc-entry c z = ⟨ sub-++ʳ (Data.List.upTo wE) ⟩ , ⟨ (λ _ ()) ⟩

    -- ★ the blocks: the head, the cons, the unit's side, the end without a zero, the drain, the end at one, the nil
    blk : ∀ l c z {b} → blockAt (VFun.blocks (F c z)) l ≡ just b → Sc S₀ (VBlock.params b ++ S₀ l) (VBlock.body b)
    blk 0 c z refl = mn 1 (1 ∷ []) refl , (⟨ (λ _ ()) ⟩ , ⟨ (λ _ ()) ⟩) , (⟨ sb (1 ∷ 1 ∷ []) (1 ∷ []) refl ⟩ , ⟨ (λ _ ()) ⟩)
    blk 1 c z refl =
      ⟨ sb (2 ∷ []) (2 ∷ 3 ∷ []) refl ⟩
      , (mn 4 (4 ∷ 2 ∷ 3 ∷ []) refl
        , (⟨ sb (2 ∷ 3 ∷ []) (4 ∷ 2 ∷ 3 ∷ []) refl ⟩ , ⟨ (λ _ ()) ⟩)
        , (⟨ sb (2 ∷ 3 ∷ []) (4 ∷ 2 ∷ 3 ∷ []) refl ⟩ , ⟨ (λ _ ()) ⟩))
    blk 2 c z refl =
      ⟨ sb (5 ∷ []) (5 ∷ 6 ∷ []) refl ⟩
      , (⟨ sb (5 ∷ []) (7 ∷ 5 ∷ 6 ∷ []) refl ⟩
      , (mn 8 (8 ∷ 7 ∷ 5 ∷ 6 ∷ []) refl
        , (⟨ sb (6 ∷ 7 ∷ []) (8 ∷ 7 ∷ 5 ∷ 6 ∷ []) refl ⟩ , ⟨ (λ _ ()) ⟩)
        , (⟨ sb (8 ∷ 6 ∷ []) (8 ∷ 7 ∷ 5 ∷ 6 ∷ []) refl ⟩ , ⟨ (λ _ ()) ⟩)))
    blk 4 c z refl =
      ⟨ sb (9 ∷ []) (9 ∷ 10 ∷ []) refl ⟩
      , (⟨ sb (9 ∷ []) (11 ∷ 9 ∷ 10 ∷ []) refl ⟩
      , (mn 12 (12 ∷ 11 ∷ 9 ∷ 10 ∷ []) refl
        , (⟨ sb (10 ∷ 11 ∷ []) (12 ∷ 11 ∷ 9 ∷ 10 ∷ []) refl ⟩ , ⟨ (λ _ ()) ⟩)
        , (⟨ sb (12 ∷ 10 ∷ []) (12 ∷ 11 ∷ 9 ∷ 10 ∷ []) refl ⟩ , ⟨ (λ _ ()) ⟩)))
    blk 3 c z refl = ⟨ sb (13 ∷ 14 ∷ []) (13 ∷ 14 ∷ []) refl ⟩ , (⟨ (λ _ ()) ⟩ , ⟨ (λ _ ()) ⟩)
    blk 5 c z refl = ⟨ sb (15 ∷ 16 ∷ []) (15 ∷ 16 ∷ []) refl ⟩ , (⟨ (λ _ ()) ⟩ , ⟨ sb (17 ∷ []) (17 ∷ 15 ∷ 16 ∷ []) refl ⟩)
    blk 6 c z refl = ⟨ (λ _ ()) ⟩ , ⟨ sb (18 ∷ []) (18 ∷ []) refl ⟩
    blk (suc (suc (suc (suc (suc (suc (suc l))))))) c z ()

    sc-blocks : ∀ c z → BlocksSc S₀ (VFun.blocks (F c z))
    sc-blocks c z l = blk l c z

    -- ★ closed
    closed : ∀ c z → Closed (lookupL (livesF (F c z))) (F c z)
    closed c z = closed-of (F c z) S₀ (sc-blocks c z) (sc-entry c z)

    -- ★ every block's parameters distinct
    uniq : ∀ c z → all (λ b → uniqB (VBlock.params b)) (VFun.blocks (F c z)) ≡ true
    uniq c z = cong₂ _∧_ (uniq-nm (1 ∷ []))
                 (cong₂ _∧_ (uniq-nm (2 ∷ 3 ∷ []))
                   (cong₂ _∧_ (uniq-nm (5 ∷ 6 ∷ []))
                     (cong₂ _∧_ (uniq-nm (13 ∷ 14 ∷ []))
                       (cong₂ _∧_ (uniq-nm (9 ∷ 10 ∷ []))
                         (cong₂ _∧_ (uniq-nm (15 ∷ 16 ∷ [])) refl)))))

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
  module VopAt (ldConst : ∀ {b} → Lit b → AbstractInstr) (j wE wC : ℕ) where
    open Once.LinCore.VCode.Emit.Vop.VopShape fmt {FS} ldConst using (vopI)

    allI-case : ∀ c z → allIF vopI (caseFoldFun j wE wC c z) ≡ true
    allI-case false false = refl
    allI-case false true  = refl
    allI-case true  false = refl
    allI-case true  true  = refl
