-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VTrPtW — plan 0.159 (D740): ★ A MANY-USE BODY'S TRAMPOLINE
-- PAST ITS CELL PART, as the relation's root (`VRel.Root.r-tr`). The
-- trampoline `VLower.tramp j (kbodyω …)` (a `tfun`): its parameters the
-- cell `0` and the argument's names `as₁`; its prologue loads the cell's
-- contents into `xs₁` and keeps the cell (a lent call: no `vfree`); then
-- `vcall j (xs₁ ++ as₁) rs₁ ⨾ ret rs₁`, which is the lowering of
-- `call (kbodyω …) ⨾ epop ⨾ end` (the rest of the image's `ktrω` block)
-- at the names `(xs₁ ∷ [0] ∷ []) ∥ (as₁ ∷ [])` (the view: the contents
-- over the cell), from the state `st c₂ []` (`Ltω`). The names are
-- `VTrPt`'s (the same `tfun` shape); the code equations are stated once
-- here, over the abstract names (D700).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _<_; s≤s; z≤n)
import Data.Nat
import Data.Nat.Properties
open import Data.List using (List; []; _∷_; _++_; take; drop)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All.Properties
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit using (⊤; tt)
import Data.Maybe
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Flat using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (AbstractInstr; StoredValue)

module Once.LinCore.VTrPtW
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core fmt using (One; Defs; LTm; Tm; LTy; Gd; Fn; many)
open import Once.LinCore.Image fmt bw using (Codeᴵ; Key; bsig; kbodyω; call; epop; _⨾_; end)
open import Once.LinCore.Keys fmt bw using (allK; univ; module ProgramW)
open import Once.LinCore.Lower fmt bw using (nameOf; idx)
open import Once.LinCore.Values fmt bw using (wsz; hdr)
open import Once.LinCore.Code fmt bw using (_∣_)
open import Once.LinCore.VCode fmt using (VFun; module VFun; VCode; vcall; ret; _⨾_)
open import Once.LinCore.VLower fmt bw using (Nm; Nms; _∥ₙ_; st; freshV; ldN; module Lowering)
open import Once.LinCore.VLowBlocks fmt bw using (grows-refl; fin-root)
open import Once.LinCore.VLowAt fmt bw
import Once.LinCore.VRel
import Once.LinCore.VNames
import Once.LinCore.VTrPt

module T {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
         (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
         (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Lowering U ncty using (tramp; seqI)
  open Once.LinCore.VRel.R fmt ans bw {FS} ds f ldConst fr wordOf using (retK)
  open At U ncty using (VLow; vlow; module VLow; codeOf)
  open Once.LinCore.VNames.N fmt ans bw {FS} ldConst using (below-up; freshV-below; freshV-end)
  open Once.LinCore.VNames.V fmt ans bw {FS} U wordOf ldConst using (BelowN)
  open Once.LinCore.VTrPt.T fmt ans bw {FS} ds f ldConst fr wordOf using (as₁; c₁; xs₁; c₂; rs₁; c₃; hdF; take-fresh; drop-fresh)

  private
    up-fresh : ∀ w c → c ≤ proj₂ (freshV w c)
    up-fresh w c = Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤n+m c w) (Data.Nat.Properties.≤-reflexive (sym (freshV-end w c)))

  module _ {Δ g X A B} (dz : Defs Δ) (b : Tm Δ X A B) (γ : Gd g b) (j : ℕ) where
    κω : Key (bsig (Data.Maybe.just X) A B)
    κω = kbodyω dz b γ

    gω : VFun ℕ
    gω = hdF (tramp j κω)

    -- ★ the trampoline table's entry (what `o-tfn` takes)
    trampω : tramp j κω ≡ gω ∷ []
    trampω = refl

    paramsω : VFun.params gω ≡ 0 ∷ as₁ (wsz A)
    paramsω = refl

    blocksω : VFun.blocks gω ≡ []
    blocksω = refl

    -- the point's code: the body's call on the contents and the argument, the results returned
    codeTω : VCode ℕ
    codeTω = vcall (nameOf j) (xs₁ (wsz A) (wsz X) ++ as₁ (wsz A)) (rs₁ (wsz A) (wsz X) (wsz B)) ⨾ ret (rs₁ (wsz A) (wsz X) (wsz B))

    private
      ent : ∀ (ns xs rs : Nm) → take (wsz X) ns ≡ xs → drop (wsz X) ns ≡ rs
          → seqI (ldN 0 hdr (take (wsz X) ns)) (vcall (nameOf j) (take (wsz X) ns ++ as₁ (wsz A)) (drop (wsz X) ns) ⨾ ret (drop (wsz X) ns))
            ≡ seqI (ldN 0 hdr xs) (vcall (nameOf j) (xs ++ as₁ (wsz A)) rs ⨾ ret rs)
      ent ns _ _ refl refl = refl

    -- ★ the entry: the prologue (the cell kept), then the point's code
    entryω : VFun.entry gω ≡ seqI (ldN 0 hdr (xs₁ (wsz A) (wsz X))) codeTω
    entryω = ent (proj₁ (freshV (wsz X + wsz B) (c₁ (wsz A)))) (xs₁ (wsz A) (wsz X)) (rs₁ (wsz A) (wsz X) (wsz B))
                 (take-fresh (wsz X) (wsz B) (c₁ (wsz A))) (drop-fresh (wsz X) (wsz B) (c₁ (wsz A)))

    -- ★ the point: `call κω ⨾ epop ⨾ end` in the r-tr root, at the trampoline's names
    Fω : ℕ
    Fω = c₃ (wsz A) (wsz X) (wsz B)

    nmω : Nms (X ∷ Fn many g A B ∷ [] ∣ A ∷ [])
    nmω = (xs₁ (wsz A) (wsz X) ∷ (0 ∷ []) ∷ []) ∥ₙ (as₁ (wsz A) ∷ [])

    module _ (p : (_ , κω) ∈ allK U) where
      Ltω : VLow (st Fω []) (call κω ⨾ epop ⨾ end)
      Ltω = vlow nmω (p , tt , tt) retK (λ _ _ → grows-refl) (st (c₂ (wsz A) (wsz X)) []) fin-root

      atω : codeOf (st Fω []) Ltω ≡ vcall (nameOf (idx p)) (xs₁ (wsz A) (wsz X) ++ as₁ (wsz A)) (rs₁ (wsz A) (wsz X) (wsz B))
                                      ⨾ ret (rs₁ (wsz A) (wsz X) (wsz B))
      atω = refl

      -- the names below the point's counter
      belowω : BelowN (c₂ (wsz A) (wsz X)) nmω
      belowω = (freshV-below (wsz X) (c₁ (wsz A)) , (zero< ∷ []) , tt)
             , (below-up (as₁ (wsz A)) (freshV-below (wsz A) 1) c₁≤c₂ , tt)
        where
          c₁≤c₂ : c₁ (wsz A) ≤ c₂ (wsz A) (wsz X)
          c₁≤c₂ = up-fresh (wsz X) (c₁ (wsz A))
          zero< : 0 < c₂ (wsz A) (wsz X)
          zero< = Data.Nat.Properties.≤-trans (up-fresh (wsz A) 1) c₁≤c₂
