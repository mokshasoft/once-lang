-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VStepS — plan 0.159 R2b (D616): ★ VStepSim's step, the
-- SHUFFLE case: a plumbing shuffle takes no VCode step; the related point
-- moves to `nextAt`'s next point, its names holding the shuffled
-- configuration (`VShuffle`), the machine unchanged.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ)
open import Data.List using (List; []; _∷_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Unit using (tt)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Flat using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
import Data.Nat
import Relation.Binary.PropositionalEquality

module Once.LinCore.VStepS
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core fmt using (One; Defs; LTm)
open import Once.LinCore.Image fmt bw
open import Once.LinCore.ImageRun fmt ans bw using (Ret; Shuffle; sh-unpair; sh-pair; sh-swap; sh-unit; sh-untag; sh-untag₁;
  sh-tag₁; sh-elend; sh-eunlend; sh-elift; sh-efst; sh-esnd; sh-epair; sh-eout; sh-eoutq; sh-eapp; sh-epop; sh-eword;
  sh-openω; sh-copen; sh-copenν)
open import Once.LinCore.Code fmt bw using (Cfg)
open import Once.LinCore.Keys fmt bw
open import Once.LinCore.VCode fmt using (VFun)
open import Once.LinCore.VLower fmt bw
open import Once.LinCore.VLowAt fmt bw
import Once.LinCore.VRel
import Once.LinCore.VShuffle

module SS {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Once.LinCore.VRel.R fmt ans bw {FS} ds f ldConst fr wordOf
  open At U ncty using (VLow; vlow; module VLow; Next; module Next; nextAt; Straight; codeOf)
  open Lowering U ncty using (seqI)

  -- a plumbing shuffle is straight
  shuffle-straight : ∀ {F} {sh sh′} {i : Insᴵ sh sh′} {m m′ t} → Shuffle i m m′ t
                   → Once.LinCore.VShuffle.Plumb fmt ans bw i → Straight F i
  shuffle-straight sh-unpair     _ = tt
  shuffle-straight sh-pair       _ = tt
  shuffle-straight sh-swap       _ = tt
  shuffle-straight sh-unit       _ = tt
  shuffle-straight sh-untag      _ = tt
  shuffle-straight sh-untag₁     _ = tt
  shuffle-straight sh-tag₁       _ = tt
  shuffle-straight sh-elend      _ = tt
  shuffle-straight sh-eunlend    _ = tt
  shuffle-straight sh-elift      _ = tt
  shuffle-straight (sh-efst _)   _ = tt
  shuffle-straight (sh-esnd _)   _ = tt
  shuffle-straight (sh-epair _)  _ = tt
  shuffle-straight (sh-eapp _)   _ = tt
  shuffle-straight sh-epop       _ = tt
  shuffle-straight (sh-eword _)  _ = tt
  shuffle-straight (sh-eout _)   ()
  shuffle-straight (sh-eoutq _)  ()
  shuffle-straight (sh-openω _)  ()
  shuffle-straight (sh-copen _)  ()
  shuffle-straight (sh-copenν _) ()

  -- ★ the shuffle step: no VCode step, the point the next one
  step-shuffle : ∀ {sh sh′ U′} {i : Insᴵ sh sh′} {k : Codeᴵ sh′ U′} {r : Ret U′ T₀} {m m′ n t σ}
               → (s : Shuffle i m m′ t) → (pl : Once.LinCore.VShuffle.Plumb fmt ans bw i)
               → VRelated (i ⨾ k) r m n σ → VRelated k r m′ n σ
  step-shuffle s pl record { v-pt = vp-low {F} ρ L ; v-here = (hc , hb , hf , hn , hbl) ; v-kr = kr ; v-run = ru ; v-next = nx } =
    let sg = shuffle-straight {F = F} s pl
        Nx = nextAt F L sg
        open Once.LinCore.VShuffle.S fmt ans bw U ncty F wordOf ldConst
    in record
      { v-pt   = vp-low ρ (Next.L′ Nx)
      ; v-here = trans hc (trans (Next.at Nx) (Relation.Binary.PropositionalEquality.cong (λ is → seqI is (codeOf F (Next.L′ Nx))) (shuffle-ins s L sg pl))) , hb , hf , shuffle-names s L sg pl hn , shuffle-below s L sg pl hbl
      ; v-kr   = Relation.Binary.PropositionalEquality.subst (λ κ → KR _ κ _ _) (Relation.Binary.PropositionalEquality.sym (Next.kk Nx)) kr
      ; v-run  = ru
      ; v-next = nx }
