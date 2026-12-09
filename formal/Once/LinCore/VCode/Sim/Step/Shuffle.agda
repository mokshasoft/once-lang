-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Step.Shuffle (was `VStepS`, T4b) — plan 0.159 R2b (D616): ★ VStepSim's step, the
-- SHUFFLE case: a plumbing shuffle takes no VCode step; the related point
-- moves to `nextAt`'s next point, its names holding the shuffled
-- configuration (`VCode.Sim.ShuffleRenaming`), the machine unchanged.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ)
open import Data.List.Base using (List)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (refl; trans)
open import Data.Unit.Base using (tt)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
import Relation.Binary.PropositionalEquality

module Once.LinCore.VCode.Sim.Step.Shuffle
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm)
open import Once.LinCore.Image.Machine fmt bw
open import Once.LinCore.Image.Run fmt ans bw using (Ret; Shuffle; sh-unpair; sh-pair; sh-swap; sh-unit; sh-untag; sh-untag₁;
  sh-tag₁; sh-elend; sh-eunlend; sh-elift; sh-efst; sh-esnd; sh-epair; sh-eout; sh-eoutq; sh-eapp; sh-epop; sh-eword;
  sh-openω; sh-copen; sh-copenν)
open import Once.LinCore.Image.Configurations fmt bw using (Cfg)
open import Once.LinCore.Image.Universe fmt bw
open import Once.LinCore.VCode.Syntax fmt using (VFun)
open import Once.LinCore.VCode.Compile.Lower fmt bw
open import Once.LinCore.VCode.Lowering.PointLowering fmt bw
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.ShuffleRenaming

module SS {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf
  open At U ncty using (VLow; vlow; module VLow; Next; module Next; nextAt; Straight; codeOf)
  open Lowering U ncty using (seqI)

  -- a plumbing shuffle is straight
  shuffle-straight : ∀ {F} {sh sh′} {i : Insᴵ sh sh′} {m m′ t} → Shuffle i m m′ t
                   → Once.LinCore.VCode.Sim.ShuffleRenaming.Plumb fmt ans bw i → Straight F i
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
               → (s : Shuffle i m m′ t) → (pl : Once.LinCore.VCode.Sim.ShuffleRenaming.Plumb fmt ans bw i)
               → VRelated (i ⨾ k) r m n σ → VRelated k r m′ n σ
  step-shuffle s pl record { v-θ = θ ; v-pt = vp-low {F} ρ L ; v-here = (hc , hb , hf , hn , hbl) ; v-kr = kr ; v-run = ru } =
    let sg = shuffle-straight {F = F} s pl
        Nx = nextAt F L sg
        open Once.LinCore.VCode.Sim.ShuffleRenaming.S fmt ans bw U ncty F wordOf ldConst
    in record
      { v-θ    = θ
      ; v-pt   = vp-low ρ (Next.L′ Nx)
      ; v-here = trans hc (trans (Next.at Nx) (Relation.Binary.PropositionalEquality.cong (λ is → seqI is (codeOf F (Next.L′ Nx))) (shuffle-ins s L sg pl))) , hb , hf , shuffle-names s L sg pl hn , shuffle-below s L sg pl hbl
      ; v-kr   = Relation.Binary.PropositionalEquality.subst (λ κ → KR _ _ κ _ _) (Relation.Binary.PropositionalEquality.sym (Next.kk Nx)) kr
      ; v-run  = ru }
