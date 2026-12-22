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
open import Data.List.Base using (List; _∷_)
open import Data.Product.Base using (_,_; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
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
open import Once.LinCore.Image.Configurations fmt bw using (Cfg; _∣_)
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
  open At U ncty using (VLow; vlow; module VLow; Next; module Next; nextAt; StraightL; codeOf)
  open Lowering U ncty using (seqI; siteOn?)

  -- ★ a plumbing shuffle is straight, but at an `unpair` the accumulator site (plan 0.159 arm 3, foldl) is decided on
  -- the point's evidence: off, straight; on, the entry's landing (`VCode.Sim.Base.Assembly`)
  StraightV : ∀ {sh sh′ U′} {i : Insᴵ sh sh′} {k : Codeᴵ sh′ U′} {r : Ret U′ T₀} {m n σ} → VRelated (i ⨾ k) r m n σ → Set
  StraightV record { v-pt = vp-low {F} ρ L } = StraightL F L

  SiteOnV : ∀ {Es A B S U′} {k : Codeᴵ (Es ∣ A ∷ B ∷ S) U′} {r : Ret U′ T₀} {m n σ} → VRelated (unpair ⨾ k) r m n σ → Set
  SiteOnV {k = k} record { v-pt = vp-low ρ L } = siteOn? k (proj₂ (VLow.ev L)) ≡ true

  data SiteAt : ∀ {sh sh′ U′} {i : Insᴵ sh sh′} {k : Codeᴵ sh′ U′} {r : Ret U′ T₀} {m m′ n t σ} → Shuffle i m m′ t
              → VRelated (i ⨾ k) r m n σ → Set where
    site-up : ∀ {Es A B S U′} {k : Codeᴵ (Es ∣ A ∷ B ∷ S) U′} {r : Ret U′ T₀} {m m′ n t σ}
                {s : Shuffle (unpair {Es = Es} {A = A} {B = B} {S = S}) m m′ t} {V : VRelated (unpair ⨾ k) r m n σ}
            → SiteOnV V → SiteAt s V

  bsplit : ∀ {P Q : Set} (b : Bool) → (b ≡ false → P) → (b ≡ true → Q) → P ⊎ Q
  bsplit false p q = inj₁ (p refl)
  bsplit true  p q = inj₂ (q refl)

  shuffle-straight : ∀ {sh sh′ U′} {i : Insᴵ sh sh′} {k : Codeᴵ sh′ U′} {r : Ret U′ T₀} {m m′ n t σ} (s : Shuffle i m m′ t)
                   → Once.LinCore.VCode.Sim.ShuffleRenaming.Plumb fmt ans bw i → (V : VRelated (i ⨾ k) r m n σ)
                   → StraightV V ⊎ SiteAt s V
  shuffle-straight {k = k} sh-unpair _ record { v-pt = vp-low ρ L } = bsplit (siteOn? k (proj₂ (VLow.ev L))) (λ e → e) site-up
  shuffle-straight sh-pair       _ record { v-pt = vp-low ρ L } = inj₁ tt
  shuffle-straight sh-swap       _ record { v-pt = vp-low ρ L } = inj₁ tt
  shuffle-straight sh-unit       _ record { v-pt = vp-low ρ L } = inj₁ tt
  shuffle-straight sh-untag      _ record { v-pt = vp-low ρ L } = inj₁ tt
  shuffle-straight sh-untag₁     _ record { v-pt = vp-low ρ L } = inj₁ tt
  shuffle-straight sh-tag₁       _ record { v-pt = vp-low ρ L } = inj₁ tt
  shuffle-straight sh-elend      _ record { v-pt = vp-low ρ L } = inj₁ tt
  shuffle-straight sh-eunlend    _ record { v-pt = vp-low ρ L } = inj₁ tt
  shuffle-straight sh-elift      _ record { v-pt = vp-low ρ L } = inj₁ tt
  shuffle-straight (sh-efst _)   _ record { v-pt = vp-low ρ L } = inj₁ tt
  shuffle-straight (sh-esnd _)   _ record { v-pt = vp-low ρ L } = inj₁ tt
  shuffle-straight (sh-epair _)  _ record { v-pt = vp-low ρ L } = inj₁ tt
  shuffle-straight (sh-eapp _)   _ record { v-pt = vp-low ρ L } = inj₁ tt
  shuffle-straight sh-epop       _ record { v-pt = vp-low ρ L } = inj₁ tt
  shuffle-straight (sh-eword _)  _ record { v-pt = vp-low ρ L } = inj₁ tt
  shuffle-straight (sh-eout _)   () V
  shuffle-straight (sh-eoutq _)  () V
  shuffle-straight (sh-openω _)  () V
  shuffle-straight (sh-copen _)  () V
  shuffle-straight (sh-copenν _) () V

  -- ★ the shuffle step: no VCode step, the point the next one
  step-shuffle : ∀ {sh sh′ U′} {i : Insᴵ sh sh′} {k : Codeᴵ sh′ U′} {r : Ret U′ T₀} {m m′ n t σ}
               → (s : Shuffle i m m′ t) → (pl : Once.LinCore.VCode.Sim.ShuffleRenaming.Plumb fmt ans bw i)
               → (V : VRelated (i ⨾ k) r m n σ) → StraightV V → VRelated k r m′ n σ
  step-shuffle s pl record { v-θ = θ ; v-pt = vp-low {F} ρ L ; v-here = (hc , hb , hf , hn , hbl) ; v-kr = kr ; v-run = ru } sg =
    let Nx = nextAt F L sg
        open Once.LinCore.VCode.Sim.ShuffleRenaming.S fmt ans bw U ncty F wordOf ldConst
    in record
      { v-θ    = θ
      ; v-pt   = vp-low ρ (Next.L′ Nx)
      ; v-here = trans hc (trans (Next.at Nx) (Relation.Binary.PropositionalEquality.cong (λ is → seqI is (codeOf F (Next.L′ Nx))) (shuffle-ins s L sg pl))) , hb , hf , shuffle-names s L sg pl hn , shuffle-below s L sg pl hbl
      ; v-kr   = Relation.Binary.PropositionalEquality.subst (λ κ → KR _ _ κ _ _) (Relation.Binary.PropositionalEquality.sym (Next.kk Nx)) kr
      ; v-run  = ru }
