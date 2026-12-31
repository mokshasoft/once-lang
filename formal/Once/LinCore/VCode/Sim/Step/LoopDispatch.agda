-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Step.LoopDispatch (was `VStepDisp`, T4b) — plan 0.159 R2b (D720): ★ THE LOOP'S DISPATCH
-- (a `case` at `vp-disp`): the machine branches on the round's sum with
-- the payload as the arguments; `inl` jumps to the exit block (its
-- parameters fresh names after a sized template: the head's names, the
-- exit's type on top), `inr` to the head again (the image: its case,
-- then its loop entry). The transfer is `VCode.Sim.Step.LoopEntry.cfg-fresh`.
-- Build time: the relation moved back along the run is bound as a variable
-- (`case moved Eq W of …`, `VCode.Sim.Relation.moved`, D728), never a
-- `subst` in a field's type: `land-disp₁` 69 s → 3 s (probe bisection),
-- `land-disp₂` likewise.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_; _≤_)
import Data.Nat
open import Data.Nat.Properties using (n≤1+n)
open import Data.List.Base using (List; []; _∷_; length; replicate)
open import Data.Unit using (tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Properties using (++-identityʳ; length-replicate)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Function.Base using (case_of_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore

module Once.LinCore.VCode.Sim.Step.LoopDispatch
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm)
open import Once.LinCore.Core.Values fmt bw using (wsz; MV; minl)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW)
open import Once.LinCore.Image.Machine fmt bw using (Codeᴵ; case)
open import Once.LinCore.Image.Run fmt ans bw using (Ret; StepI)
open import Once.LinCore.Image.Simulation fmt ans bw using (done)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; _∥_; Slots; Stk; _∷ˢ_)
open import Once.LinCore.Image.Universe fmt bw
open import Once.LinCore.Image.HoldsImage fmt ans bw using (InvI; module InvI)
open import Once.LinCore.VCode.Sim.TopOperandOwned fmt ans bw using (Inj)
open import Once.LinCore.VCode.Sim.Base.Relation fmt ans bw using (inj-keep)
open import Once.LinCore.VCode.Syntax fmt using (VFun; vblock; module Machine; module Step)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (Nms; _∥ₙ_; St; module St; reserve; module Lowering)
open import Once.LinCore.VCode.Lowering.PointLowering fmt bw
open import Once.LinCore.VCode.Lowering.BlocksGrow fmt bw using (module G; bAt)
open import Once.LinCore.VCode.Layers fmt ans bw using (vctrl; vctrls; ctrlC)
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Base.Relation
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Sim.Step.Case
import Once.LinCore.VCode.Sim.Step.LoopEntry
import Once.LinCore.VCode.Trace.Residue

module SD {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (P : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf
  open At U ncty using (VLow; vlow; module VLow; LoopAt; module LoopAt; loopAt; codeOf)
  open Md U ncty using (mK; mT₁; mT₂; mArm; isK)
  open Lowering U ncty using (catA; flatN; freshA; freshS; withTop; payload)
  open G U ncty using (freshA-≤)
  open VRelW {FS} U wordOf using (vv-len; vinl; vinr)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; gets; sets; set; Mem; module Mem)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; stepsS; blockAt; jumpS; faultS)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst
    using (Below; gets-++⁺; gets-++⁻; gets-len; gets-sets-below; gets-sets-fresh; freshV-ge; freshV-below; freshV-len)
  open Once.LinCore.VCode.Sim.Names.V fmt ans bw {FS} U wordOf ldConst using (ValN; EnvN; StkN; CfgN; BelowA; BelowN; belowA-up)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (step-run)
  open Once.LinCore.VCode.Sim.Step.Case.SC fmt ans bw {FS} ds f ldConst fr wordOf P using (logOf; bAt-blockAt; θ-subst; brt-at; tag-of; payload-of; LowPt; low)
  open Once.LinCore.VCode.Sim.Base.Relation.BR fmt ans bw {FS} ds f ldConst fr wordOf using (BaseR; base; module L)
  open L P using (Land; land; stayL)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (tr-1; res-code)

  open Once.LinCore.VCode.Sim.Step.LoopEntry.SL fmt ans bw {FS} ds f ldConst fr wordOf P
    using (jump-at; cfgN-gets; cfg-fresh; freshS-below; freshS-sized; vctrl-at)

  -- ★ the exit: `inl`

  withTop-sized : ∀ {Es A B S} (t : Nms (Es ∣ A ∷ S)) bs → SizedN t → length bs ≡ wsz B → SizedN (withTop {B = B} t bs)
  withTop-sized (es ∥ₙ (a ∷ os)) bs (se , (_ , so)) l = se , (l , so)

  -- (plan 0.159, ana Part B, B2) OWED TO B3: a while's round's test (`Lower.whileK`), proved there
  postulate
    owed-while-test₁ : ∀ {Es A B S U′} {c₁ : Codeᴵ (Es ∣ A ∷ S) U′} {c₂ : Codeᴵ (Es ∣ B ∷ S) U′} {r : Ret U′ T₀}
                         {es : Slots Es} {a : MV A} {os : Stk S} {n σ h k₀}
                     → InvI (es ∥ minl {B = B} a ∷ˢ os) r n h → (bb : BaseR (case c₁ c₂) r (es ∥ minl {B = B} a ∷ˢ os) n σ k₀)
                     → InT (VRelated.v-pt (BaseR.rel bb))
                     → Land (StepI.i-case₁ {c₁ = c₁} {c₂ = c₂} {r = r} {es = es} {a = a} {os = os} {n = n}) σ k₀

  land-disp₁ : ∀ {Es A B S U′} {c₁ : Codeᴵ (Es ∣ A ∷ S) U′} {c₂ : Codeᴵ (Es ∣ B ∷ S) U′} {r : Ret U′ T₀}
                 {es : Slots Es} {a : MV A} {os : Stk S} {n σ h k₀}
             → InvI (es ∥ minl {B = B} a ∷ˢ os) r n h → (bb : BaseR (case c₁ c₂) r (es ∥ minl {B = B} a ∷ˢ os) n σ k₀)
             → (LowPt (VRelated.v-pt (BaseR.rel bb)) → ⊥)
             → Land (StepI.i-case₁ {c₁ = c₁} {c₂ = c₂} {r = r} {es = es} {a = a} {os = os} {n = n}) σ k₀
  land-disp₁ inv (base record { v-pt = vp-low ρ (vlow _ _ (mK _ _) _ _ _) } _ _ _ _) d = ⊥-elim (d (low isK))
  -- (B3) a while's round's case: its test
  land-disp₁ inv bb@(base record { v-pt = vp-low ρ (vlow _ _ (mT₁ _ _ _ _ _) _ _ _) } _ _ _ _) d = owed-while-test₁ inv bb tt
  land-disp₁ inv bb@(base record { v-pt = vp-low ρ (vlow _ _ (mT₂ _ _ _) _ _ _) } _ _ _ _) d = owed-while-test₁ inv bb tt
  land-disp₁ inv (base record { v-pt = vp-low ρ (vlow _ _ (mArm _ _ _ _ _ _ _) (() , _) _ _) } _ _ _ _) d
  land-disp₁ {A = A} {B} {c₁ = c₁} {c₂} {r} {es} {a} {os} {n} {σ} {k₀ = k₀} inv
    (base record { v-θ = θ ; v-pt = vp-disp {F} ρ L@(vlow nm ev k ok σL fi) pl (v ∥ₙ (ab ∷ o))
                 ; v-here = (hc , hb , hf , (pe , (_ , gab , vinl va _) , po) , sz) ; v-kr = kr ; v-run = ru } (hf₁ , _) inj hfr fok) d =
    let La = loopAt F L pl
        hh = length (St.blks σL)
        s₂ = proj₂ (reserve (proj₂ (reserve σL)))
        tg = tag-of (VState.env σ) ab gab
        src = v ∥ₙ (payload A ab ∷ o)
        c′ = (pe , payload-of ab (proj₂ tg) va , po)
        CG = cfgN-gets src (es ∥ a ∷ˢ os) c′
        tmpl = withTop {B = A} (VLow.nm (LoopAt.Lb La)) (replicate (wsz A) 0)
        stm = withTop-sized {B = A} (VLow.nm (LoopAt.Lb La)) (replicate (wsz A) 0) (freshS-sized nm s₂ sz) (length-replicate (wsz A))
        blkx′ = subst (λ q → bAt (St.blks F) q ≡ just (vblock (flatN (VLow.nm (LoopAt.Lx La))) (codeOf F (LoopAt.Lx La))))
                      (LoopAt.x≡ La) (LoopAt.blkx La)
        eb = trans (cong (λ z → blockAt z (suc hh)) hb) (trans (sym (bAt-blockAt (St.blks F) (suc hh))) blkx′)
        Eq = trans (brt-at σ hc (proj₁ tg) refl ru) (jump-at σ (suc hh) (flatN src) eb (proj₂ CG))
        W = record { v-θ = θ ; v-pt = vp-low ρ (LoopAt.Lx La)
                   ; v-here = refl , hb , hf , cfg-fresh tmpl src (LoopAt.tx La) (es ∥ a ∷ˢ os) stm c′ , freshS-below tmpl (LoopAt.tx La)
                   ; v-kr = kr ; v-run = ru }
        st₁ = StepI.i-case₁ {c₁ = c₁} {c₂ = c₂} {r = r} {es = es} {a = a} {os = os} {n = n}
        VC = vctrl-at σ hc ru
    in case moved Eq W of λ where
         (W′ , θW) → land 1 k₀ done refl
            (base W′ hf₁
                  (λ {h′} inv′ → subst (λ θ′ → Inj θ′ h′) (sym θW)
                     (inj-keep st₁ (InvI.i-h inv) [] (inj (InvI.i-h inv)) inv′))
                  hfr (frame-keep (keep-by {σ = σ} Eq (fk refl refl refl refl refl (λ _ _ → refl))) fok))
            refl (trans (cong logOf Eq) (sym (++-identityʳ _)))
            (subst (λ z → 0 + k₀ ≤ (z + 0) + k₀) (sym VC) (n≤1+n k₀))
            (tr-1 (λ _ → res-code σ hc _))
