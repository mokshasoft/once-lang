-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VStepDisp — plan 0.159 R2b (D720): ★ THE LOOP'S DISPATCH
-- (a `case` at `vp-disp`): the machine branches on the round's sum with
-- the payload as the arguments; `inl` jumps to the exit block (its
-- parameters fresh names after a sized template: the head's names, the
-- exit's type on top), `inr` to the head again (the image: its case,
-- then its loop entry). The transfer is `VStepLoop.cfg-fresh`.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_)
import Data.Nat
open import Data.Nat.Properties using (≤-trans; ≤-refl; n≤1+n; suc-injective; m≤n+m)
open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.List using (List; []; _∷_; _++_; length; replicate)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Properties using (++-assoc; ++-identityʳ; length-++; length-replicate)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.All.Properties using (++⁺)
open import Data.Maybe using (Maybe; just; nothing; maybe′)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit using (⊤; tt)
open import Function using (case_of_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Flat using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore

module Once.LinCore.VStepDisp
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core fmt using (One; Defs; LTm; LTy; _⊕t_)
open import Once.LinCore.Values fmt bw using (wsz; MV; minl; minr)
open import Once.LinCore.VWords fmt ans bw using (module VRelW)
open import Once.LinCore.Image fmt bw using (Codeᴵ; loop; _⨾_; case; end)
open import Once.LinCore.ImageRun fmt ans bw using (Ret; StepI; _∷ⁱ_)
open import Once.LinCore.ImageSim fmt ans bw using (done; _⟫_)
open import Once.LinCore.Code fmt bw using (_∣_; Cfg; _∥_; Slots; []ᵉ; vw; ln; Stk; []ˢ; _∷ˢ_)
open import Once.LinCore.Keys fmt bw
open import Once.LinCore.HeldI fmt ans bw using (InvI; module InvI; inv-stepH)
open import Once.LinCore.VOff fmt ans bw using (Inj)
open import Once.LinCore.VBaseR fmt ans bw using (inj-keep)
open import Once.LinCore.VCode fmt using (VFun; VBlock; vblock; jmp; module Machine; module Step)
open import Once.LinCore.VLower fmt bw using (Nm; Nms; _∥ₙ_; St; module St; freshN; freshV; reserve; module Lowering)
open import Once.LinCore.VLowAt fmt bw
open import Once.LinCore.VLowBlocks fmt bw using (freshN-≤; module G; bAt)
open import Once.LinCore.LayerSim fmt ans bw using (vctrl; vctrls; ctrlC)
import Once.LinCore.VRel
import Once.LinCore.VBaseR
import Once.LinCore.VNames
import Once.LinCore.VLoad
import Once.LinCore.VStepCase
import Once.LinCore.VStepLoop
import Once.LinCore.VRes

module SD {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (P : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Once.LinCore.VRel.R fmt ans bw {FS} ds f ldConst fr wordOf
  open At U ncty using (VLow; vlow; module VLow; LoopAt; module LoopAt; loopAt; codeOf)
  open Lowering U ncty using (catA; flatN; freshA; freshS; withTop; payload)
  open G U ncty using (freshA-≤)
  open VRelW {FS} U wordOf using (vv-len; vinl; vinr)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; gets; sets; set; Mem; module Mem)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; stepsS; blockAt; jumpS; faultS)
  open Once.LinCore.VNames.N fmt ans bw {FS} ldConst
    using (Below; gets-++⁺; gets-++⁻; gets-len; gets-sets-below; gets-sets-fresh; freshV-ge; freshV-below; freshV-len)
  open Once.LinCore.VNames.V fmt ans bw {FS} U wordOf ldConst using (ValN; EnvN; StkN; CfgN; BelowA; BelowN; belowA-up)
  open Once.LinCore.VLoad.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (step-run)
  open Once.LinCore.VStepCase.SC fmt ans bw {FS} ds f ldConst fr wordOf P using (logOf; bAt-blockAt; θ-subst; brt-at; tag-of; payload-of; LowPt; low)
  open Once.LinCore.VBaseR.BR fmt ans bw {FS} ds f ldConst fr wordOf using (BaseR; base; module L)
  open L P using (Land; land; stayL)
  open Once.LinCore.VRes.VR fmt {FS} ldConst fr P using (tr-1; res-code)

  open Once.LinCore.VStepLoop.SL fmt ans bw {FS} ds f ldConst fr wordOf P
    using (jump-at; cfgN-gets; cfg-fresh; freshS-below; freshS-sized; vctrl-at)

  -- ★ the exit: `inl`

  withTop-sized : ∀ {Es A B S} (t : Nms (Es ∣ A ∷ S)) bs → SizedN t → length bs ≡ wsz B → SizedN (withTop {B = B} t bs)
  withTop-sized (es ∥ₙ (a ∷ os)) bs (se , (_ , so)) l = se , (l , so)

  land-disp₁ : ∀ {Es A B S U′} {c₁ : Codeᴵ (Es ∣ A ∷ S) U′} {c₂ : Codeᴵ (Es ∣ B ∷ S) U′} {r : Ret U′ T₀}
                 {es : Slots Es} {a : MV A} {os : Stk S} {n σ h k₀}
             → InvI (es ∥ minl {B = B} a ∷ˢ os) r n h → (bb : BaseR (case c₁ c₂) r (es ∥ minl {B = B} a ∷ˢ os) n σ k₀)
             → (LowPt (VRelated.v-pt (BaseR.rel bb)) → ⊥)
             → Land (StepI.i-case₁ {c₁ = c₁} {c₂ = c₂} {r = r} {es = es} {a = a} {os = os} {n = n}) σ k₀
  land-disp₁ inv (base record { v-pt = vp-low ρ L } _ _ _ _) d = ⊥-elim (d low)
  land-disp₁ {A = A} {B} {c₁ = c₁} {c₂} {r} {es} {a} {os} {n} {σ} {k₀ = k₀} inv
    (base record { v-θ = θ ; v-pt = vp-disp {F} ρ L@(vlow nm ev k kg σL fi) (v ∥ₙ (ab ∷ o))
                 ; v-here = (hc , hb , hf , (pe , (_ , gab , vinl va _) , po) , sz) ; v-kr = kr ; v-run = ru } (hf₁ , _) inj hfr fok) d =
    let La = loopAt F L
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
