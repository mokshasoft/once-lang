-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VStepPrim — plan 0.159 R2b (D619): ★ VStepSim's step, the
-- PRIM case. `ptRen`: the related point's prim lowered to a renaming or to
-- code. A renaming (`step-prim-ren`) takes no VCode step: the point moves to
-- the continuation at the renamed names (`VPrimRen.ren-vals`), the counter
-- the image's. (The prims with code: `step-prim-code`, next.)
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ)
open import Data.List using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Data.List.Membership.Propositional using (_∈_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Flat using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore

module Once.LinCore.VStepPrim
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core fmt using (One; Defs; LTm; Tm)
open import Once.LinCore.Image fmt bw
open import Once.LinCore.ImageRun fmt ans bw using (Ret)
open import Once.LinCore.Events fmt ans bw using (Run; gives)
open import Once.LinCore.Code fmt bw using (_∣_; Cfg; _∥_; Slots; Stk; _∷ˢ_)
open import Once.LinCore.Keys fmt bw
open import Once.LinCore.Values fmt bw using (MV; mone)
open import Once.LinCore.VCode fmt using (VFun)
open import Once.LinCore.VLower fmt bw
open import Once.LinCore.VLowBlocks fmt bw using (Fin)
open import Once.LinCore.VLowAt fmt bw
import Once.LinCore.VRel
import Once.LinCore.VPrimRen

module SP {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Once.LinCore.VRel.R fmt ans bw {FS} ds f ldConst fr wordOf
  open At U ncty using (VLow; vlow; module VLow; codeOf)
  open Lowering U ncty using (primK; topO; lowC)
  open Once.LinCore.VPrimRen.PR fmt ans bw {FS} U wordOf ldConst using (ren-vals)

  -- the related point's prim, lowered
  ptRen : ∀ {Δ} {ds′ : Defs Δ} {Es A B S U′} {g : LTm Δ A B} {k : Codeᴵ (Es ∣ B ∷ S) U′} → VPnt (prim ds′ g ⨾ k) → Ren
  ptRen {g = g} (vp-low ρ L) = renP g (topO (VLow.nm L))

  -- ★ a renaming: no VCode step, the point the continuation's at the renamed names
  step-prim-ren : ∀ {Δ} {ds′ : Defs Δ} {Es A B S U′} {g : LTm Δ A B} {k : Codeᴵ (Es ∣ B ∷ S) U′} {r : Ret U′ T₀}
                    {es : Slots Es} {v : MV A} {w : MV B} {os : Stk S} {n n′ t σ rn}
                → Run ds′ g mone v n (gives w n′) t → (rl : VRelated (prim ds′ g ⨾ k) r (es ∥ v ∷ˢ os) n σ)
                → ptRen (VRelated.v-pt rl) ≡ ren rn → VRelated k r (es ∥ w ∷ˢ os) n′ σ
  step-prim-ren {ds′ = ds′} {g = g} {k = k} {rn = rn} R
    record { v-pt = vp-low {F} ρ (vlow (ev ∥ₙ (a ∷ o)) (ei , ec) kk kg σL fi)
           ; v-here = (hc , hb , hf , (pe , pa , po) , (be , ba , bo)) ; v-kr = kr ; v-run = ru ; v-next = nx } eq =
    let KK  = λ (r′ : Nm) (σ′ : St) → lowC (ev ∥ₙ (r′ ∷ o)) k ec kk σ′
        rv  = ren-vals R ei a eq pa ba
        fi′ = subst (λ x → Fin σL (proj₂ (primK ds′ g ei a KK σL x)) F) eq fi
    in record
      { v-pt   = vp-low ρ (vlow (ev ∥ₙ (rn ∷ o)) ec kk kg σL fi′)
      ; v-here = trans hc (cong (λ x → proj₁ (primK ds′ g ei a KK σL x)) eq) , hb , hf
                 , (pe , proj₁ rv , po) , (be , proj₁ (proj₂ rv) , bo)
      ; v-kr   = kr
      ; v-run  = ru
      ; v-next = trans nx (sym (proj₂ (proj₂ rv))) }
