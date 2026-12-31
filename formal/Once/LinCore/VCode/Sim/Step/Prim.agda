-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Step.Prim (was `VStepPrim`, T4b) — plan 0.159 R2b (D619): ★ VStepSim's step, the
-- PRIM case. `ptRen`: the related point's prim lowered to a renaming or to
-- code. A renaming (`step-prim-ren`) takes no VCode step: the point moves to
-- the continuation at the renamed names (`VCode.Sim.PrimRenaming.ren-vals`), the counter
-- the image's. (The prims with code: `step-prim-code`, next.)
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ)
open import Data.Bool.Base using (true)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using ([]; _∷_)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore

module Once.LinCore.VCode.Sim.Step.Prim
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm)
open import Once.LinCore.Image.Machine fmt bw
open import Once.LinCore.Image.Run fmt ans bw using (Ret)
open import Once.LinCore.Events.Semantics fmt ans bw using (Run; gives)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; _∥_; Slots; Stk; _∷ˢ_)
open import Once.LinCore.Image.Universe fmt bw
open import Once.LinCore.Core.Values fmt bw using (MV; mone)
open import Once.LinCore.VCode.Syntax fmt using (VFun)
open import Once.LinCore.VCode.Compile.Lower fmt bw
open import Once.LinCore.VCode.Lowering.BlocksGrow fmt bw using (Fin)
open import Once.LinCore.VCode.Lowering.PointLowering fmt bw
open import Once.LinCore.VCode.Compile.While fmt bw using (FinS; finS; fin-l; fin-r; fin-o)
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.PrimRenaming

module SP {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf
  open At U ncty using (VLow; vlow; module VLow; codeOf)
  open Lowering U ncty using (primK; topO; lowC; InjV; iv-l; iv-r; iv-in; iv-o; injV; is-l; is-r)
  open Fu U ncty using (unfused)
  open Md U ncty using (Mode; mK; mT₁; mT₂; mArm; plainB; armPlain; plain-eq; plain-ok; lowM)
  open Once.LinCore.VCode.Sim.PrimRenaming.PR fmt ans bw {FS} U wordOf ldConst using (ren-vals)

  -- the related point's prim, lowered
  ptRen : ∀ {Δ} {ds′ : Defs Δ} {Es A B S U′} {g : LTm Δ A B} {k : Codeᴵ (Es ∣ B ∷ S) U′} → VPnt (prim ds′ g ⨾ k) → Ren
  ptRen {g = g} (vp-low ρ L) = renP g (topO (VLow.nm L))

  -- (plan 0.159, ana Part B, G1) a prim lowered to a renaming is fused with nothing: the injections have code
  ren-uf : ∀ {Δ} {ds′ : Defs Δ} {Es A B S U′} {g : LTm Δ A B} {k : Codeᴵ (Es ∣ B ∷ S) U′} {a rn} (v : InjV (prim ds′ g) k)
         → renP g a ≡ ren rn → unfused v ≡ true
  ren-uf iv-l         ()
  ren-uf iv-r         ()
  ren-uf (iv-in is-l) ()
  ren-uf (iv-in is-r) ()
  ren-uf iv-o         _ = refl

  -- (B2) …so it is lowered as itself in every walk
  ren-arm : ∀ {Δ} {ds′ : Defs Δ} {Es A B S U′} {g : LTm Δ A B} {k : Codeᴵ (Es ∣ B ∷ S) U′} {a rn} (fs : FinS (prim ds′ g))
          → renP g a ≡ ren rn → armPlain (prim ds′ g) k fs ≡ true
  ren-arm fin-l ()
  ren-arm fin-r ()
  ren-arm fin-o _ = refl

  ren-plain : ∀ {Δ} {ds′ : Defs Δ} {Es A B S U′} {g : LTm Δ A B} {k : Codeᴵ (Es ∣ B ∷ S) U′} {a rn} (m : Mode U′) ec
            → renP g a ≡ ren rn → plainB m (prim ds′ g) k ec ≡ true
  ren-plain {ds′ = ds′} {g = g} {k = k} (mK _ _) ec eq = ren-uf (injV (prim ds′ g) k) eq
  ren-plain (mT₁ _ _ _ _ _) ec eq = refl
  ren-plain (mT₂ _ _ _) ec eq = refl
  ren-plain {ds′ = ds′} {g = g} (mArm _ _ _ _ _ _ _) ec eq = ren-arm (finS (prim ds′ g)) eq

  -- ★ a renaming: no VCode step, the point the continuation's at the renamed names
  step-prim-ren : ∀ {Δ} {ds′ : Defs Δ} {Es A B S U′} {g : LTm Δ A B} {k : Codeᴵ (Es ∣ B ∷ S) U′} {r : Ret U′ T₀}
                    {es : Slots Es} {v : MV A} {w : MV B} {os : Stk S} {n n′ t σ rn}
                → Run ds′ g mone v n (gives w n′) t → (rl : VRelated (prim ds′ g ⨾ k) r (es ∥ v ∷ˢ os) n σ)
                → ptRen (VRelated.v-pt rl) ≡ ren rn → VRelated k r (es ∥ w ∷ˢ os) n′ σ
  step-prim-ren {ds′ = ds′} {g = g} {k = k} {rn = rn} R
    record { v-θ = θ ; v-pt = vp-low {F} ρ (vlow (ev ∥ₙ (a ∷ o)) (ei , ec) kk ok σL fi)
           ; v-here = (hc , hb , hf , (pe , pa , po) , (be , ba , bo)) ; v-kr = kr ; v-run = ru } eq =
    let KK  = λ (r′ : Nm) (σ′ : St) → lowM (ev ∥ₙ (r′ ∷ o)) k ec kk σ′
        rv  = ren-vals R ei a eq pa ba
        pp  = ren-plain {k = k} kk ec eq
        eqO = plain-eq kk (ev ∥ₙ (a ∷ o)) (prim ds′ g) k ei ec σL pp
        fi₁ = subst (λ q → Fin σL (proj₂ q) F) eqO fi
        fi′ = subst (λ x → Fin σL (proj₂ (primK ds′ g ei a KK σL x)) F) eq fi₁
    in record
      { v-θ    = θ
      ; v-pt   = vp-low ρ (vlow (ev ∥ₙ (rn ∷ o)) ec kk (plain-ok kk (prim ds′ g) k ec pp ok) σL fi′)
      ; v-here = trans hc (trans (cong proj₁ eqO) (cong (λ x → proj₁ (primK ds′ g ei a KK σL x)) eq)) , hb , hf
                 , (pe , proj₁ rv , po) , (be , proj₁ (proj₂ rv) , bo)
      ; v-kr   = kr
      ; v-run  = ru }
