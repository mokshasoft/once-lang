-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Step.HeaderUnfold (was `VStepHdrU`, T4b) — plan 0.159 R2b (D735): ★ AN UNFOLD BUILT
-- (`lunf`) over `VCode.Sim.Step.Header`'s core: a ν cell, words 1 and 4 the observation's
-- block (`kobs`), 2–3 the coalgebra-and-seed's copy and free, then the pair.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_; _≤_)
import Data.Nat
import Data.Nat.Properties
open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore

module Once.LinCore.VCode.Sim.Step.HeaderUnfold
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; LTy; _⊗t_; lunf; Coalg)
open import Once.LinCore.Machine.OpStep fmt ans bw using (ioEvent)
open import Once.LinCore.Image.Machine fmt bw
open import Once.LinCore.Image.Run fmt ans bw using (Ret; StepI)
open import Once.LinCore.Image.Simulation fmt ans bw using (done)
open import Once.LinCore.Image.HoldsImage fmt ans bw using (InvH; module InvH; InvI; module InvI)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; _∥_; Slots; Stk; _∷ˢ_)
open import Once.LinCore.Image.Universe fmt bw
open import Once.LinCore.Core.Values fmt bw using (MV; mone; mnu; szν; wsz; hdr)
open import Once.LinCore.Events.Semantics fmt ans bw using (Run; gives)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module Machine; module Step)
open import Once.LinCore.VCode.Compile.Lower fmt bw
open import Once.LinCore.VCode.Lowering.PointLowering fmt bw
open import Once.LinCore.VCode.Sim.TopOperandOwned fmt ans bw using (Inj)
open import Once.LinCore.VCode.Sim.Base.Relation fmt ans bw using (inj-less; invH-unique)
open import Once.LinCore.VCode.Sim.PrimRunView fmt ans bw using (prun; unf-inv)
open import Once.LinCore.Lower fmt bw using (idx)
open import Once.LinCore.VCode.Sim.Step.NodeIn fmt ans bw using (ext)
open import Once.LinCore.VCode.Machine.BuildHeader fmt ans bw using (hdrPs; mk4)
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Sim.Base.Relation
import Once.LinCore.VCode.Sim.Step.Header

module SU {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (P : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open In U using (inCc; inFc; inO)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf
  open Pk U ncty using (plain-uf)
  open At U ncty using (VLow; vlow; module VLow; Next; module Next; nextAt; codeOf)
  open VRelW {FS} U wordOf using (vnu; vv-len)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; module VState)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (gets-len; freshV-ge)
  open Once.LinCore.VCode.Sim.Names.V fmt ans bw {FS} U wordOf ldConst using (ValN; belowA-up)
  open Once.LinCore.VCode.Sim.Step.Header.SH fmt ans bw {FS} ds f ldConst fr wordOf P using (HdrOut; module HdrOut; hdr-core; BuiltT; land-alloc; rdH; envH; stH; nextOf; fz-up)
  open Once.LinCore.VCode.Sim.Base.Relation.BR fmt ans bw {FS} ds f ldConst fr wordOf using (BaseR; module L)
  open L P using (Land)

  -- ★ an unfold (`lunf`): words 1 and 4 the observation's block, 2–3 the coalgebra-and-seed's copy and free
  step-unf : ∀ {Δ} {ds′ : Defs Δ} {F₁ S₁ Es S U′}
               {k : Codeᴵ (Es ∣ LTy.Nu F₁ ∷ S) U′} {r : Ret U′ T₀} {es : Slots Es} {os : Stk S} {p : MV (Coalg F₁ S₁ ⊗t S₁)} {n σ h}
           → (V : VRelated (prim ds′ (lunf {F = F₁} {S = S₁}) ⨾ k) r (es ∥ p ∷ˢ os) n σ) → InvH (es ∥ (p ∷ˢ os)) r n h → FrameOK σ
           → BuiltT k r (es ∥ mnu (szν F₁ S₁ , n) p ∷ˢ os) (suc n) σ (VRelated.v-θ V) (szν F₁ S₁ , n) h
  step-unf {F₁ = F₁} {S₁} {k = k} {r} {es} {os} {p} {n} {σ} {h}
    record { v-θ = θ ; v-pt = vp-low {F} ρ L@(vlow (en ∥ₙ (na ∷ ns₀)) ((nS , o) , ec) kk ok σL fi)
           ; v-here = (hc , hb , hf , (pe , (pv , po)) , (be , (bv , bo))) ; v-kr = kr ; v-run = ru } inv fok =
    HdrOut.N O , _ , HdrOut.EQ O , (rel′ , refl) , HdrOut.fh O , HdrOut.lg O , HdrOut.fo O , HdrOut.tr O
    where
      c   = St.fresh σL
      Nx  = nextAt F L (tt , plain-uf refl refl L)
      L′  = Next.L′ Nx
      cK  = codeOf F L′
      pz  = hdrPs c (idx (inO o nS)) (idx (inCc (ncty nS))) (idx (inFc (ncty nS))) (idx (inO o nS))
      j   = (szν F₁ S₁ , n)
      W₁  = wsz (Coalg F₁ S₁ ⊗t S₁)
      lna : length na ≡ W₁
      lna = trans (sym (gets-len (VState.env σ) na (proj₁ (proj₂ pv)))) (vv-len (proj₂ (proj₂ pv)))
      O = hdr-core {σ = σ} {θ = θ} {j = j} {h = h} cK c (hdr + W₁) pz en ns₀ es os p na (proj₁ pv) r (trans hc (Next.at Nx))
                   pe be (proj₁ (proj₂ pv)) (proj₂ (proj₂ pv)) bv po bo
                   (mk4 (freshV-ge 4 (suc c))) (subst (λ q → suc (4 + q) ≤ hdr + W₁) (sym lna) Data.Nat.Properties.≤-refl)
                   kr inv (InvH.i-above inv j Data.Nat.Properties.≤-refl) fok ru
      top : ValN (rdH θ j σ (HdrOut.m′ O)) (envH σ c pz) (c ∷ []) (mnu {F = F₁} {S = S₁} j p)
      top = _ , HdrOut.gtop O , vnu (inO o nS , refl) (ncty nS , refl) (ncty nS , refl) (inO o nS , refl) (HdrOut.pA O) (HdrOut.at O) (HdrOut.lb O)
      up = Data.Nat.Properties.<⇒≤ (fz-up c)
      rel′ : VRelated k r (es ∥ mnu j p ∷ˢ os) (suc n) (stH σ cK c pz (HdrOut.m′ O))
      rel′ = record
        { v-θ    = ext θ j (nextOf σ)
        ; v-pt   = vp-low ρ L′
        ; v-here = refl , hb , hf , (HdrOut.pE O , (top , HdrOut.pS O))
                 , (belowA-up en be up , ((fz-up c ∷ []) , belowA-up ns₀ bo up))
        ; v-kr   = HdrOut.kr O
        ; v-run  = HdrOut.hlt O }

  land-unf : ∀ {Δ} {ds′ : Defs Δ} {F₁ S₁ Es S U′}
               {k : Codeᴵ (Es ∣ LTy.Nu F₁ ∷ S) U′} {r : Ret U′ T₀} {es : Slots Es} {os : Stk S} {p : MV (Coalg F₁ S₁ ⊗t S₁)} {w n n′ t σ h k₀}
           → (R : Run ds′ (lunf {F = F₁} {S = S₁}) mone p n (gives w n′) t)
           → InvI (es ∥ p ∷ˢ os) r n h → BaseR (prim ds′ (lunf {F = F₁} {S = S₁}) ⨾ k) r (es ∥ p ∷ˢ os) n σ k₀
           → Land (StepI.i-prim {k = k} {r = r} {es = es} {os = os} R) σ k₀
  land-unf R = land-alloc step-unf R (unf-inv (prun R))
