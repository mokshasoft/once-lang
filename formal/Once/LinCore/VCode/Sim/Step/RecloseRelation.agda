-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Step.RecloseRelation (was `VStepReclR`, T4b) — plan 0.159 R2b (D741): ★ A RECLOSE'S
-- RELATION, over an abstract next point. From `VCode.Sim.Step.Reclose.rc-core`'s
-- result, the relation at the point after the reclose (its names: the
-- environment's, the new cell's on top, the rest of the stack's), the
-- placement grown at the fresh id: `VCode.Sim.Step.Header.SH.Built`. Stated over any
-- point `L′`, so a step only instantiates it (no concrete lowering is
-- compared here).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc)
import Data.Nat
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; _∷_)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr)

module Once.LinCore.VCode.Sim.Step.RecloseRelation
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm)
open import Once.LinCore.Image.Machine fmt bw using (Codeᴵ)
open import Once.LinCore.Image.Run fmt ans bw using (Ret)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; _∥_; Slots; Stk; _∷ˢ_)
open import Once.LinCore.Image.Universe fmt bw using (univ; module ProgramW)
open import Once.LinCore.Core.Values fmt bw using (MV)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module Machine)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (Nm; _∥ₙ_; module St)
open import Once.LinCore.VCode.Lowering.PointLowering fmt bw using (module At)
open import Once.LinCore.VCode.Sim.Step.NodeIn fmt ans bw using (ext)
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Sim.Step.Header
import Once.LinCore.VCode.Sim.Step.Reclose

module RR {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (P : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf using (VRelated; T₀; vp-low; Root; rootFun)
  open At U ncty using (VLow; module VLow; codeOf)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; module VState)
  open Once.LinCore.VCode.Sim.Names.V fmt ans bw {FS} U wordOf ldConst using (ValN; CfgN; BelowN)
  open Once.LinCore.VCode.Sim.Step.Reclose.SR fmt ans bw {FS} ds f ldConst fr wordOf P using (RcOut; module RcOut; stR; envR; rdR; nextOf)
  open Once.LinCore.VCode.Sim.Step.Header.SH fmt ans bw {FS} ds f ldConst fr wordOf P using (Built)

  -- ★ the relation after a reclose, at its next point `L′`
  rc-rel : ∀ {F} {σ : VState} {θ j h c′ K ts ws Es S} {en : All (λ _ → Nm) Es} {ns₀ : All (λ _ → Nm) S}
             {es : Slots Es} {os : Stk S} {A} {a : MV A} {wa Y} {y : MV Y} {U′} {k : Codeᴵ (Es ∣ Y ∷ S) U′} {r : Ret U′ T₀} {n}
             (ρ : Root F) (L′ : VLow F k)
             (R : RcOut σ (codeOf F L′) θ j h c′ K ts ws en ns₀ es os a wa (F , ρ) (VLow.k L′) r)
         → VLow.nm L′ ≡ en ∥ₙ (_∷_ {x = Y} (c′ ∷ []) ns₀)
         → VState.blocks σ ≡ St.blks F → VState.frame σ ≡ fr (rootFun ρ)
         → ValN (rdR θ j σ (RcOut.m′ R)) (envR σ c′ ts ws) (c′ ∷ []) y
         → BelowN (St.fresh (VLow.σ L′)) (en ∥ₙ (_∷_ {x = Y} (c′ ∷ []) ns₀))
         → Built k r (es ∥ y ∷ˢ os) (suc n) σ θ j h
  rc-rel {F} {σ} {θ} {j} {h} {c′} {K} {ts} {ws} {en = en} {ns₀} {es} {os} {y = y} {k = k} {r} {n} ρ L′ R eq hb hf top bl =
    RcOut.N R , stR σ (codeOf F L′) c′ ts ws (RcOut.m′ R) , RcOut.EQ R , (rel′ , refl) , RcOut.fh R , RcOut.lg R , RcOut.fo R
    where
      σ′ = stR σ (codeOf F L′) c′ ts ws (RcOut.m′ R)
      rel′ : VRelated k r (es ∥ y ∷ˢ os) (suc n) σ′
      rel′ = record
        { v-θ    = ext θ j (nextOf σ)
        ; v-pt   = vp-low ρ L′
        ; v-here = refl , hb , hf
                 , subst (λ nm → CfgN (rdR θ j σ (RcOut.m′ R)) (envR σ c′ ts ws) nm (es ∥ y ∷ˢ os) × BelowN (St.fresh (VLow.σ L′)) nm) (sym eq)
                         ((RcOut.pE R , (top , RcOut.pS R)) , bl)
        ; v-kr   = RcOut.kr R
        ; v-run  = RcOut.hlt R }
