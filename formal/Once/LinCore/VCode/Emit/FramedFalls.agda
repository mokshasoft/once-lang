-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.FramedFalls — plan 0.159 step 4a (3f): ★ A FRAMED BODY'S SEGMENT THAT ENDS HALTED IS A RUN INTO A FAULT
-- (`StepSimulationWindowed.Falls`): up to its first halted state every state shows what the first did (`Seg.qt`), and that one
-- has faulted (`FramedFault`). The pushed frames change neither (`FramedGood.steps-onto`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; zero; suc; _≤_; _<_; s≤s; z≤n)
open import Data.List.Base using (List)
open import Once.Spec.Numerics using (TargetNum)
open import Once.Spec.Name using (CanonicalName)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Label using (EntryId)
open import Once.CCC.Machine.SMCore
open import Once.LinCore.Core.FlatTypes using (Base; Lit)
import Once.LinCore.VCode.Syntax

module Once.LinCore.VCode.Emit.FramedFalls (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) {FS : FrameSemantics}
  (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : Once.LinCore.VCode.Syntax.VFun fmt ℕ → ℕ) (VP : List (Once.LinCore.VCode.Syntax.VFun fmt ℕ))
  (k : ℕ) (ro : RegOps) (H : CanonicalName → ℕ) (C : AbstractTrace) (owner : EntryId) where

import Data.Nat
open import Data.Nat.Properties using (≤-refl; ≤-trans; n≤1+n; <-irrefl)
open import Data.Bool.Base using (true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong)
open Once.LinCore.VCode.Syntax fmt using (module Step; module Machine)
open import Once.LinCore.VCode.Layers fmt ans bw using (locOf; Obs; vctrls)
open import Once.LinCore.VCode.Emit.StepSimulation fmt ans bw using (Quiet)
open import Once.LinCore.VCode.Emit.StepSimulationWindowed fmt ans bw using (Falls)
open import Once.LinCore.VCode.Emit.Assemble fmt {FS} using (module Assemble)
open import Once.LinCore.VCode.Emit.FramedMem fmt {FS} ldConst using (ontoV)
open import Once.LinCore.VCode.Emit.FramedStep fmt {FS} using (Frames)
open import Once.LinCore.VCode.Emit.FramedGood fmt {FS} ldConst fr VP k ro H C owner using (Along; GoodS; steps-onto)
open import Once.LinCore.VCode.Emit.FramedBody fmt ans bw {FS} ldConst fr VP k ro H C owner using (vctrls-onto)
open import Once.LinCore.VCode.Emit.FramedFault fmt {FS} ldConst fr VP k ro H C owner using (running; flt-steps; module Flt; module Fltσ)
open Assemble ldConst fr VP k ro H C using (LitC)
open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (module Mem)
open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; module VState; stepsS)
import Once.LinCore.VCode.Trace.Residue
open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr VP using (before)

private
  hlt : VState → _
  hlt σ = LocState.halted (Mem.loc (VState.vmem σ))

  O : VState → _
  O σ = Obs {FS} ldConst fr (locOf {FS} ldConst fr σ)

  t≢f : true ≡ false → ⊥
  t≢f ()

  along-≤ : ∀ {m n σ} → m ≤ n → Along n σ → Along m σ
  along-≤ le L j l = L j (≤-trans l le)

  -- the first halted state
  first : ∀ K σ → hlt σ ≡ false → hlt (stepsS VP (suc K) σ) ≡ true
        → Σ ℕ λ K₁ → (K₁ ≤ K) × (hlt (stepsS VP (suc K₁) σ) ≡ true) × (hlt (stepsS VP K₁ σ) ≡ false)
  first zero    σ r h = 0 , z≤n , h , r
  first (suc K) σ r h = by (hlt (stepsS VP (suc K) σ)) refl
    where
      by : ∀ b → hlt (stepsS VP (suc K) σ) ≡ b → Σ ℕ λ K₁ → (K₁ ≤ suc K) × (hlt (stepsS VP (suc K₁) σ) ≡ true) × (hlt (stepsS VP K₁ σ) ≡ false)
      by true  q = let (K₁ , le , a , b) = first K σ r q in K₁ , ≤-trans le (n≤1+n K) , a , b
      by false q = suc K , ≤-refl , h , q

-- ★ from the peeled state, the pushed frames on
falls : LitC → ∀ A K {σ} → Along (suc K) σ → GoodS σ → hlt σ ≡ false → hlt (stepsS VP (suc K) σ) ≡ true
      → (∀ j → j < K → Quiet {FS} ldConst fr VP K σ j) → Falls {FS} ldConst fr VP (ontoV fr VP A σ)
falls lc A K {σ} L g r h qt = by (first K σ r h)
  where
    by : (Σ ℕ λ K₁ → (K₁ ≤ K) × (hlt (stepsS VP (suc K₁) σ) ≡ true) × (hlt (stepsS VP K₁ σ) ≡ false)) → Falls {FS} ldConst fr VP (ontoV fr VP A σ)
    by (K₁ , le , h₁ , r₁) = record
      { K     = K₁
      ; stops = trans (cong hlt (on (suc K₁) (s≤s le))) h₁
      ; fault = trans (cong (λ τ → LocState.faulted (Mem.loc (VState.vmem τ))) (on (suc K₁) (s≤s le)))
                      (Flt.is-fault (Fltσ.at-mem (flt-steps lc (suc K₁) (along-≤ (s≤s le) L) (running {σ} r))) h₁)
      ; quiet = λ j l → let q = shows j l in
                trans (proj₁ q) (sym (cong O (on j (≤-trans l (≤-trans le (n≤1+n K))))))
                , trans (vctrls-onto lc A j (along-≤ (≤-trans l (≤-trans le (n≤1+n K))) L) g) (proj₂ q) }
      where
        on : ∀ n → n ≤ suc K → stepsS VP n (ontoV fr VP A σ) ≡ ontoV fr VP A (stepsS VP n σ)
        on n l = steps-onto lc A n (along-≤ l L) g
        -- before the first halted state: what the start showed
        shows : ∀ j → j ≤ K₁ → (O σ ≡ O (stepsS VP j σ)) × (vctrls {FS} ldConst fr VP j σ ≡ 0)
        shows zero    l = refl , refl
        shows (suc j) l = at (qt j (≤-trans l le))
          where
            at : Quiet {FS} ldConst fr VP K σ j → _
            at (inj₂ q) = q
            at (inj₁ e) = ⊥-elim (<-irrefl refl (≤-trans (before {suc j} {K₁} σ (trans (cong proj₁ e) h) r₁) l))
