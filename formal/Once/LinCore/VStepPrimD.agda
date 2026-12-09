-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VStepPrimD — plan 0.159 R2b (D731): ★ step₀'S CASE AT A
-- PRIM WHOSE CODE STEP IS PROVED (`VPrimDone.PrimDone`): a node built in a
-- tagged cell (`VStepIn`), a sum built (`VStepTag`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ)
open import Data.List.Base using (List; _∷_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Flat using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr)

module Once.LinCore.VStepPrimD
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core fmt using (One; Defs; LTm)
open import Once.LinCore.Image fmt bw using (Codeᴵ; _⨾_; prim)
open import Once.LinCore.ImageRun fmt ans bw using (Ret; StepI)
open import Once.LinCore.HeldI fmt ans bw using (InvI)
open import Once.LinCore.Code fmt bw using (_∣_; _∥_; Slots; Stk; _∷ˢ_)
open import Once.LinCore.Values fmt bw using (MV; mone)
open import Once.LinCore.Events fmt ans bw using (Run; gives)
open import Once.LinCore.VCode fmt using (VFun)
open import Once.LinCore.Keys fmt bw using (module ProgramW; univ)
open import Relation.Binary.PropositionalEquality.Core using (refl)
open import Once.LinCore.VPrimDone fmt bw using (PrimDone; cell-in; cell-out; d-inl; d-inr; d-const; d-lam; d-lamω; d-lamωᶜ; d-unf; d-op)
import Once.LinCore.VRel
import Once.LinCore.VBaseR
import Once.LinCore.VStepIn
import Once.LinCore.VStepTag
import Once.LinCore.VStepOutM
import Once.LinCore.VStepHdr
import Once.LinCore.VStepHdrW
import Once.LinCore.VStepHdrU
import Once.LinCore.VLoad
import Once.LinCore.VLandOp
import Once.LinCore.VFit
import Data.Nat
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
open import Once.CCC.Machine.SMCore using (LocState; module LocState)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.LinCore.StepOp fmt ans bw using (module Agree)
open import Once.LinCore.VCode fmt using (module Machine; module Step)

module SP {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (P : List (VFun ℕ)) where
  open Once.LinCore.VRel.R fmt ans bw {FS} ds f ldConst fr wordOf using (T₀)
  open Once.LinCore.VBaseR.BR fmt ans bw {FS} ds f ldConst fr wordOf using (BaseR; module L)
  open L P using (Land)
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Once.LinCore.VLoad.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (LitOK)
  open Once.LinCore.VFit.F fmt bw {FS} ldConst fr using (FitS)
  open Agree {FS} U wordOf using (PrimOk)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; module Mem)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; module VState)
  open FlatMachine {FS} using (module FlatState)
  open FlatState using (floc)

  -- (each landing applied in place, not opened: an open applies its whole module, and VBase applies
  -- this one, so opens here cost VBase their modules' copies)
  land-done : ∀ {Δ} {ds′ : Defs Δ} {Es A B S U′} {g : LTm Δ A B} {k : Codeᴵ (Es ∣ B ∷ S) U′} {r : Ret U′ T₀}
                {es : Slots Es} {v : MV A} {w : MV B} {os : Stk S} {n n′ t σ h k₀}
            → LitOK → PrimDone g → (R : Run ds′ g mone v n (gives w n′) t)
            → (∀ fs → LocState.ev-log (floc fs) ≡ LocState.ev-log (Mem.loc (VState.vmem σ)) → PrimOk g v w t fs) → FitS σ
            → InvI (es ∥ v ∷ˢ os) r n h → BaseR (prim ds′ g ⨾ k) r (es ∥ v ∷ˢ os) n σ k₀
            → Land (StepI.i-prim {k = k} {r = r} {es = es} {os = os} R) σ k₀
  land-done lok (cell-in q) R ag fit inv b = Once.LinCore.VStepIn.SI.land-in-cell fmt ans bw {FS} ds f ldConst fr wordOf P q R inv b
  land-done lok (cell-out q) R ag fit inv b = Once.LinCore.VStepOutM.SM.land-outμ-cell fmt ans bw {FS} ds f ldConst fr wordOf P q R inv b
  land-done lok d-inl       R ag fit inv b = Once.LinCore.VStepTag.ST.land-inl fmt ans bw {FS} ds f ldConst fr wordOf P R inv b
  land-done lok d-lam       R ag fit inv b = Once.LinCore.VStepHdr.SH.land-lam fmt ans bw {FS} ds f ldConst fr wordOf P R inv b
  land-done lok d-lamω      R ag fit inv b = Once.LinCore.VStepHdrW.SW.land-lamω fmt ans bw {FS} ds f ldConst fr wordOf P R inv b
  land-done lok d-lamωᶜ     R ag fit inv b = Once.LinCore.VStepHdrW.SW.land-lamωᶜ fmt ans bw {FS} ds f ldConst fr wordOf P R inv b
  land-done lok d-unf       R ag fit inv b = Once.LinCore.VStepHdrU.SU.land-unf fmt ans bw {FS} ds f ldConst fr wordOf P R inv b
  land-done lok d-inr       R ag fit inv b = Once.LinCore.VStepTag.ST.land-inr fmt ans bw {FS} ds f ldConst fr wordOf P R inv b
  land-done lok d-const     R ag fit inv b = Once.LinCore.VStepTag.ST.land-lit fmt ans bw {FS} ds f ldConst fr wordOf P lok R inv b
  land-done lok d-op        R ag fit inv b = Once.LinCore.VLandOp.LO.land-op fmt ans bw {FS} ds f ldConst fr wordOf P R ag fit inv b
