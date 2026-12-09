-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VRunTr — plan 0.159 R4 (D744): ★ VLOWERED WITH THE
-- RESIDUE'S TRACE. `VLoweredT`: a `VLowered` and, for each run it gives
-- (a whole run's end, a cut run), the trace `VRes.VR.Tr` of the VCode
-- machine's steps up to it — what the windowed emission (`EmitStepG`,
-- `LayerSimG.lowered-ofG`) reads the residue `HypR` off, with no `Reach`.
--
-- `vloweredT`: a `VStepSim` (whose steps carry their traces) gives it, by
-- `VRun.VR.Whole`'s own induction (`Whole.ends-tr`, `Whole.from-tr`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ)
import Data.Nat
open import Data.List using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers; Interp)
open import Once.LinCore.Flat using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState)
open import Once.CCC.Machine.Flat using (module FlatMachine)

module Once.LinCore.VRunTr
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core fmt using (Sig; sdom; scod; ⌜_⌝; toF; LTm; One; Defs)
open import Once.LinCore.NbEPLinCore fmt ans using (opF)
open import Once.LinCore.Events fmt ans bw using (er; OpPath; halted)
open import Once.LinCore.Values fmt bw using (MV; mvF)
open import Once.LinCore.Code fmt bw using (Sh; _∣_; start)
open import Once.LinCore.Image fmt bw using (Codeᴵ)
open import Once.LinCore.ImageRun fmt ans bw using (Ret; []ʳ)
open import Once.LinCore.ImageSim fmt ans bw using (StepsI)
open import Once.LinCore.Total fmt ans bw using (World; module World; WTr)
open import Once.LinCore.StepOp fmt ans bw using (module Agree; evsOf)
open import Once.LinCore.Keys fmt bw using (Univ; module Univ; module Program)
open import Once.LinCore.Lowered fmt ans bw using (Final; mainᴵ)
open import Once.LinCore.LayerSim fmt ans bw using (VLowered; module VLowered)
open import Once.LinCore.VCode fmt using (VFun; module Machine)
open import Once.LinCore.VRun fmt ans bw using (module VR)
import Once.LinCore.BudgetSound
import Once.LinCore.VRes

------------------------------------------------------------------------
-- ★ THE RECORD
------------------------------------------------------------------------

module T {FS : FrameSemantics} (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) where

  -- ★★ VLowered, each run it gives with the trace of the machine's steps to it
  record VLoweredT {Γ} (ds : Defs Γ) (f : LTm Γ One One) (W : World) (σ₀ : World.WSt W) : Set₁ where
    field
      V : VLowered {FS} ldConst fr ds f W σ₀
      ends-tr : ∀ {sh U′ t L′} {c′ : Codeᴵ sh U′} {r′ : Ret U′ (One ∷ [] ∣ One ∷ [])} {m′ n′}
              → (run : StepsI (mainᴵ ds f) []ʳ start 1 t c′ r′ m′ n′) → (w : WTr W σ₀ t L′) → (fin : Final c′ r′)
              → Once.LinCore.VRes.VR.Tr fmt {FS} ldConst fr (VLowered.vprog V) (proj₁ (VLowered.ends V run w fin)) (VLowered.v-start V)
      from-tr : ∀ {sh U′ t L′} {c′ : Codeᴵ sh U′} {r′ : Ret U′ (One ∷ [] ∣ One ∷ [])} {m′ n′}
              → (run : StepsI (mainᴵ ds f) []ʳ start 1 t c′ r′ m′ n′) → (w : WTr W σ₀ t L′)
              → Once.LinCore.VRes.VR.Tr fmt {FS} ldConst fr (VLowered.vprog V) (proj₁ (VLowered.from-startC V run w)) (VLowered.v-start V)

------------------------------------------------------------------------
-- ★★ A SIMULATION GIVES IT
------------------------------------------------------------------------

module VT {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ι : Interp)
          (o-op : ∀ {s : Sig} {x : MV ⌜ sdom s ⌝} {y₀ tp L L′}
                → OpPath (opF s (toF (sdom s) (er x))) tp (inj₁ y₀) → WTr (Once.LinCore.BudgetSound.W.Wι fmt ans bw ι) L tp L′
                → ∀ fs → LocState.ev-log (FlatMachine.FlatState.floc {FS} fs) ≡ L
                → Agree.OpVal {FS} (Program.U ds f) wordOf s x (mvF (scod s) y₀) (evsOf tp) fs)
          (o-opend : ∀ {s : Sig} {x : MV ⌜ sdom s ⌝} {tp L L′} → s ∈ Univ.ops (Program.U ds f)
                → OpPath (opF s (toF (sdom s) (er x))) tp (inj₂ halted) → WTr (Once.LinCore.BudgetSound.W.Wι fmt ans bw ι) L tp L′
                → ∀ fs → LocState.ev-log (FlatMachine.FlatState.floc {FS} fs) ≡ L
                → Agree.OpHalt {FS} (Program.U ds f) wordOf s x (evsOf tp) fs) where
  open VR {FS} ds f ldConst fr wordOf ι (λ {s} {x} {y₀} {tp} {L} {L′} → o-op {s} {x} {y₀} {tp} {L} {L′})
          (λ {s} {x} {tp} {L} {L′} → o-opend {s} {x} {tp} {L} {L′}) using (VStepSim; module Whole)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VProg; VState)
  open T {FS} ldConst fr using (VLoweredT)

  -- ★★ the joint, with the traces
  vloweredT : ∀ {P : VProg} {v₀ : VState} → VStepSim P v₀ → VLoweredT ds f (Once.LinCore.BudgetSound.W.Wι fmt ans bw ι) []
  vloweredT {P} {v₀} S = record
    { V       = Whole.vlowered {P} {v₀} S
    ; ends-tr = Whole.ends-tr {P} {v₀} S
    ; from-tr = Whole.from-tr {P} {v₀} S }
