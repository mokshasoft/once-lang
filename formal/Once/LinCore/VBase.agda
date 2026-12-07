-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VBase — plan 0.159 R2b (D706/D707): ★ THE BASE SIMULATION'S
-- ASSEMBLY. The relation is `VBaseR.BaseR`; each step case lands in a light
-- record (`VBaseR.BR.L.Land`, made in its own module: `VBaseS` shuffles,
-- `VBaseSum` the fold call); here a landing becomes `BaseSim.step₀`'s
-- result (`toAhead`), the one place the simulation module is applied.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; z≤n)
open import Data.Nat.Properties using (≤-refl)
import Data.Nat
open import Data.Bool using (Bool)
open import Data.List using (List; []; _∷_; _++_; map)
open import Data.List.Properties using (++-identityʳ)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe using (Maybe; just)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Data.Empty using (⊥)
open import Function using (case_of_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers; Interp)
open import Once.LinCore.Flat using (Base; ⟦_⟧b; Lit; int)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)

module Once.LinCore.VBase
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core fmt using (One; Defs; LTm; Tm; LF∙; μt; Bt; Sig; sdom; scod; ⌜_⌝; toF)
open import Once.LinCore.CoreOpt fmt using (sumFold?)
open import Once.LinCore.NbEPLinCore fmt ans using (opF)
open import Once.LinCore.Image fmt bw using (Codeᴵ; Insᴵ; end; _⨾_; case; ecase; halted; loop; call; kfold; bsig)
open import Once.LinCore.ImageRun fmt ans bw using (Ret; StepI; Shuffle)
open import Once.LinCore.ImageSim fmt ans bw using (loops; isLoop; done)
open import Once.LinCore.Code fmt bw using (_∣_; _∥_; Slots; Stk; _∷ˢ_; Cfg; Sh)
open import Once.LinCore.Keys fmt bw using (allK; univ; Univ; module Univ; module In; module Program; module ProgramW)
open import Once.LinCore.Values fmt bw using (MV; mbase; mvF)
open import Once.LinCore.Events fmt ans bw using (er; OpPath; halted)
open import Once.LinCore.HeldI fmt ans bw using (InvH; InvI; module InvI)
open import Once.LinCore.VShuffle fmt ans bw using (Plumb)
open import Once.LinCore.Events fmt ans bw using (ios)
open import Once.LinCore.Total fmt ans bw using (WTr)
open import Once.LinCore.StepOp fmt ans bw using (module Agree; evsOf; ioEvent)
open import Once.LinCore.VCode fmt using (VFun; module Machine)
open import Once.LinCore.VLower fmt bw using (module Lowering; cellW; muLay)
open import Once.LinCore.Lower fmt bw using (nameOf; idx)
open import Once.LinCore.Values fmt bw using (wsz)
open import Once.LinCore.SumFoldRun fmt ans bw using (LIST)
open import Once.LinCore.VOff fmt ans bw using (Inj)
open import Once.CCC.Label using (e-fn)
import Once.LinCore.BudgetSound
import Once.LinCore.VRel
import Once.LinCore.VBaseR
open import Once.LinCore.VBaseR fmt ans bw using (HFree; hf-nh)
import Once.LinCore.VRun
import Once.LinCore.VRunAhead
import Once.LinCore.Lower
import Once.LinCore.LayerSim
import Once.LinCore.Keys

------------------------------------------------------------------------
-- ★ THE ASSEMBLY
------------------------------------------------------------------------

module BB {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ι : Interp)
          (o-op : ∀ {s : Sig} {x : MV ⌜ sdom s ⌝} {y₀ tp L L′}
                → OpPath (opF s (toF (sdom s) (er x))) tp (inj₁ y₀) → WTr (Once.LinCore.BudgetSound.W.Wι fmt ans bw ι) L tp L′
                → ∀ fs → LocState.ev-log (FlatMachine.FlatState.floc {FS} fs) ≡ L
                → Agree.OpVal {FS} (Program.U ds f) wordOf s x (mvF (scod s) y₀) (evsOf tp) fs)
          (o-opend : ∀ {s : Sig} {x : MV ⌜ sdom s ⌝} {tp L L′} → s ∈ Univ.ops (Program.U ds f)
                → OpPath (opF s (toF (sdom s) (er x))) tp (inj₂ halted) → WTr (Once.LinCore.BudgetSound.W.Wι fmt ans bw ι) L tp L′
                → ∀ fs → LocState.ev-log (FlatMachine.FlatState.floc {FS} fs) ≡ L
                → Agree.OpHalt {FS} (Program.U ds f) wordOf s x (evsOf tp) fs)
          (Pv : List (VFun ℕ)) (v₀ : Machine.VState {FS} {ℕ} Data.Nat._≟_ ldConst fr)
          (fP : ∀ {Γ′} (ds′ : Defs Γ′) F {E A} (alg : Tm Γ′ E (LF∙ F A) A)
                  (p : (bsig (just E) (μt F) A , kfold ds′ F alg) ∈ allK (univ ds f)) {r}
              → sumFold? F alg ≡ just r
              → Machine.findFn {FS} {ℕ} Data.Nat._≟_ ldConst fr Pv (e-fn (nameOf (idx p)))
                ≡ just (Lowering.sumFoldFun (univ ds f) (ProgramW.ncty ds f (univ ds f) refl) (idx p) (wsz E)
                          (cellW (muLay F) (wsz (LF∙ F (μt F)))) r)) where
  open In (Program.U ds f) using (CIn)
  open Once.LinCore.VRel.R fmt ans bw {FS} ds f ldConst fr wordOf using (VRelated; module VRelated; T₀)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; stepsS)
  open Once.LinCore.VRun.VR fmt ans bw {FS} ds f ldConst fr wordOf ι
         (λ {s} {x} {y₀} {tp} {L} {L′} → o-op {s} {x} {y₀} {tp} {L} {L′})
         (λ {s} {x} {tp} {L} {L′} → o-opend {s} {x} {tp} {L} {L′}) using (lo; VHalt)
  open Once.LinCore.VBaseR.BR fmt ans bw {FS} ds f ldConst fr wordOf using (BaseR; base; module BaseR; module L)
  open L Pv using (Land; land)
  open Once.LinCore.VRunAhead.VA fmt ans bw {FS} ds f ldConst fr wordOf ι
         (λ {s} {x} {y₀} {tp} {L} {L′} → o-op {s} {x} {y₀} {tp} {L} {L′})
         (λ {s} {x} {tp} {L} {L′} → o-opend {s} {x} {tp} {L} {L′}) using (module Ahead)
  open Ahead {P = Pv} {v₀ = v₀} BaseR using (AheadR; ahead)

  -- ★ a case's landing, as `BaseSim.step₀` gives it
  toAhead : ∀ {sh U′ sh′ U″} {c : Codeᴵ sh U′} {r : Ret U′ T₀} {m n t} {c′ : Codeᴵ sh′ U″} {r′ : Ret U″ T₀} {m′ n′ σ k}
            {st : StepI c r m n t c′ r′ m′ n′}
          → Land st σ k
          → Σ ℕ λ N → Σ ℕ λ k′ → (AheadR c′ r′ m′ n′ (stepsS Pv N σ) k′ ⊎ VHalt Pv c′ σ N)
              × LocState.ev-log (lo (stepsS Pv N σ)) ≡ LocState.ev-log (lo σ) ++ evsOf t
              × isLoop st + k′ ≤ Once.LinCore.LayerSim.vctrls fmt ans bw {FS} ldConst fr Pv N σ + k
  toAhead (land N k′ path nio b cred log bound) = N , k′ , inj₁ (ahead path nio b cred) , log , bound
