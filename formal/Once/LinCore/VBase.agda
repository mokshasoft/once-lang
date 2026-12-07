-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VBase — plan 0.159 R2b (D706): ★ THE BASE RELATION of the
-- ahead simulation (`VRunAhead.Ahead`'s `R₀`), and its step at a fold call.
--
-- `Base`: the image's point related to the machine (`VRelated`), its code
-- halted-free (`HFree`: compiled code holds no `halted`; only a halting
-- op's step reaches one, and `step₀` answers that step by `VHalt`), and the
-- ids' placement one-to-one on what is held (`Inj`, the fold call's
-- premise). `HFree` gives `no-halted₀` at once, and the call's continuation
-- not `halted`.
--
-- `base-sum`: `BaseSim.step₀`'s case at a recognised list fold's call —
-- the machine runs the arm whole (`VSumStep.sum-step`), the image is left
-- on the predicted path's rest (`AheadR`), the log is the step's (none),
-- and the credit is the rest's loop entries, none (D704).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; z≤n)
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
open import Once.LinCore.ImageRun fmt ans bw using (Ret; StepI)
open import Once.LinCore.ImageSim fmt ans bw using (loops; isLoop)
open import Once.LinCore.Code fmt bw using (_∣_; _∥_; Slots; Stk; _∷ˢ_; Cfg; Sh)
open import Once.LinCore.Keys fmt bw using (allK; univ; Univ; module Univ; module In; module Program; module ProgramW)
open import Once.LinCore.Values fmt bw using (MV; mbase; mvF)
open import Once.LinCore.Events fmt ans bw using (er; OpPath; halted)
open import Once.LinCore.HeldI fmt ans bw using (InvH; InvI; module InvI)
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
import Once.LinCore.VRun
import Once.LinCore.VRunAhead
import Once.LinCore.VStepSum
import Once.LinCore.VSumStep
import Once.LinCore.Lower
import Once.LinCore.LayerSim
import Once.LinCore.Keys

------------------------------------------------------------------------
-- 1. ★ HALTED-FREE CODE: no `halted` on the code or in a loop's body
------------------------------------------------------------------------

mutual
  HFree : ∀ {sh U} → Codeᴵ sh U → Set
  HFree end        = ⊤
  HFree (i ⨾ k)    = HFreeI i × HFree k
  HFree (case a b) = HFree a × HFree b
  HFree (ecase a b) = HFree a × HFree b
  HFree halted     = ⊥

  HFreeI : ∀ {sh sh′} → Insᴵ sh sh′ → Set
  HFreeI (loop b) = HFree b
  {-# CATCHALL #-}
  HFreeI _        = ⊤

hf-nh : ∀ {sh U} {c : Codeᴵ sh U} → HFree c → c ≡ halted → ⊥
hf-nh () refl

------------------------------------------------------------------------
-- 2. ★ THE BASE RELATION, AND ITS STEP AT A FOLD CALL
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
  open Once.LinCore.VStepSum.SS fmt ans bw {FS} ds f ldConst fr wordOf Pv fP using (SumArch)
  open Once.LinCore.VSumStep.ST fmt ans bw {FS} ds f ldConst fr wordOf Pv fP using (SumStep; module SumStep; sum-step)

  -- ★ the base relation
  record BaseR {sh U′} (c : Codeᴵ sh U′) (r : Ret U′ T₀) (m : Cfg sh) (n : ℕ) (σ : VState) (k : ℕ) : Set where
    constructor base
    field
      rel : VRelated c r m n σ
      hf  : HFree c
      inj : ∀ {h} → InvH m r n h → Inj (VRelated.v-θ rel) h

  open Once.LinCore.VRunAhead.VA fmt ans bw {FS} ds f ldConst fr wordOf ι
         (λ {s} {x} {y₀} {tp} {L} {L′} → o-op {s} {x} {y₀} {tp} {L} {L′})
         (λ {s} {x} {tp} {L} {L′} → o-opend {s} {x} {tp} {L} {L′}) using (module Ahead)
  open Ahead {P = Pv} {v₀ = v₀} BaseR using (AheadR; ahead)

  -- no base point is halted
  no-halted₀ : ∀ {sh U′} {r : Ret U′ T₀} {m n σ k} → BaseR (halted {sh} {U′}) r m n σ k → ⊥
  no-halted₀ b = BaseR.hf b

  -- ★★ step₀ AT A FOLD CALL: the arm run whole, the image ahead on the predicted path
  module _ (A : SumArch) where
    base-sum : ∀ {Γ′} {ds′ : Defs Γ′} {E Es S U′} {alg : Tm Γ′ E (LF∙ LIST (Bt int)) (Bt int)}
                 {k : Codeᴵ (E ∷ Es ∣ Bt int ∷ S) U′} {r : Ret U′ T₀}
                 {es : Slots (E ∷ Es)} {v : MV (μt LIST)} {os : Stk S} {n σ h k₀} {c s hf}
                 {sh′ U″} {c′ : Codeᴵ sh′ U″} {r′ : Ret U″ T₀} {m′ n′ t}
             → sumFold? LIST alg ≡ just (c , s , hf)
             → (st : StepI (call (kfold ds′ LIST alg) ⨾ k) r (es ∥ v ∷ˢ os) n t c′ r′ m′ n′)
             → InvI (es ∥ v ∷ˢ os) r n h → CIn (call (kfold ds′ LIST alg) ⨾ k)
             → BaseR (call (kfold ds′ LIST alg) ⨾ k) r (es ∥ v ∷ˢ os) n σ k₀
             → Σ ℕ λ N → Σ ℕ λ k′ → (AheadR c′ r′ m′ n′ (stepsS Pv N σ) k′ ⊎ VHalt Pv c′ σ N)
                 × LocState.ev-log (lo (stepsS Pv N σ)) ≡ LocState.ev-log (lo σ) ++ evsOf t
                 × isLoop st + k′ ≤ Once.LinCore.LayerSim.vctrls fmt ans bw {FS} ldConst fr Pv N σ + k₀
    base-sum {σ = σ} {k₀ = k₀} {t = t} sf st inv C (base V (_ , hfk) inj) =
      case sum-step A V (InvI.i-h inv) (inj (InvI.i-h inv)) sf C (hf-nh hfk) st of λ where
        S → SumStep.N S , loops (SumStep.rest S) + 0
          , inj₁ (ahead (SumStep.rest S) (SumStep.nio S) (base (SumStep.base S) hfk (SumStep.inj′ S)) refl)
          , trans (SumStep.log S) (sym (trans (cong (λ z → LocState.ev-log (lo σ) ++ map ioEvent z) (SumStep.iot S)) (++-identityʳ _)))
          , subst (λ z → z + 0 ≤ _) (sym (SumStep.zl S)) z≤n
