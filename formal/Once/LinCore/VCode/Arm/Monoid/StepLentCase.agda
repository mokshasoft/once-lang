-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Monoid.StepLentCase — plan 0.159 T3b S6b (D768): ★★ THE BORROWED CASE-FORM
-- FOLD CALL AS A STEP OF THE BASE SIMULATION. `Arm.Monoid.StepCase.case-step`'s twin: at a related call
-- of a lent fold `Recognise.Verdict.lentRead` reads as the case form, the image's actual step leaves the
-- image on the rest of the predicted path (`Arm.Monoid.LentCaseForm.lentPath`, transported by
-- `Sim.AheadRun.ahead-step`); the machine runs the lent arm whole (`Sim.Step.LentCaseCall.lent-call`) and
-- is related at the path's end, the fold's tag on top, its log unchanged, the placement injective on what
-- is held there (the input `Unit` replaced by a tag: neither holds an id, `StepCase.held-dropT`). The
-- fold's run is plain, with no rounds (`LOut.r0`), so the rest enters no counted loop (D704). What it
-- leaves is `StepCase.STC.CaseStep`, the owned case form's.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_; _≤_)
import Data.Nat
import Data.Nat.Properties
open import Data.Bool.Base using (Bool; true; false)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (_,_)
open import Data.Empty using (⊥)
open import Function.Base using (case_of_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState)

module Once.LinCore.VCode.Arm.Monoid.StepLentCase
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; Tm; LF∙; μt; _⊗t_; shapeF; lentOn)
open import Once.LinCore.CoreOpt.Recognise.Monoid fmt using (monoidFold?; mcase)
open import Once.LinCore.CoreOpt.Recognise.MonoidInversion fmt using (BLIST; BOOL)
open import Once.LinCore.CoreOpt.Recognise.Verdict fmt using (lentRead)
open import Once.LinCore.CoreOpt.Recognise.LentInversion fmt using (lentRead-inv; lent-case)
open import Once.LinCore.Image.Machine fmt bw
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Image.Run fmt ans bw using (Ret; StepI)
open import Once.LinCore.Image.Simulation fmt ans bw using (StepsI; loops; OutI; module OutI)
open import Once.LinCore.Image.SimulationLoop fmt ans bw using (ctx)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; _∥_; Slots; Stk; _∷ˢ_; see; Cfg)
open import Once.LinCore.Image.Universe fmt bw
open import Once.LinCore.Core.Values fmt bw using (MV; mone; Trace; wsz)
open import Once.LinCore.Events.Semantics fmt ans bw using (ios)
open import Once.LinCore.Image.HoldsImage fmt ans bw using (InvH)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module Machine; module Step)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; cellW; muLay)
open import Once.LinCore.Lower fmt bw using (nameOf; idx)
open import Once.LinCore.VCode.Arm.Monoid.CaseForm fmt ans bw using (tag; tagMV; tag-mv)
open import Once.LinCore.VCode.Arm.Monoid.LentCaseForm fmt ans bw using (LentPath; module LentPath; lentPath; module LOut)
open import Once.LinCore.VCode.Arm.Monoid.Step fmt ans bw using (inj-less; clen; uncons; uc; loops-tr)
open import Once.LinCore.VCode.Arm.Monoid.StepCase fmt ans bw using (held-dropT; module STC)
open import Once.LinCore.VCode.Sim.Step.LentCaseCall fmt ans bw using (foldL; module LK)
open import Once.LinCore.VCode.Sim.TopOperandOwned fmt ans bw using (Inj)
open import Once.LinCore.VCode.Sim.AheadRun fmt ans bw using (ahead-step)
open import Once.CCC.Label using (e-fn)
import Once.LinCore.VCode.Sim.Relation

module STL {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
           (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
           (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
           (Pv : List (VFun ℕ))
           (fP : ∀ {Γ′} (ds′ : Defs Γ′) F {E A} {pa : SrcPath} (alg : Tm Γ′ E (LF∙ F A) A)
                   (p : (bsig (just E) (μt F) A , kfold {at = pa} ds′ F alg) ∈ allK (univ ds f)) {r}
               → monoidFold? ds′ F alg ≡ just r
               → Machine.findFn {FS} {ℕ} Data.Nat._≟_ ldConst fr Pv (e-fn (nameOf (idx p)))
                 ≡ just (Lowering.monoidFoldFun (univ ds f) (ProgramW.ncty ds f (univ ds f) refl) (idx p) (wsz E)
                           (cellW (muLay F) (wsz (LF∙ F (μt F)))) r))
           (fL : ∀ {Γ′} (ds′ : Defs Γ′) F {E A} {pa : SrcPath} (p : lentOn ≡ true) (alg : Tm Γ′ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A)
                   (q : (bsig (just (μt F ⊗t E)) One A , kbfold {at = pa} ds′ F p alg) ∈ allK (univ ds f)) {r}
               → lentRead ds′ F alg ≡ just r
               → Machine.findFn {FS} {ℕ} Data.Nat._≟_ ldConst fr Pv (e-fn (nameOf (idx q)))
                 ≡ just (Lowering.lentFoldFun (univ ds f) (ProgramW.ncty ds f (univ ds f) refl) (idx q) (wsz E) r)) where
  open ProgramW ds f (univ ds f) refl using (U)
  open In U using (CIn)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf using (VRelated; module VRelated; T₀; keep-by)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; module Mem)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; module VState; stepsS)
  open STC {FS} ds f ldConst fr wordOf Pv fP using (CaseStep; θ-subst)
  open LK {FS} ds f ldConst fr wordOf Pv fL using (lent-call)

  -- ★★ THE BORROWED CASE-FORM FOLD CALL, A STEP: any image step from the related call
  lent-step : ∀ {Γ′} {ds′ : Defs Γ′} {E Es S U′} {pa : SrcPath} {p : lentOn ≡ true}
                {alg : Tm Γ′ (LF∙ BLIST (μt BLIST) ⊗t E) (LF∙ BLIST BOOL) BOOL}
                {k : Codeᴵ ((μt BLIST ⊗t E) ∷ Es ∣ BOOL ∷ S) U′} {r : Ret U′ T₀}
                {es : Slots ((μt BLIST ⊗t E) ∷ Es)} {v : MV One} {os : Stk S} {n σ h} {c z : Bool}
                {sh′ U″} {c′ : Codeᴵ sh′ U″} {r′ : Ret U″ T₀} {m′ n′ t}
            → (V : VRelated (call (kbfold {at = pa} ds′ BLIST p alg) ⨾ k) r (es ∥ v ∷ˢ os) n σ)
            → InvH (es ∥ (v ∷ˢ os)) r n h → Inj (VRelated.v-θ V) h
            → lentRead ds′ BLIST alg ≡ just (mcase c z)
            → CIn (call (kbfold {at = pa} ds′ BLIST p alg) ⨾ k) → (k ≡ halted → ⊥)
            → StepI (call (kbfold {at = pa} ds′ BLIST p alg) ⨾ k) r (es ∥ v ∷ˢ os) n t c′ r′ m′ n′
            → CaseStep k r es os c′ r′ m′ n′ t σ
  lent-step {ds′ = ds′} {pa = pa} {p = p} {alg = alg} {k = k} {r = r} {es = es} {v = mone} {os = os} {n = n} {σ = σ} {c = c} {z = z}
            {c′ = c′} {r′ = r′} {m′ = m′} {n′ = n′} {t = t} V inv inj sf C nh st =
    case lentRead-inv ds′ BLIST alg sf of λ where
      (lent-case _ ca) → go (lentPath {ds = ds′} {at = pa} {p = p} ca (see es) n (ctx es refl os k r))
    where
      κ = kbfold {at = pa} ds′ BLIST p alg

      -- the predicted path split at its first step, its trace a variable
      split : ∀ {w : MV BOOL} {n″ mt}
            → (ps : StepsI (call κ ⨾ k) r (es ∥ mone ∷ˢ os) n mt k r (es ∥ w ∷ˢ os) n″) → ios mt ≡ []
            → tag w ≡ foldL c z (see es) → loops ps ≡ 0
            → CaseStep k r es os c′ r′ m′ n′ t σ
      split {w} {n″} ps nio val lz =
        case uncons ps (Data.Nat.Properties.n<1+n (clen k)) of λ where
          (uc st₀ rest refl lps) →
            case ahead-step U C st₀ rest nio nh st of λ where
              (rest′ , el , e₂ , et) →
                case lent-call V sf n″ of λ where
                  (N , σ′ , STEPS , (REL , TH) , LOG , KP , T) → record
                    { N = N ; x = foldL c z (see es) ; n″ = n″
                    ; rest = subst (λ q → StepsI c′ r′ m′ n′ _ k r q n″) (cong (λ q → es ∥ q ∷ˢ os) (EW w val)) rest′
                    ; nio = e₂ ; iot = et
                    ; zl = trans (loops-tr (cong (λ q → es ∥ q ∷ˢ os) (EW w val)) rest′) (trans el (trans (sym lps) lz))
                    ; base = subst (VRelated k r (es ∥ tagMV (foldL c z (see es)) ∷ˢ os) n″) (sym STEPS) REL
                    ; keep = keep-by {σ = σ} STEPS KP
                    ; tr = T
                    ; log = subst (λ σ₁ → LocState.ev-log (Mem.loc (VState.vmem σ₁)) ≡ LocState.ev-log (Mem.loc (VState.vmem σ))) (sym STEPS) LOG
                    ; inj′ = λ {h″} inv″ → subst (λ θ → Inj θ h″) (sym (trans (θ-subst (sym STEPS) REL) TH))
                                             (inj-less inj (held-dropT es mone (foldL c z (see es)) os r inv inv″)) }
        where
          -- the image's value is the tag
          EW : ∀ (w : MV BOOL) → tag w ≡ foldL c z (see es) → w ≡ tagMV (foldL c z (see es))
          EW w e = trans (sym (tag-mv w)) (cong tagMV e)

      go : LentPath ds′ pa p alg c z (see es) n (ctx es refl os k r) → CaseStep k r es os c′ r′ m′ n′ t σ
      go sp = split (OutI.steps (LentPath.path sp)) (LentPath.nio sp) (LOut.val (LentPath.lo sp))
                (trans (OutI.lp (LentPath.path sp)) (LOut.r0 (LentPath.lo sp)))
