-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Monoid.StepCase — plan 0.159 T3b S6a (D768): ★★ THE CASE-FORM FOLD CALL AS A
-- STEP OF THE BASE SIMULATION. `Arm.Monoid.Step.sum-step`'s twin: at a related call of a fold read as
-- the case form, the image's actual step leaves the image on the rest of the predicted path
-- (`Arm.Monoid.CaseForm.casePath`, transported by `Sim.AheadRun.ahead-step`); the machine runs the
-- drain arm whole (`Sim.Step.CaseCall.case-call`) and is related at the path's end, the fold's tag on
-- top (the image's value is that tag: `CaseForm.COut.val`, `tag-mv`), its log unchanged, the
-- placement injective on what is held there. The fold's run is plain, with no rounds (`COut.r0`), so
-- the rest enters no counted loop (D704).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_; _≤_)
import Data.Nat
import Data.Nat.Properties
open import Data.Nat.Properties using (+-monoˡ-≤; +-monoʳ-≤; m≤n+m)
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

module Once.LinCore.VCode.Arm.Monoid.StepCase
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; Tm; LF∙; μt)
open import Once.LinCore.CoreOpt.Recognise.Monoid fmt using (monoidFold?; mcase)
open import Once.LinCore.CoreOpt.Recognise.MonoidInversion fmt using (BLIST; BOOL; CaseAlg; monoid-case; monoidFold-inv)
open import Once.LinCore.Image.Machine fmt bw
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Image.Run fmt ans bw using (Ret; StepI)
open import Once.LinCore.Image.Simulation fmt ans bw using (StepsI; loops; OutI; module OutI)
open import Once.LinCore.Image.SimulationLoop fmt ans bw using (ctx)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; _∥_; Slots; Stk; _∷ˢ_; see; Cfg; Sh)
open import Once.LinCore.Image.Universe fmt bw
open import Once.LinCore.Core.Values fmt bw using (MV; mone; minl; minr; Id; Trace; wsz)
open import Once.LinCore.Events.Semantics fmt ans bw using (cnt; ios; Heap)
open import Once.LinCore.Image.Holds fmt ans bw using (own; held)
open import Once.LinCore.Image.HoldsImage fmt ans bw using (InvH; module InvH; OwnR)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module Machine; module Step)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; cellW; muLay)
open import Once.LinCore.Lower fmt bw using (nameOf; idx)
open import Once.LinCore.VCode.Arm.Monoid.CaseForm fmt ans bw using (CasePath; module CasePath; casePath; module COut; tag; tagMV; tag-mv)
open import Once.LinCore.VCode.Arm.Monoid.Step fmt ans bw using (inj-less; clen; uncons; uc; loops-tr)
open import Once.LinCore.VCode.Sim.TopOperandOwned fmt ans bw using (Inj)
open import Once.LinCore.VCode.Sim.AheadRun fmt ans bw using (ahead-step)
open import Once.CCC.Label using (e-fn)
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Step.CaseCall
import Once.LinCore.VCode.Trace.Residue

-- a tag holds no id
cnt-tag : ∀ x i → cnt (tagMV x) i ≡ 0
cnt-tag false i = refl
cnt-tag true  i = refl

-- the held counts after the top (the list) is replaced by a tag: fewer
held-dropT : ∀ {Es S U′ T} (es : Slots Es) {A} (v : MV A) (x : Bool) (os : Stk S) (r : Ret U′ T) {n n″ h h″}
           → InvH (es ∥ (v ∷ˢ os)) r n h → InvH (es ∥ (tagMV x ∷ˢ os)) r n″ h″ → ∀ i → h″ i ≤ h i
held-dropT es v x os r {h = h} {h″ = h″} inv inv″ i =
  subst (_≤ h i) (sym (InvH.i-exact inv″ i))
    (subst (λ q → (own es i + (q + held os i)) + OwnR r i ≤ h i) (sym (cnt-tag x i))
      (subst ((own es i + held os i) + OwnR r i ≤_) (sym (InvH.i-exact inv i))
        (+-monoˡ-≤ (OwnR r i) (+-monoʳ-≤ (own es i) (m≤n+m (held os i) (cnt v i))))))

module STC {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
           (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
           (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
           (Pv : List (VFun ℕ))
           (fP : ∀ {Γ′} (ds′ : Defs Γ′) F {E A} {pa : SrcPath} (alg : Tm Γ′ E (LF∙ F A) A)
                   (p : (bsig (just E) (μt F) A , kfold {at = pa} ds′ F alg) ∈ allK (univ ds f)) {r}
               → monoidFold? ds′ F alg ≡ just r
               → Machine.findFn {FS} {ℕ} Data.Nat._≟_ ldConst fr Pv (e-fn (nameOf (idx p)))
                 ≡ just (Lowering.monoidFoldFun (univ ds f) (ProgramW.ncty ds f (univ ds f) refl) (idx p) (wsz E)
                           (cellW (muLay F) (wsz (LF∙ F (μt F)))) r)) where
  open ProgramW ds f (univ ds f) refl using (U)
  open In U using (CIn)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf using (VRelated; module VRelated; T₀; FrameKeep; keep-by)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; module Mem)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; module VState; stepsS)
  open Once.LinCore.VCode.Sim.Step.CaseCall.SK fmt ans bw {FS} ds f ldConst fr wordOf Pv fP using (case-call; foldT)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr Pv using (Tr)

  -- ★ what the step leaves: the image on the rest of the predicted path, the machine related at its end
  record CaseStep {E Es S U′} (k : Codeᴵ (E ∷ Es ∣ BOOL ∷ S) U′) (r : Ret U′ T₀) (es : Slots (E ∷ Es)) (os : Stk S)
                  {sh′ U″} (c′ : Codeᴵ sh′ U″) (r′ : Ret U″ T₀) (m′ : Cfg sh′) (n′ : ℕ) (t : Trace) (σ : VState) : Set where
    field
      N    : ℕ
      x    : Bool
      n″   : ℕ
      {t₂} : Trace
      rest : StepsI c′ r′ m′ n′ t₂ k r (es ∥ tagMV x ∷ˢ os) n″
      nio  : ios t₂ ≡ []
      zl   : loops rest ≡ 0
      iot  : ios t ≡ []
      base : VRelated k r (es ∥ tagMV x ∷ˢ os) n″ (stepsS Pv N σ)
      log  : LocState.ev-log (Mem.loc (VState.vmem (stepsS Pv N σ))) ≡ LocState.ev-log (Mem.loc (VState.vmem σ))
      inj′ : ∀ {h″} → InvH (es ∥ (tagMV x ∷ˢ os)) r n″ h″ → Inj (VRelated.v-θ base) h″
      keep : FrameKeep σ (stepsS Pv N σ)
      tr   : Tr N σ

  θ-subst : ∀ {sh U′} {c : Codeᴵ sh U′} {r : Ret U′ T₀} {m : Cfg sh} {n} {σ₁ σ₂ : VState} (e : σ₁ ≡ σ₂) (W : VRelated c r m n σ₁)
          → VRelated.v-θ (subst (VRelated c r m n) e W) ≡ VRelated.v-θ W
  θ-subst refl W = refl

  -- ★★ THE CASE-FORM FOLD CALL, A STEP: any image step from the related call
  case-step : ∀ {Γ′} {ds′ : Defs Γ′} {E Es S U′} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ BLIST BOOL) BOOL}
                {k : Codeᴵ (E ∷ Es ∣ BOOL ∷ S) U′} {r : Ret U′ T₀}
                {es : Slots (E ∷ Es)} {v : MV (μt BLIST)} {os : Stk S} {n σ h} {c z : Bool}
                {sh′ U″} {c′ : Codeᴵ sh′ U″} {r′ : Ret U″ T₀} {m′ n′ t}
            → (V : VRelated (call (kfold {at = pa} ds′ BLIST alg) ⨾ k) r (es ∥ v ∷ˢ os) n σ)
            → InvH (es ∥ (v ∷ˢ os)) r n h → Inj (VRelated.v-θ V) h
            → monoidFold? ds′ BLIST alg ≡ just (mcase c z)
            → CIn (call (kfold {at = pa} ds′ BLIST alg) ⨾ k) → (k ≡ halted → ⊥)
            → StepI (call (kfold {at = pa} ds′ BLIST alg) ⨾ k) r (es ∥ v ∷ˢ os) n t c′ r′ m′ n′
            → CaseStep k r es os c′ r′ m′ n′ t σ
  case-step {ds′ = ds′} {pa = pa} {alg = alg} {k = k} {r = r} {es = es} {v = v} {os = os} {n = n} {σ = σ} {c = c} {z = z}
            {c′ = c′} {r′ = r′} {m′ = m′} {n′ = n′} {t = t} V inv inj sf C nh st =
    case monoidFold-inv ds′ BLIST alg sf of λ where
      (monoid-case ca) → go (casePath {ds = ds′} {at = pa} ca (see es) v n (ctx es refl os k r))
    where
      κ = kfold {at = pa} ds′ BLIST alg

      -- the predicted path split at its first step, its trace a variable
      split : ∀ {w : MV BOOL} {n″ mt}
            → (ps : StepsI (call κ ⨾ k) r (es ∥ v ∷ˢ os) n mt k r (es ∥ w ∷ˢ os) n″) → ios mt ≡ []
            → tag w ≡ foldT c z v → loops ps ≡ 0
            → CaseStep k r es os c′ r′ m′ n′ t σ
      split {w} {n″} ps nio val lz =
        case uncons ps (Data.Nat.Properties.n<1+n (clen k)) of λ where
          (uc st₀ rest refl lps) →
            case ahead-step U C st₀ rest nio nh st of λ where
              (rest′ , el , e₂ , et) →
                case case-call V inv inj sf n″ of λ where
                  (N , σ′ , STEPS , (REL , TH) , LOG , KP , T) → record
                    { N = N ; x = foldT c z v ; n″ = n″
                    ; rest = subst (λ q → StepsI c′ r′ m′ n′ _ k r q n″) (cong (λ q → es ∥ q ∷ˢ os) (EW w val)) rest′
                    ; nio = e₂ ; iot = et
                    ; zl = trans (loops-tr (cong (λ q → es ∥ q ∷ˢ os) (EW w val)) rest′) (trans el (trans (sym lps) lz))
                    ; base = subst (VRelated k r (es ∥ tagMV (foldT c z v) ∷ˢ os) n″) (sym STEPS) REL
                    ; keep = keep-by {σ = σ} STEPS KP
                    ; tr = T
                    ; log = subst (λ σ₁ → LocState.ev-log (Mem.loc (VState.vmem σ₁)) ≡ LocState.ev-log (Mem.loc (VState.vmem σ))) (sym STEPS) LOG
                    ; inj′ = λ {h″} inv″ → subst (λ θ → Inj θ h″) (sym (trans (θ-subst (sym STEPS) REL) TH))
                                             (inj-less inj (held-dropT es v (foldT c z v) os r inv inv″)) }
        where
          -- the image's value is the tag
          EW : ∀ (w : MV BOOL) → tag w ≡ foldT c z v → w ≡ tagMV (foldT c z v)
          EW w e = trans (sym (tag-mv w)) (cong tagMV e)

      go : CasePath ds′ pa alg c z (see es) v n (ctx es refl os k r) → CaseStep k r es os c′ r′ m′ n′ t σ
      go sp = split (OutI.steps (CasePath.path sp)) (CasePath.nio sp) (COut.val (CasePath.co sp))
                (trans (OutI.lp (CasePath.path sp)) (COut.r0 (CasePath.co sp)))
