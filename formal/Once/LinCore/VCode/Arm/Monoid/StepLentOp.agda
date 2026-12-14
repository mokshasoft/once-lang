-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Monoid.StepLentOp — plan 0.159 T3b S6b (D768): ★★ THE BORROWED OP-FORM FOLD
-- CALL AS A STEP OF THE BASE SIMULATION. `Arm.Monoid.Step.sum-step`'s twin: at a related call of a lent
-- fold `Recognise.Verdict.lentRead` reads as the op form, the image's actual step leaves the image on the
-- rest of the predicted path (`Arm.Monoid.LentOpForm.lentOpPath`, transported by `Sim.AheadRun.ahead-step`);
-- the machine runs the lent arm whole (`Sim.Step.LentOpCall.lent-op-call`) and is related at the path's
-- end, the fold's value on top, its log unchanged, the placement injective on what is held there (the input
-- `Unit` replaced by an `Int`: `Step.held-drop`). The fold's run is plain, with no rounds (`LOOut.r0`), so
-- the rest enters no counted loop (D704). What it leaves is `Step.ST.SumStep`, the owned op form's.
--
-- (D798) The step is stated at any layer (`lent-step`), from the image's path over the fold's elements and
-- the machine's call to the same `FoldR`: a list's (`lent-op-step`) and a counter's (`lent-nat-step`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_; _≤_)
import Data.Nat
import Data.Nat.Properties
open import Data.Bool.Base using (Bool; true; false)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Empty using (⊥)
open import Function.Base using (case_of_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit; int)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState)

module Once.LinCore.VCode.Arm.Monoid.StepLentOp
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; Tm; LF∙; μt; Bt; _⊗t_; shapeF; lentOn; Sig)
open import Once.LinCore.CoreOpt.Recognise.Monoid fmt using (monoidFold?; mfold)
open import Once.LinCore.CoreOpt.Recognise.MonoidInversion fmt using (LIST; NAT; MonoidAlg; module MonoidAlg; NatAlg; module NatAlg)
open import Once.LinCore.CoreOpt.Recognise.Entry using (plus; Gen; g-lit)
open import Once.LinCore.CoreOpt.Recognise.Verdict fmt using (lentRead)
open import Once.LinCore.CoreOpt.Recognise.LentInversion fmt using (lentRead-inv; lent-op; lent-nat)
open import Once.LinCore.Image.Machine fmt bw
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Image.Run fmt ans bw using (Ret; StepI)
open import Once.LinCore.Image.Simulation fmt ans bw using (StepsI; loops; OutI; module OutI)
open import Once.LinCore.Image.SimulationLoop fmt ans bw using (ctx)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; _∥_; Slots; Stk; _∷ˢ_; see; Cfg)
open import Once.LinCore.Image.Universe fmt bw
open import Once.LinCore.Core.Values fmt bw using (MV; mone; mbase; Trace; wsz)
open import Once.LinCore.Events.Semantics fmt ans bw using (ios; er)
open import Once.LinCore.Image.HoldsImage fmt ans bw using (InvH)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module Machine; module Step)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; cellW; muLay)
open import Once.LinCore.Lower fmt bw using (nameOf; idx)
open import Once.LinCore.VCode.Arm.Monoid.ImageRun fmt ans bw using (FoldR; elems; nels)
open import Once.LinCore.VCode.Arm.Monoid.LentOpForm fmt ans bw using (lstL; natL; LOOut; module LOOut; LentOpPath; module LentOpPath; lentOpPath; lentNatPath)
open import Once.LinCore.VCode.Arm.Monoid.Step fmt ans bw using (inj-less; eta-int; held-drop; clen; uncons; uc; loops-tr; module ST)
open import Once.LinCore.VCode.Sim.Step.FoldCall fmt ans bw using (module SS)
open import Once.LinCore.VCode.Sim.Step.LentOpCall fmt ans bw using (module LOK)
open import Once.LinCore.VCode.Sim.TopOperandOwned fmt ans bw using (Inj)
open import Once.LinCore.VCode.Sim.AheadRun fmt ans bw using (ahead-step)
open import Once.CCC.Label using (e-fn)
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Trace.Residue
open import Data.Integer.Base using (ℤ)

module STO {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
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
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf using (VRelated; module VRelated; T₀; keep-by; FrameKeep)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; module Mem)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; module VState; stepsS)
  open ST {FS} ds f ldConst fr wordOf Pv fP using (SumStep; θ-subst)
  open SS {FS} ds f ldConst fr wordOf Pv fP using (MonoidArch)
  open LOK {FS} ds f ldConst fr wordOf Pv fP fL using (lent-op-call; lent-nat-call)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr Pv using (Tr)

  module _ (A : MonoidArch) where
    -- ★★ THE BORROWED OP-FORM FOLD CALL, A STEP, at any layer: from the image's path over the elements `xs` and
    -- the machine's call at any value `FoldR` names over them
    lent-step : ∀ {Γ′} {ds′ : Defs Γ′} {F E Es S U′} {pa : SrcPath} {p : lentOn ≡ true}
                  {alg : Tm Γ′ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) (Bt int)) (Bt int)}
                  {k : Codeᴵ ((μt F ⊗t E) ∷ Es ∣ Bt int ∷ S) U′} {r : Ret U′ T₀}
                  {es : Slots ((μt F ⊗t E) ∷ Es)} {v : MV One} {os : Stk S} {n σ h} {g : Gen} {s : Sig} {hf : Bool} {c : ℤ} {b} {xs : List ⟦ b ⟧b}
                  {sh′ U″} {c′ : Codeᴵ sh′ U″} {r′ : Ret U″ T₀} {m′ n′ t}
              → (V : VRelated (call (kbfold {at = pa} ds′ F p alg) ⨾ k) r (es ∥ v ∷ˢ os) n σ)
              → InvH (es ∥ (v ∷ˢ os)) r n h → Inj (VRelated.v-θ V) h
              → CIn (call (kbfold {at = pa} ds′ F p alg) ⨾ k) → (k ≡ halted → ⊥)
              → StepI (call (kbfold {at = pa} ds′ F p alg) ⨾ k) r (es ∥ v ∷ˢ os) n t c′ r′ m′ n′
              → LentOpPath ds′ pa p alg g s hf c xs (see es) n (ctx es refl os k r)
              → (∀ {x} → FoldR g s hf c xs x → ∀ n″ → Σ ℕ λ N → Σ VState λ σ′ → stepsS Pv N σ ≡ σ′
                    × Σ (VRelated k r (es ∥ mbase x ∷ˢ os) n″ σ′) (λ W → VRelated.v-θ W ≡ VRelated.v-θ V)
                    × LocState.ev-log (Mem.loc (VState.vmem σ′)) ≡ LocState.ev-log (Mem.loc (VState.vmem σ))
                    × FrameKeep σ σ′
                    × Tr N σ)
              → SumStep k r es os c′ r′ m′ n′ t σ
    lent-step {ds′ = ds′} {pa = pa} {p = p} {alg = alg} {k = k} {r = r} {es = es} {v = mone} {os = os} {n = n} {σ = σ}
              {g = g} {s = s} {hf = hf} {c = c} {xs = xs} {c′ = c′} {r′ = r′} {m′ = m′} {n′ = n′} {t = t}
              V inv inj C nh st sp lc =
      split (OutI.steps (LentOpPath.path sp)) (LentOpPath.nio sp) (LOOut.fr (LentOpPath.lo sp))
            (trans (OutI.lp (LentOpPath.path sp)) (LOOut.r0 (LentOpPath.lo sp)))
      where
        κ = kbfold {at = pa} ds′ _ p alg

        -- the predicted path split at its first step, its trace a variable
        split : ∀ {w : MV (Bt int)} {n″ mt}
              → (ps : StepsI (call κ ⨾ k) r (es ∥ mone ∷ˢ os) n mt k r (es ∥ w ∷ˢ os) n″) → ios mt ≡ []
              → FoldR g s hf c xs (er w) → loops ps ≡ 0
              → SumStep k r es os c′ r′ m′ n′ t σ
        split {w} {n″} ps nio fR lz =
          case uncons ps (Data.Nat.Properties.n<1+n (clen k)) of λ where
            (uc st₀ rest refl lps) →
              case ahead-step U C st₀ rest nio nh st of λ where
                (rest′ , el , e₂ , et) →
                  case lc fR n″ of λ where
                    (N , σ′ , STEPS , (REL , TH) , LOG , KP , T) → record
                      { N = N ; x = er w ; n″ = n″
                      ; rest = subst (λ z → StepsI c′ r′ m′ n′ _ k r z n″) (cong (λ z → es ∥ z ∷ˢ os) (eta-int w)) rest′
                      ; nio = e₂ ; iot = et
                      ; zl = trans (loops-tr (cong (λ z → es ∥ z ∷ˢ os) (eta-int w)) rest′) (trans el (trans (sym lps) lz))
                      ; base = subst (VRelated k r (es ∥ mbase (er w) ∷ˢ os) n″) (sym STEPS) REL
                      ; keep = keep-by {σ = σ} STEPS KP
                      ; tr = T
                      ; log = subst (λ σ₁ → LocState.ev-log (Mem.loc (VState.vmem σ₁)) ≡ LocState.ev-log (Mem.loc (VState.vmem σ))) (sym STEPS) LOG
                      ; inj′ = λ {h″} inv″ → subst (λ θ → Inj θ h″) (sym (trans (θ-subst (sym STEPS) REL) TH))
                                               (inj-less inj (held-drop es mone (er w) os r inv inv″)) }

    -- ★★ A LIST'S
    lent-op-step : ∀ {Γ′} {ds′ : Defs Γ′} {E Es S U′ b} {pa : SrcPath} {p : lentOn ≡ true}
                     {alg : Tm Γ′ (LF∙ (LIST b) (μt (LIST b)) ⊗t E) (LF∙ (LIST b) (Bt int)) (Bt int)}
                     {k : Codeᴵ ((μt (LIST b) ⊗t E) ∷ Es ∣ Bt int ∷ S) U′} {r : Ret U′ T₀}
                     {es : Slots ((μt (LIST b) ⊗t E) ∷ Es)} {v : MV One} {os : Stk S} {n σ h} {c g s hf}
                     {sh′ U″} {c′ : Codeᴵ sh′ U″} {r′ : Ret U″ T₀} {m′ n′ t}
                 → (V : VRelated (call (kbfold {at = pa} ds′ (LIST b) p alg) ⨾ k) r (es ∥ v ∷ˢ os) n σ)
                 → InvH (es ∥ (v ∷ˢ os)) r n h → Inj (VRelated.v-θ V) h
                 → lentRead ds′ (LIST b) alg ≡ just (mfold c g s hf)
                 → CIn (call (kbfold {at = pa} ds′ (LIST b) p alg) ⨾ k) → (k ≡ halted → ⊥)
                 → StepI (call (kbfold {at = pa} ds′ (LIST b) p alg) ⨾ k) r (es ∥ v ∷ˢ os) n t c′ r′ m′ n′
                 → SumStep k r es os c′ r′ m′ n′ t σ
    lent-op-step {ds′ = ds′} {b = b} {pa = pa} {p = p} {alg = alg} {k = k} {r = r} {es = es} {v = mone} {os = os} {n = n} V inv inj sf C nh st =
      case lentRead-inv ds′ (LIST b) alg sf of λ where
        (lent-op _ sa) → lent-step V inv inj C nh st (lentOpPath {ds = ds′} {at = pa} {p = p} sa (see es) n (ctx es refl os k r))
                           (λ fR → lent-op-call A V sf plus (MonoidAlg.addS sa) (MonoidAlg.genS sa) fR)

    -- ★★ (D798) A COUNTER'S
    lent-nat-step : ∀ {Γ′} {ds′ : Defs Γ′} {E Es S U′} {pa : SrcPath} {p : lentOn ≡ true}
                      {alg : Tm Γ′ (LF∙ NAT (μt NAT) ⊗t E) (LF∙ NAT (Bt int)) (Bt int)}
                      {k : Codeᴵ ((μt NAT ⊗t E) ∷ Es ∣ Bt int ∷ S) U′} {r : Ret U′ T₀}
                      {es : Slots ((μt NAT ⊗t E) ∷ Es)} {v : MV One} {os : Stk S} {n σ h} {c g s hf}
                      {sh′ U″} {c′ : Codeᴵ sh′ U″} {r′ : Ret U″ T₀} {m′ n′ t}
                  → (V : VRelated (call (kbfold {at = pa} ds′ NAT p alg) ⨾ k) r (es ∥ v ∷ˢ os) n σ)
                  → InvH (es ∥ (v ∷ˢ os)) r n h → Inj (VRelated.v-θ V) h
                  → lentRead ds′ NAT alg ≡ just (mfold c g s hf)
                  → CIn (call (kbfold {at = pa} ds′ NAT p alg) ⨾ k) → (k ≡ halted → ⊥)
                  → StepI (call (kbfold {at = pa} ds′ NAT p alg) ⨾ k) r (es ∥ v ∷ˢ os) n t c′ r′ m′ n′
                  → SumStep k r es os c′ r′ m′ n′ t σ
    lent-nat-step {ds′ = ds′} {pa = pa} {p = p} {alg = alg} {k = k} {r = r} {es = es} {v = mone} {os = os} {n = n} V inv inj sf C nh st =
      case lentRead-inv ds′ NAT alg sf of λ where
        (lent-nat _ na) → lent-step V inv inj C nh st (lentNatPath {ds = ds′} {at = pa} {p = p} na (see es) n (ctx es refl os k r))
                            (λ fR → lent-nat-call A V sf plus (NatAlg.addS na) fR)
