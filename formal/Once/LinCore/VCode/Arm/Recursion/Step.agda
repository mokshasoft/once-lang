-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Recursion.Step — plan 0.159 arm 2 B (R1): ★★ THE TREE RECURSION'S CALL AS A STEP OF THE BASE
-- SIMULATION. `Arm.Monoid.Step.own-step`'s form, its answer any value of no cell (the recursion's: words): at a related
-- call of a fold, a run of the fold in the core (`RecOut`: nothing shown, plain, no round; R3's) gives the image's path
-- through the call (`Image.SimulationRun.simI`), which the image's actual step starts (`Sim.AheadRun.ahead-step`); the
-- machine's run of the call to the caller's next point at that run's value (R4's) relates its end. What
-- `Sim.Base.Recursion.land-rec` makes a `Land` of.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_; _≤_)
import Data.Nat
import Data.Nat.Properties
open import Data.Nat.Properties using (≤-trans; +-monoˡ-≤; +-monoʳ-≤; ≤-refl)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Empty using (⊥)
open import Function.Base using (case_of_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState)

module Once.LinCore.VCode.Arm.Recursion.Step
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; Tm; LF∙; μt; LTy; lcata; owns)
open import Once.LinCore.Image.Machine fmt bw
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Image.Run fmt ans bw using (Ret; StepI)
open import Once.LinCore.Image.Simulation fmt ans bw using (StepsI; loops; OutI; module OutI)
open import Once.LinCore.Image.SimulationLoop fmt ans bw using (ctx)
open import Once.LinCore.Image.SimulationRun fmt ans bw using (simI; ios-erase)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; _∥_; Slots; Stk; _∷ˢ_; see; Cfg)
open import Once.LinCore.Image.Universe fmt bw
open import Once.LinCore.Core.Values fmt bw using (MV; Trace)
open import Once.LinCore.Events.Semantics fmt ans bw using (Run; gives; cnt; ios; ios-weave; Heap)
open import Once.LinCore.Events.Spends fmt ans bw using (rounds)
open import Once.LinCore.Image.PlainRuns fmt ans bw using (Plain)
open import Once.LinCore.Image.Holds fmt ans bw using (own; held)
open import Once.LinCore.Image.HoldsImage fmt ans bw using (InvH; module InvH; OwnR)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module Machine; module Step)
open import Once.LinCore.VCode.Sim.TopOperandOwned fmt ans bw using (Inj)
open import Once.LinCore.VCode.Sim.AheadRun fmt ans bw using (ahead-step)
open import Once.LinCore.VCode.Arm.Monoid.Step fmt ans bw using (inj-less; clen; uncons; uc; loops-tr)
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Trace.Residue

-- the held counts after the top (the tree) is replaced by a value holding no cell: fewer
held-drop : ∀ {Es S U′ T} (es : Slots Es) {A B} (v : MV A) (w : MV B) (os : Stk S) (r : Ret U′ T) {n n″ h h″}
          → (∀ i → cnt w i ≡ 0)
          → InvH (es ∥ (v ∷ˢ os)) r n h → InvH (es ∥ (w ∷ˢ os)) r n″ h″ → ∀ i → h″ i ≤ h i
held-drop es v w os r {h = h} {h″ = h″} c0 inv inv″ i =
  subst (_≤ h i) (sym (InvH.i-exact inv″ i))
    (subst (λ z → (own es i + (z + held os i)) + OwnR r i ≤ h i) (sym (c0 i))
      (subst ((own es i + held os i) + OwnR r i ≤_) (sym (InvH.i-exact inv i))
        (+-monoˡ-≤ (OwnR r i) (+-monoʳ-≤ (own es i) (Data.Nat.Properties.m≤n+m (held os i) (cnt v i))))))

-- ★ the core's run of an owned fold: nothing shown, plain, no round (R3's)
record RecOut {Γ} (ds : Defs Γ) {E F A} (at : SrcPath) (alg : Tm Γ E (LF∙ F A) A) (e : MV E) (v : MV (μt F)) (n : ℕ) : Set where
  constructor rout
  field
    {w}  : MV A
    {n′} : ℕ
    {t}  : Trace
    run  : Run ds (lcata F {at = at} owns alg) e v n (gives w n′) t
    nio  : ios t ≡ []
    pl   : Plain run
    r0   : rounds run ≡ 0

module RS {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → Once.LinCore.Core.FlatTypes.⟦ b ⟧b → StoredValue FS)
          (Pv : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U)
  open In U using (CIn)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf using (VRelated; module VRelated; T₀; FrameKeep; keep-by)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; module Mem)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; module VState; stepsS)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr Pv using (Tr)

  -- ★ what the step leaves (`Arm.Monoid.Step.ST.SumStep`'s, at any answer): the image on the rest of the path, the
  -- machine related at its end
  record RecStep {E Es S U′ A} (k : Codeᴵ (E ∷ Es ∣ A ∷ S) U′) (r : Ret U′ T₀) (es : Slots (E ∷ Es)) (os : Stk S)
                 {sh′ U″} (c′ : Codeᴵ sh′ U″) (r′ : Ret U″ T₀) (m′ : Cfg sh′) (n′ : ℕ) (t : Trace) (σ : VState) : Set where
    field
      N    : ℕ
      x    : MV A
      n″   : ℕ
      {t₂} : Trace
      rest : StepsI c′ r′ m′ n′ t₂ k r (es ∥ x ∷ˢ os) n″
      nio  : ios t₂ ≡ []
      zl   : loops rest ≡ 0
      iot  : ios t ≡ []
      base : VRelated k r (es ∥ x ∷ˢ os) n″ (stepsS Pv N σ)
      log  : LocState.ev-log (Mem.loc (VState.vmem (stepsS Pv N σ))) ≡ LocState.ev-log (Mem.loc (VState.vmem σ))
      inj′ : ∀ {h″} → InvH (es ∥ (x ∷ˢ os)) r n″ h″ → Inj (VRelated.v-θ base) h″
      keep : FrameKeep σ (stepsS Pv N σ)
      tr   : Tr N σ

  private
    θ-subst : ∀ {sh U′} {c : Codeᴵ sh U′} {r : Ret U′ T₀} {m : Cfg sh} {n} {σ₁ σ₂ : VState} (e : σ₁ ≡ σ₂) (W : VRelated c r m n σ₁)
            → VRelated.v-θ (subst (VRelated c r m n) e W) ≡ VRelated.v-θ W
    θ-subst refl W = refl

  -- ★★ THE CALL, A STEP: from the core's run of the fold and the machine's call at any run's value
  rec-step : ∀ {Γ′} {ds′ : Defs Γ′} {F E Es S U′ A} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ F A) A}
               {k : Codeᴵ (E ∷ Es ∣ A ∷ S) U′} {r : Ret U′ T₀}
               {es : Slots (E ∷ Es)} {v : MV (μt F)} {os : Stk S} {n σ h}
               {sh′ U″} {c′ : Codeᴵ sh′ U″} {r′ : Ret U″ T₀} {m′ n′ t}
           → (V : VRelated (call (kfold {at = pa} ds′ F alg) ⨾ k) r (es ∥ v ∷ˢ os) n σ)
           → InvH (es ∥ (v ∷ˢ os)) r n h → Inj (VRelated.v-θ V) h
           → CIn (call (kfold {at = pa} ds′ F alg) ⨾ k) → (k ≡ halted → ⊥)
           → StepI (call (kfold {at = pa} ds′ F alg) ⨾ k) r (es ∥ v ∷ˢ os) n t c′ r′ m′ n′
           → (∀ (w : MV A) i → cnt w i ≡ 0)
           → RecOut ds′ pa alg (see es) v n
           → (∀ {w n₁ t₁} (run : Run ds′ (lcata F {at = pa} owns alg) (see es) v n (gives w n₁) t₁) → Plain run → ios t₁ ≡ []
                → ∀ n″ → Σ ℕ λ N → Σ VState λ σ′ → stepsS Pv N σ ≡ σ′
                   × Σ (VRelated k r (es ∥ w ∷ˢ os) n″ σ′) (λ W → VRelated.v-θ W ≡ VRelated.v-θ V)
                   × LocState.ev-log (Mem.loc (VState.vmem σ′)) ≡ LocState.ev-log (Mem.loc (VState.vmem σ))
                   × FrameKeep σ σ′
                   × Tr N σ)
           → RecStep k r es os c′ r′ m′ n′ t σ
  rec-step {ds′ = ds′} {F = F} {pa = pa} {alg = alg} {k = k} {r = r} {es = es} {v = v} {os = os} {n = n} {σ = σ}
           {c′ = c′} {r′ = r′} {m′ = m′} {n′ = n′} {t = t}
           V inv inj C nh st c0 ro lc =
    split (OutI.steps P) (trans (ios-weave (OutI.woven P)) (trans (ios-erase (RecOut.t ro)) (RecOut.nio ro)))
          (trans (OutI.lp P) (RecOut.r0 ro))
    where
      κ = kfold {at = pa} ds′ F alg
      P = simI (RecOut.run ro) (RecOut.pl ro) (ctx es refl os k r)

      split : ∀ {mt} → (ps : StepsI (call κ ⨾ k) r (es ∥ v ∷ˢ os) n mt k r (es ∥ RecOut.w ro ∷ˢ os) (RecOut.n′ ro)) → ios mt ≡ []
            → loops ps ≡ 0 → RecStep k r es os c′ r′ m′ n′ t σ
      split ps nio lz =
        case uncons ps (Data.Nat.Properties.n<1+n (clen k)) of λ where
          (uc st₀ rest refl lps) →
            case ahead-step U C st₀ rest nio nh st of λ where
              (rest′ , el , e₂ , et) →
                case lc (RecOut.run ro) (RecOut.pl ro) (RecOut.nio ro) (RecOut.n′ ro) of λ where
                  (N , σ′ , STEPS , (REL , TH) , LOG , KP , T) → record
                    { N = N ; x = RecOut.w ro ; n″ = RecOut.n′ ro
                    ; rest = rest′ ; nio = e₂ ; iot = et
                    ; zl = trans el (trans (sym lps) lz)
                    ; base = subst (VRelated k r (es ∥ RecOut.w ro ∷ˢ os) (RecOut.n′ ro)) (sym STEPS) REL
                    ; keep = keep-by {σ = σ} STEPS KP
                    ; tr = T
                    ; log = subst (λ σ₁ → LocState.ev-log (Mem.loc (VState.vmem σ₁)) ≡ LocState.ev-log (Mem.loc (VState.vmem σ))) (sym STEPS) LOG
                    ; inj′ = λ {h″} inv″ → subst (λ θ → Inj θ h″) (sym (trans (θ-subst (sym STEPS) REL) TH))
                                             (inj-less inj (held-drop es v (RecOut.w ro) os r (c0 (RecOut.w ro)) inv inv″)) }
