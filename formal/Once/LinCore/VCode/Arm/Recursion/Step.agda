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
open import Data.Maybe.Base using (just)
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

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; Tm; LF∙; μt; LTy; lcata; owns; borrows; Hold; algE; algF)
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

-- ★ the core's run of a fold, owned or lent (`w`): nothing shown, plain, no round (R3's)
record RecOutW {Γ} (ds : Defs Γ) {F E E′ I A} (at : SrcPath) (h : Hold F E E′ I) (alg : Tm Γ (algE h) (LF∙ (algF h) A) A)
               (e : MV E′) (v : MV I) (n : ℕ) : Set where
  constructor rout
  field
    {w}  : MV A
    {n′} : ℕ
    {t}  : Trace
    run  : Run ds (lcata F {at = at} h alg) e v n (gives w n′) t
    nio  : ios t ≡ []
    pl   : Plain run
    r0   : rounds run ≡ 0

-- …an owned fold's
RecOut : ∀ {Γ} (ds : Defs Γ) {E F A} (at : SrcPath) (alg : Tm Γ E (LF∙ F A) A) (e : MV E) (v : MV (μt F)) (n : ℕ) → Set
RecOut ds pa alg e v n = RecOutW ds pa owns alg e v n

module RecOut = RecOutW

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

  -- ★★ A STRETCH OF CODE AS ONE STEP, from any code `c₀` to a code `k` after it (`clen k < clen c₀`) whose path the
  -- image takes (the core's run's, simulated) and the machine's run to its value, at a placement of its own (an
  -- allocation extends it, plan 0.159 arm 4): injective at the end's holds (`IJ`)
  rec-stepG : ∀ {E′ I Es S U′ A} {c₀ : Codeᴵ (E′ ∷ Es ∣ I ∷ S) U′}
                {k : Codeᴵ (E′ ∷ Es ∣ A ∷ S) U′} {r : Ret U′ T₀}
                {es : Slots (E′ ∷ Es)} {v : MV I} {os : Stk S} {n σ}
                {sh′ U″} {c′ : Codeᴵ sh′ U″} {r′ : Ret U″ T₀} {m′ n′ t}
            → CIn c₀ → (k ≡ halted → ⊥) → clen k Data.Nat.< clen c₀
            → StepI c₀ r (es ∥ v ∷ˢ os) n t c′ r′ m′ n′
            → ∀ (x : MV A) n₁
            → ∀ {mt} → (ps : StepsI c₀ r (es ∥ v ∷ˢ os) n mt k r (es ∥ x ∷ˢ os) n₁) → ios mt ≡ [] → loops ps ≡ 0
            → (Σ ℕ λ N → Σ VState λ σ′ → stepsS Pv N σ ≡ σ′
                   × Σ (VRelated k r (es ∥ x ∷ˢ os) n₁ σ′) (λ W → ∀ {h″} → InvH (es ∥ (x ∷ˢ os)) r n₁ h″ → Inj (VRelated.v-θ W) h″)
                   × LocState.ev-log (Mem.loc (VState.vmem σ′)) ≡ LocState.ev-log (Mem.loc (VState.vmem σ))
                   × FrameKeep σ σ′
                   × Tr N σ)
            → RecStep k r es os c′ r′ m′ n′ t σ
  rec-stepG {k = k} {r = r} {es = es} {v = v} {os = os} {σ = σ} C nh lt st x n₁ ps nio lz L =
    case uncons ps lt of λ where
      (uc st₀ rest refl lps) →
        case ahead-step U C st₀ rest nio nh st of λ where
          (rest′ , el , e₂ , et) →
            case L of λ where
              (N , σ′ , STEPS , (REL , IJ) , LOG , KP , T) → record
                { N = N ; x = x ; n″ = n₁
                ; rest = rest′ ; nio = e₂ ; iot = et
                ; zl = trans el (Data.Nat.Properties.m+n≡0⇒n≡0 _ (trans (sym lps) lz))
                ; base = subst (VRelated k r (es ∥ x ∷ˢ os) n₁) (sym STEPS) REL
                ; keep = keep-by {σ = σ} STEPS KP
                ; tr = T
                ; log = subst (λ σ₁ → LocState.ev-log (Mem.loc (VState.vmem σ₁)) ≡ LocState.ev-log (Mem.loc (VState.vmem σ))) (sym STEPS) LOG
                ; inj′ = λ {h″} inv″ → subst (λ θ → Inj θ h″) (sym (θ-subst (sym STEPS) REL)) (IJ inv″) }

  -- …at the placement kept, to a value holding no cell: the end's holds fewer (`held-drop`)
  rec-stepK : ∀ {E′ I Es S U′ A} {c₀ : Codeᴵ (E′ ∷ Es ∣ I ∷ S) U′}
                {k : Codeᴵ (E′ ∷ Es ∣ A ∷ S) U′} {r : Ret U′ T₀}
                {es : Slots (E′ ∷ Es)} {v : MV I} {os : Stk S} {n σ h}
                {sh′ U″} {c′ : Codeᴵ sh′ U″} {r′ : Ret U″ T₀} {m′ n′ t}
            → (V : VRelated c₀ r (es ∥ v ∷ˢ os) n σ)
            → InvH (es ∥ (v ∷ˢ os)) r n h → Inj (VRelated.v-θ V) h
            → CIn c₀ → (k ≡ halted → ⊥) → clen k Data.Nat.< clen c₀
            → StepI c₀ r (es ∥ v ∷ˢ os) n t c′ r′ m′ n′
            → ∀ (x : MV A) n₁ → (∀ i → cnt x i ≡ 0)
            → ∀ {mt} → (ps : StepsI c₀ r (es ∥ v ∷ˢ os) n mt k r (es ∥ x ∷ˢ os) n₁) → ios mt ≡ [] → loops ps ≡ 0
            → (Σ ℕ λ N → Σ VState λ σ′ → stepsS Pv N σ ≡ σ′
                   × Σ (VRelated k r (es ∥ x ∷ˢ os) n₁ σ′) (λ W → VRelated.v-θ W ≡ VRelated.v-θ V)
                   × LocState.ev-log (Mem.loc (VState.vmem σ′)) ≡ LocState.ev-log (Mem.loc (VState.vmem σ))
                   × FrameKeep σ σ′
                   × Tr N σ)
            → RecStep k r es os c′ r′ m′ n′ t σ
  rec-stepK {r = r} {es = es} {v = v} {os = os} V inv inj C nh lt st x n₁ c0 ps nio lz L =
    case L of λ where
      (N , σ′ , STEPS , (REL , TH) , LOG , KP , T) →
        rec-stepG C nh lt st x n₁ ps nio lz
          (N , σ′ , STEPS
          , (REL , λ {h″} inv″ → subst (λ θ → Inj θ h″) (sym TH) (inj-less inj (held-drop es v x os r c0 inv inv″)))
          , LOG , KP , T)

  -- ★★ …a fold's call, owned or lent: the image's path the core's run's (`simI`)
  rec-step : ∀ {Γ′} {ds′ : Defs Γ′} {F E E′ I Es S U′ A} {pa : SrcPath} {w : Hold F E E′ I} {alg : Tm Γ′ (algE w) (LF∙ (algF w) A) A}
               {k : Codeᴵ (E′ ∷ Es ∣ A ∷ S) U′} {r : Ret U′ T₀}
               {es : Slots (E′ ∷ Es)} {v : MV I} {os : Stk S} {n σ h}
               {sh′ U″} {c′ : Codeᴵ sh′ U″} {r′ : Ret U″ T₀} {m′ n′ t}
           → (V : VRelated (compᴵ ds′ (lcata F {at = pa} w alg) k) r (es ∥ v ∷ˢ os) n σ)
           → InvH (es ∥ (v ∷ˢ os)) r n h → Inj (VRelated.v-θ V) h
           → CIn (compᴵ ds′ (lcata F {at = pa} w alg) k) → (k ≡ halted → ⊥)
           → StepI (compᴵ ds′ (lcata F {at = pa} w alg) k) r (es ∥ v ∷ˢ os) n t c′ r′ m′ n′
           → (∀ (x : MV A) i → cnt x i ≡ 0)
           → (ro : RecOutW ds′ pa w alg (see es) v n)
           → (∀ n″ → Σ ℕ λ N → Σ VState λ σ′ → stepsS Pv N σ ≡ σ′
                   × Σ (VRelated k r (es ∥ RecOutW.w ro ∷ˢ os) n″ σ′) (λ W → VRelated.v-θ W ≡ VRelated.v-θ V)
                   × LocState.ev-log (Mem.loc (VState.vmem σ′)) ≡ LocState.ev-log (Mem.loc (VState.vmem σ))
                   × FrameKeep σ σ′
                   × Tr N σ)
           → RecStep k r es os c′ r′ m′ n′ t σ
  rec-step {w = owns} {k = k} {r = r} {es = es} {os = os} V inv inj C nh st c0 ro lc =
    rec-stepK V inv inj C nh (Data.Nat.Properties.n<1+n (clen k)) st (RecOutW.w ro) (RecOutW.n′ ro) (c0 (RecOutW.w ro)) (OutI.steps P)
      (trans (ios-weave (OutI.woven P)) (trans (ios-erase (RecOutW.t ro)) (RecOutW.nio ro))) (trans (OutI.lp P) (RecOutW.r0 ro))
      (lc (RecOutW.n′ ro))
    where P = simI (RecOutW.run ro) (RecOutW.pl ro) (ctx es refl os k r)
  rec-step {w = borrows p} {k = k} {r = r} {es = es} {os = os} V inv inj C nh st c0 ro lc =
    rec-stepK V inv inj C nh (Data.Nat.Properties.n<1+n (clen k)) st (RecOutW.w ro) (RecOutW.n′ ro) (c0 (RecOutW.w ro)) (OutI.steps P)
      (trans (ios-weave (OutI.woven P)) (trans (ios-erase (RecOutW.t ro)) (RecOutW.nio ro))) (trans (OutI.lp P) (RecOutW.r0 ro))
      (lc (RecOutW.n′ ro))
    where P = simI (RecOutW.run ro) (RecOutW.pl ro) (ctx es refl os k r)

  -- ★★ (plan 0.159 arm 5 B2) …a fold's call whose answer may hold cells: the machine's run at a placement of its own,
  -- injective at the end's holds (`rec-stepG`; an in-place list write's answer is its walked cells)
  rec-stepL : ∀ {Γ′} {ds′ : Defs Γ′} {F E E′ I Es S U′ A} {pa : SrcPath} {w : Hold F E E′ I} {alg : Tm Γ′ (algE w) (LF∙ (algF w) A) A}
                {k : Codeᴵ (E′ ∷ Es ∣ A ∷ S) U′} {r : Ret U′ T₀}
                {es : Slots (E′ ∷ Es)} {v : MV I} {os : Stk S} {n σ}
                {sh′ U″} {c′ : Codeᴵ sh′ U″} {r′ : Ret U″ T₀} {m′ n′ t}
            → CIn (compᴵ ds′ (lcata F {at = pa} w alg) k) → (k ≡ halted → ⊥)
            → StepI (compᴵ ds′ (lcata F {at = pa} w alg) k) r (es ∥ v ∷ˢ os) n t c′ r′ m′ n′
            → (ro : RecOutW ds′ pa w alg (see es) v n)
            → (∀ n″ → Σ ℕ λ N → Σ VState λ σ′ → stepsS Pv N σ ≡ σ′
                    × Σ (VRelated k r (es ∥ RecOutW.w ro ∷ˢ os) n″ σ′) (λ W → ∀ {h″} → InvH (es ∥ (RecOutW.w ro ∷ˢ os)) r n″ h″ → Inj (VRelated.v-θ W) h″)
                    × LocState.ev-log (Mem.loc (VState.vmem σ′)) ≡ LocState.ev-log (Mem.loc (VState.vmem σ))
                    × FrameKeep σ σ′
                    × Tr N σ)
            → RecStep k r es os c′ r′ m′ n′ t σ
  rec-stepL {w = owns} {k = k} {r = r} {es = es} {os = os} C nh st ro lc =
    rec-stepG C nh (Data.Nat.Properties.n<1+n (clen k)) st (RecOutW.w ro) (RecOutW.n′ ro) (OutI.steps P)
      (trans (ios-weave (OutI.woven P)) (trans (ios-erase (RecOutW.t ro)) (RecOutW.nio ro))) (trans (OutI.lp P) (RecOutW.r0 ro))
      (lc (RecOutW.n′ ro))
    where P = simI (RecOutW.run ro) (RecOutW.pl ro) (ctx es refl os k r)
  rec-stepL {w = borrows p} {k = k} {r = r} {es = es} {os = os} C nh st ro lc =
    rec-stepG C nh (Data.Nat.Properties.n<1+n (clen k)) st (RecOutW.w ro) (RecOutW.n′ ro) (OutI.steps P)
      (trans (ios-weave (OutI.woven P)) (trans (ios-erase (RecOutW.t ro)) (RecOutW.nio ro))) (trans (OutI.lp P) (RecOutW.r0 ro))
      (lc (RecOutW.n′ ro))
    where P = simI (RecOutW.run ro) (RecOutW.pl ro) (ctx es refl os k r)

