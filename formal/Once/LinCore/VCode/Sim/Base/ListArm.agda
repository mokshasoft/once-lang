-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Base.ListArm — plan 0.159 arm 5 (list-map) B2(a): ★★ THE BASE RELATION'S STEP AT A LIST
-- WRITE'S CALL. A fold the list write takes (`Lower.listOn`, `Lowering.listArm?`: its block's function the written
-- list's loop) owes, per key, the core's run of the fold (`o-run`) and the machine's run of the call at any run's
-- value (`o-call`, its answer at a placement of its own, one-to-one at the end's holds: `AccSite.WalkCall`'s form); the
-- call then lands (`land-list`: `Arm.Recursion.Step.RS.rec-stepG` over the image's path, the end's holds the image's
-- steps' (`Arm.Walk.Step.WS.inv-stepsI`), as the walk's site). `ListOwes`: every list key of the universe owes it (`Shape.OwedArmLands`: proved
-- where the cover reads the key, else owed).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _+_; _≤_; z≤n)
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.List.Properties using (++-identityʳ)
open import Data.Bool.Base using (true)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Function.Base using (case_of_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState)

module Once.LinCore.VCode.Sim.Base.ListArm
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; Tm; LF∙; μt; lcata; owns; borrows; Hold; algE; algF)
open import Once.LinCore.Image.Machine fmt bw using (Codeᴵ; kfold; Key; BSig; bsig; compᴵ)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Image.Run fmt ans bw using (Ret; StepI)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; _∥_; Slots; Stk; _∷ˢ_; see)
open import Once.LinCore.Image.Universe fmt bw using (allK; univ; module In; module ProgramW)
open import Once.LinCore.Core.Values fmt bw using (MV)
open import Once.LinCore.Image.HoldsImage fmt ans bw using (InvI; module InvI; InvH)
open import Once.LinCore.VCode.Sim.TopOperandOwned fmt ans bw using (Inj)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module Machine; module Step)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (listOn)
open import Once.LinCore.VCode.Arm.Recursion.Step fmt ans bw using (RecOutW; module RecOutW; module RS)
open import Once.LinCore.Image.Machine fmt bw using (halted)
open import Once.LinCore.Image.Simulation fmt ans bw using (loops; OutI; module OutI)
open import Once.LinCore.Image.SimulationLoop fmt ans bw using (ctx)
open import Once.LinCore.Image.SimulationRun fmt ans bw using (simI; ios-erase)
open import Once.LinCore.Events.Semantics fmt ans bw using (ios-weave)
open import Once.LinCore.VCode.Arm.Monoid.Step fmt ans bw using (clen)
open import Once.LinCore.VCode.Sim.Base.Relation fmt ans bw using (hf-nh)
open import Once.LinCore.Machine.OpStep fmt ans bw using (ioEvent)
open import Once.LinCore.VCode.Layers fmt ans bw using (locOf)
open import Data.Empty using (⊥)
open import Data.Nat using (_+_; _≤_; z≤n)
import Data.Nat.Properties
open import Data.List.Base using (_++_; map)
open import Data.List.Properties using (++-identityʳ)
open import Function.Base using (case_of_)
import Once.LinCore.VCode.Arm.Walk.Step
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe.Base using (just)
open import Once.LinCore.VCode.Arm.Recursion.Worded fmt ans bw using (Worded)
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Base.Relation
import Once.LinCore.VCode.Trace.Residue

module LA {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
          (Pv : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U)
  open In U using (CIn)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf using (VRelated; module VRelated; T₀; FrameKeep; FrameOK)
  open Once.LinCore.VCode.Sim.Base.Relation.BR fmt ans bw {FS} ds f ldConst fr wordOf using (BaseR; base; module L)
  open L Pv using (Land; land)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf using (frame-keep)
  open RS {FS} ds f ldConst fr wordOf Pv using (RecStep; module RecStep; rec-stepG)
  open Once.LinCore.VCode.Arm.Walk.Step.WS fmt ans bw {FS} ds f ldConst fr wordOf Pv using (inv-stepsI; inj-same)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; module Mem)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; module VState; stepsS)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr Pv using (Tr)

  -- ★ what a list write's key owes: the core's run of the fold, and the machine's run of the call at it; owned or
  -- (plan 0.159 arm 6) lent (`w`: the fold's hold, the key's slot `E′` and top `I`)
  record ListOwedW {Γ′} (ds′ : Defs Γ′) {F E E′ I A} (pa : SrcPath) (w : Hold F E E′ I) (alg : Tm Γ′ (algE w) (LF∙ (algF w) A) A) : Set where
    field
      o-run  : ∀ e v n → RecOutW ds′ pa w alg e v n
      o-call : ∀ {Es S U′} {k : Codeᴵ (E′ ∷ Es ∣ A ∷ S) U′} {r : Ret U′ T₀} {es : Slots (E′ ∷ Es)} {v : MV I}
                 {os : Stk S} {n σ h}
             → (V : VRelated (compᴵ ds′ (lcata F {at = pa} w alg) k) r (es ∥ v ∷ˢ os) n σ)
             → InvH (es ∥ (v ∷ˢ os)) r n h → Inj (VRelated.v-θ V) h → FrameOK σ → Worded v
             → ∀ n″ {h₀} → InvH (es ∥ (RecOutW.w (o-run (see es) v n) ∷ˢ os)) r n″ h₀
             → Σ ℕ λ N → Σ VState λ σ′ → stepsS Pv N σ ≡ σ′
                × Σ (VRelated k r (es ∥ RecOutW.w (o-run (see es) v n) ∷ˢ os) n″ σ′) (λ W → Inj (VRelated.v-θ W) h₀)
                × LocState.ev-log (Mem.loc (VState.vmem σ′)) ≡ LocState.ev-log (Mem.loc (VState.vmem σ))
                × FrameKeep σ σ′
                × Tr N σ

  -- an owned fold's
  ListOwed : ∀ {Γ′} (ds′ : Defs Γ′) {F E A} (pa : SrcPath) (alg : Tm Γ′ E (LF∙ F A) A) → Set
  ListOwed ds′ pa alg = ListOwedW ds′ pa owns alg

  module ListOwed = ListOwedW

  -- ★ every list write's key of the universe owes it
  record ListOwes : Set₁ where
    field
      owes-l : ∀ {Γ′} {ds′ : Defs Γ′} {F E A} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ F A) A}
             → (bsig (just E) (μt F) A , kfold {at = pa} ds′ F alg) ∈ allK U
             → listOn (kfold {at = pa} ds′ F alg) ≡ true → ListOwed ds′ pa alg

  -- ★ the call, a step: the image's path the core's run's (`simI`), the machine's call at the run's value, one-to-one at
  -- the end's holds, which the image's steps give
  -- the fold's call is one instruction before the code after it, owned or lent
  call-lt : ∀ {Γ′} {ds′ : Defs Γ′} {F E E′ I A Es S U′} {pa : SrcPath} (w : Hold F E E′ I) {alg : Tm Γ′ (algE w) (LF∙ (algF w) A) A}
              (k : Codeᴵ (E′ ∷ Es ∣ A ∷ S) U′) → clen k Data.Nat.< clen (compᴵ ds′ (lcata F {at = pa} w alg) k)
  call-lt owns        k = Data.Nat.Properties.n<1+n (clen k)
  call-lt (borrows p) k = Data.Nat.Properties.n<1+n (clen k)

  list-step : ∀ {Γ′} {ds′ : Defs Γ′} {F E E′ I A Es S U′} {pa : SrcPath} {w : Hold F E E′ I} {alg : Tm Γ′ (algE w) (LF∙ (algF w) A) A}
                {k : Codeᴵ (E′ ∷ Es ∣ A ∷ S) U′} {r : Ret U′ T₀}
                {es : Slots (E′ ∷ Es)} {v : MV I} {os : Stk S} {n σ}
                {sh′ U″} {c′ : Codeᴵ sh′ U″} {r′ : Ret U″ T₀} {m′ n′ t}
            → CIn (compᴵ ds′ (lcata F {at = pa} w alg) k) → (k ≡ halted → ⊥)
            → StepI (compᴵ ds′ (lcata F {at = pa} w alg) k) r (es ∥ v ∷ˢ os) n t c′ r′ m′ n′
            → ∀ {hh} → InvI (es ∥ v ∷ˢ os) r n hh
            → (ro : RecOutW ds′ pa w alg (see es) v n)
            → (∀ n″ {h₀} → InvH (es ∥ (RecOutW.w ro ∷ˢ os)) r n″ h₀ → Σ ℕ λ N → Σ VState λ σ′ → stepsS Pv N σ ≡ σ′
                 × Σ (VRelated k r (es ∥ RecOutW.w ro ∷ˢ os) n″ σ′) (λ W → Inj (VRelated.v-θ W) h₀)
                 × LocState.ev-log (Mem.loc (VState.vmem σ′)) ≡ LocState.ev-log (Mem.loc (VState.vmem σ))
                 × FrameKeep σ σ′
                 × Tr N σ)
            → RecStep k r es os c′ r′ m′ n′ t σ
  list-step {pa = pa} {w = w} {k = k} {r = r} {es = es} {os = os} C nh st inv ro lc =
    rec-stepG C nh (call-lt {pa = pa} w k) st (RecOutW.w ro) (RecOutW.n′ ro) (OutI.steps P)
      (trans (ios-weave (OutI.woven P)) (trans (ios-erase (RecOutW.t ro)) (RecOutW.nio ro))) (trans (OutI.lp P) (RecOutW.r0 ro))
      (case lc (RecOutW.n′ ro) END of λ where
        (N , σ′ , STEPS , (W , IJ) , LOG , KP , T) → N , σ′ , STEPS , (W , λ {h″} inv″ → inj-same END inv″ IJ) , LOG , KP , T)
    where
      P = simI (RecOutW.run ro) (RecOutW.pl ro) (ctx es refl os k r)
      END = InvI.i-h (Data.Product.Base.proj₂ (inv-stepsI (OutI.steps P) inv))

  -- ★★ the call lands, at a fold with what it owes
  land-list : ∀ {Γ′} {ds′ : Defs Γ′} {F E E′ I A Es S U′} {pa : SrcPath} {w : Hold F E E′ I} {alg : Tm Γ′ (algE w) (LF∙ (algF w) A) A}
                {k : Codeᴵ (E′ ∷ Es ∣ A ∷ S) U′} {r : Ret U′ T₀}
                {es : Slots (E′ ∷ Es)} {v : MV I} {os : Stk S} {n σ h k₀}
                {sh′ U″} {c′ : Codeᴵ sh′ U″} {r′ : Ret U″ T₀} {m′ n′ t}
            → ListOwedW ds′ pa w alg
            → (st : StepI (compᴵ ds′ (lcata F {at = pa} w alg) k) r (es ∥ v ∷ˢ os) n t c′ r′ m′ n′)
            → InvI (es ∥ v ∷ˢ os) r n h → CIn (compᴵ ds′ (lcata F {at = pa} w alg) k)
            → BaseR (compᴵ ds′ (lcata F {at = pa} w alg) k) r (es ∥ v ∷ˢ os) n σ k₀
            → Land st σ k₀
  land-list {w = owns} {σ = σ} {k₀ = k₀} {t = t} O st inv C (base V (_ , hfk) inj hfr fok) =
    case list-step C (hf-nh hfk) st inv (ListOwedW.o-run O _ _ _) (ListOwedW.o-call O V (InvI.i-h inv) (inj (InvI.i-h inv)) fok (Data.Product.Base.proj₁ (Data.Product.Base.proj₂ (Data.Product.Base.proj₁ (InvI.i-wd inv))))) of λ where
      S → land (RecStep.N S) (loops (RecStep.rest S) + 0) (RecStep.rest S) (RecStep.nio S)
               (base (RecStep.base S) hfk (RecStep.inj′ S) hfr (frame-keep {σ = σ} {τ = stepsS Pv (RecStep.N S) σ} (RecStep.keep S) fok)) refl
               (trans (RecStep.log S) (sym (trans (cong (λ z → LocState.ev-log (locOf {FS} ldConst fr σ) ++ map ioEvent z) (RecStep.iot S)) (++-identityʳ _))))
               (subst (λ z → z + 0 ≤ _) (sym (RecStep.zl S)) z≤n)
               (RecStep.tr S)
  land-list {w = borrows p} {σ = σ} {k₀ = k₀} {t = t} O st inv C (base V (_ , hfk) inj hfr fok) =
    case list-step C (hf-nh hfk) st inv (ListOwedW.o-run O _ _ _) (ListOwedW.o-call O V (InvI.i-h inv) (inj (InvI.i-h inv)) fok (Data.Product.Base.proj₁ (Data.Product.Base.proj₂ (Data.Product.Base.proj₁ (InvI.i-wd inv))))) of λ where
      S → land (RecStep.N S) (loops (RecStep.rest S) + 0) (RecStep.rest S) (RecStep.nio S)
               (base (RecStep.base S) hfk (RecStep.inj′ S) hfr (frame-keep {σ = σ} {τ = stepsS Pv (RecStep.N S) σ} (RecStep.keep S) fok)) refl
               (trans (RecStep.log S) (sym (trans (cong (λ z → LocState.ev-log (locOf {FS} ldConst fr σ) ++ map ioEvent z) (RecStep.iot S)) (++-identityʳ _))))
               (subst (λ z → z + 0 ≤ _) (sym (RecStep.zl S)) z≤n)
               (RecStep.tr S)
