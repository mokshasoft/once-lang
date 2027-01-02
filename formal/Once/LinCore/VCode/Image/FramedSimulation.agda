-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Image.FramedSimulation — plan 0.159 step 4a (3e): ★ THE EMITTED PROGRAM SIMULATES THE VCODE ONE, functions with a
-- frame register among its own. What `Emit.FramedWhole` asks of a program (`Parts`), from its checks: of the plain
-- functions the step over the plain program (`Emit.StepResidue`), of the framed ones their code's form (`FramedF`), of
-- both where a call lands (`Image.FramedPlaces`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

import Once.Spec.Name
open import Data.Nat.Base using (ℕ)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)

module Once.LinCore.VCode.Image.FramedSimulation (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) {FS : FrameSemantics} where

import Data.Nat
open import Data.Nat.Base using (_≤_; _<_; s≤s; z≤n)
open import Data.Nat.Properties using (≤-trans; <-irrefl; <⇒<ᵇ)
open import Data.Bool.Base using (Bool; true; false; not; _∧_; if_then_else_)
open import Data.Maybe.Base using (just)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.Bool.Base
import Data.List.Relation.Unary.All
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.CCC.Label using (EntryId)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open import Once.CCC.Machine.SMCore
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; module Machine; vcallt; _⨾_)
open import Once.LinCore.VCode.Compile.Emit fmt using (module EmitAt)
open import Once.LinCore.VCode.Compile.FrameSize using (round; round-≥)
open import Once.LinCore.VCode.Check.Soundness fmt using (targetsF; callsF; retF; module Valid)
open import Once.LinCore.VCode.Emit.ImageFacts fmt {FS} using (NamesU)
open import Once.LinCore.VCode.Image.EveryInstruction fmt {FS} using (LdC)
open import Once.LinCore.VCode.Emit.RegisterResidue fmt {FS} using (Inst)
open import Once.LinCore.VCode.Emit.FramedStep fmt {FS} using (NoFrame)
open import Once.LinCore.VCode.Emit.FramedPush fmt {FS} using (end)
open import Once.LinCore.VCode.Emit.StepKind using (still; words)
open import Once.LinCore.VCode.Emit.StepSimulation fmt ans bw using (kindC)
open import Once.LinCore.VCode.Emit.StepSimulationWindowed fmt ans bw using (StepSimG)
import Once.LinCore.VCode.Compile.High
import Once.LinCore.VCode.Emit.Assemble
import Once.LinCore.VCode.Emit.FramedBody
import Once.LinCore.VCode.Emit.FramedDecided
import Once.LinCore.VCode.Emit.FramedLock
import Once.LinCore.VCode.Emit.FramedMap
import Once.LinCore.VCode.Emit.FramedWhole
import Once.LinCore.VCode.Emit.NoPush
import Once.LinCore.VCode.Emit.RunningFunction
import Once.LinCore.VCode.Emit.Segment
import Once.LinCore.VCode.Emit.Start
import Once.LinCore.VCode.Emit.Step
import Once.LinCore.VCode.Emit.StepImageFacts
import Once.LinCore.VCode.Emit.StepResidue
import Once.LinCore.VCode.Emit.Vop
import Once.LinCore.VCode.Image.FramedPlaces
import Once.LinCore.VCode.Image.FramedProgram

module Simulation (ldConst : ∀ {b} → Lit b → AbstractInstr) (ld : LdC ldConst) (nf : ∀ {b} (v : Lit b) → NoFrame (ldConst v))
                  (k : ℕ) (ro : RegOps) (H : Once.Spec.Name.CanonicalName → ℕ) (free : EntryId → Bool) (I : Inst ro)
                  (kg : k ≤ FrameSemantics.fs-gp FS) (mainF : VFun ℕ) (VP : List (VFun ℕ)) where
  open EmitAt ldConst k ro H using (regFramed; rF; bareAt)
  open EmitAt.Prog ldConst k ro H free using (progC; frOf; bare; alignOf)
  open Once.LinCore.VCode.Image.FramedProgram.FramedProgram fmt ans bw {FS} ldConst ld k ro H free using (Checked; pieces; code≡)
  open Once.LinCore.VCode.Emit.Vop.PushCover fmt {FS} ldConst k ro H free using (CovF; FramedF)
  open Valid ldConst k ro H using (validF)

  -- ★ the two programs: the one the plain step is of, and the one emitted
  C R : AbstractTrace
  C = Once.LinCore.VCode.Emit.FramedMap.code fmt {FS} ldConst k ro H (pieces mainF VP)
  R = Once.LinCore.VCode.Emit.FramedMap.emit fmt {FS} ldConst k ro H (pieces mainF VP)

  private
    module Flat = FlatStepsAPI {FS}
    module As = Once.LinCore.VCode.Emit.Assemble.Assemble fmt {FS} ldConst frOf VP k ro H C using (LitC; Rel)
    module RF = Once.LinCore.VCode.Emit.RunningFunction fmt {FS} ldConst frOf VP using (RunsAt; module RunsAt)
    module Pls = Once.LinCore.VCode.Image.FramedPlaces.Places fmt ans bw {FS} ldConst ld k ro H free frOf using (module At)
    module St (ef : FrameSemantics.Frame FS) (er : Registers FS) = Once.LinCore.VCode.Emit.Start.Start fmt ans bw {FS} ldConst frOf VP k ro H C mainF ef er using (fs₁; start-fs; v₀)
    module Sg = Once.LinCore.VCode.Emit.Segment.Segments fmt ans bw {FS} ldConst frOf VP k ro H C I using (Bare)
    open Machine {FS} {ℕ} Data.Nat._≟_ ldConst frOf using (VState; module VState; findFn)

    t≢f : true ≡ false → ⊥
    t≢f ()

  module _ (lc : As.LitC) (nu : NamesU (mainF ∷ VP)) (tm : targetsF mainF ≡ true)
           (ts : All (λ f → targetsF f ≡ true) VP) (cs : All Checked VP)
           (pv : All (λ f → validF f ≡ true × callsF VP f ≡ true × CovF f) VP)
           (hp : Once.LinCore.VCode.Compile.High.Search.heldP fmt ldConst k ro H mainF VP C ≡ true) where
    private
      -- a function with a frame register is covered as one
      framedF : ∀ {f} → CovF f → regFramed f ≡ true → FramedF f
      framedF {f} (_ , b , _) q = by (Once.LinCore.VCode.Emit.NoPush.Covered.regFramed-cov fmt {FS} ldConst k ro H free f b)
        where
          by : regFramed f ≡ false ⊎ FramedF f → FramedF f
          by (inj₁ n) = ⊥-elim (t≢f (trans (sym q) n))
          by (inj₂ F) = F

      -- … so the register is the target's
      reg : All (λ f → regFramed f ≡ true → regIn FS rF ≡ true) VP
      reg = Data.List.Relation.Unary.All.map (λ {f} (_ , _ , c) q → below k (proj₂ (proj₂ (framedF {f} c q))) kg) pv
        where
          t-true : ∀ {b} → Data.Bool.Base.T b → b ≡ true
          t-true {true} _ = refl
          below : ∀ n {m} → 1 < n → n ≤ m → (n Data.Nat.∸ 1 Data.Nat.<ᵇ m) ≡ true
          below (ℕ.suc n) _ l = t-true (<⇒<ᵇ l)

      module P  = Pls.At mainF VP reg nu tm ts cs
      module SI = Once.LinCore.VCode.Emit.StepImageFacts.Steps.ImageFacts fmt ans bw {FS} ldConst frOf VP k ro H free C I
                    kg lc mainF (code≡ mainF VP) nu (λ _ → refl) pv hp using (Plain; bareOf; own-found)
      module SR = Once.LinCore.VCode.Emit.StepResidue.Steps.ImageFacts fmt ans bw {FS} ldConst frOf VP k ro H free C I
                    kg lc mainF (code≡ mainF VP) nu (λ _ → refl) pv hp using (stepR)
      module FM = Once.LinCore.VCode.Emit.FramedMap fmt {FS} ldConst k ro H using (bd-bd; bd-go; bd-hd; spot)

    -- a function of the program with no frame register
    Plain : VFun ℕ → Set
    Plain = SI.Plain

    module W = Once.LinCore.VCode.Emit.FramedWhole fmt ans bw {FS} ldConst frOf VP k ro H C R (VFun.name mainF) P.FN P.Pl P.En P.Hd P.Bd P.M using (Parts; WRel; obsW; step; w-pl; w-st)

    private
      module FB = Once.LinCore.VCode.Emit.FramedBody fmt ans bw {FS} ldConst frOf VP k ro H C (VFun.name mainF) using (FBody; b-ins)
      module FD = Once.LinCore.VCode.Emit.FramedDecided fmt ans bw {FS} ldConst frOf VP k ro H C (VFun.name mainF) using (fun-of)

      -- a function with a frame register: its frame has words
      wide : ∀ f → regFramed f ≡ true → frOf f ≡ 0 → ⊥
      wide f q = words-in (bare f) (not-bare _ (bareAt f) (free (VFun.name f)) q)
        where
          not-bare : ∀ a b c → (a ∧ not b) ≡ true → (c ∧ b) ≡ false
          not-bare true  false true  _ = refl
          not-bare true  false false _ = refl
          not-bare true  true  _ ()
          not-bare false _ _ ()
          words-in : ∀ b {a l n} → b ≡ false → (if b then 0 else round a l (ℕ.suc n)) ≡ 0 → ⊥
          words-in false {a} {l} {n} _ z = <-irrefl refl (subst (1 ≤_) z (≤-trans (s≤s z≤n) (round-≥ a l (ℕ.suc n))))

      -- a framed function's code that moves no frame is no push and no call
      no-words : ∀ {σ} → FB.FBody (VState.code σ) → kindC (VState.code σ) ≡ still → Sg.Bare σ
      no-words b s = record { frame0 = λ e w _ → ⊥-elim (apart (trans (sym s) (trans (cong (kindC) e) w))) ; top0 = λ e → ⊥-elim (no-top (subst FB.FBody e b)) }
        where
          apart : still ≡ words → ⊥
          apart ()
          no-top : ∀ {g as rs c} → FB.FBody (vcallt g as rs ⨾ c) → ⊥
          no-top (FB.b-ins () _)

    parts : W.Parts Plain
    parts = record
      { lc     = lc
      ; finds  = λ {q} e g → plain-or q e (P.finds e g)
      ; bodies = P.of-framed (Data.List.Relation.Unary.All.map (λ {f} (_ , _ , c) q → FD.fun-of nf f (proj₁ (proj₂ (framedF {f} c q)))) pv)
      ; big    = P.of-framed (Data.List.Relation.Unary.All.map (λ {f} _ q → wide f q) pv)
      ; bd-go  = FM.bd-go P.ps P.rg P.os
      ; bd-hd  = FM.bd-hd P.ps P.rg P.os
      ; bd-bd  = FM.bd-bd P.ps P.rg P.os
      ; obsC   = Once.LinCore.VCode.Emit.Step.Steps.obsRel fmt ans bw {FS} ldConst frOf VP k ro H free C I
      ; stepP  = λ {F} {σ} p at L r w → SR.stepR (inj₁ L) (λ _ → SI.bareOf p {σ} (RF.RunsAt.at at) (RF.RunsAt.frm at)) r w
      ; stepF  = λ b s L r w → SR.stepR (inj₁ L) (λ _ → no-words b s) r w
      ; stepB  = λ L → let (n , fs′ , ch , r , c , m , _) = Once.LinCore.VCode.Emit.Step.Steps.stepRet fmt ans bw {FS} ldConst frOf VP k ro H free C I lc L in n , fs′ , ch , r , c , m
      }
      where
        plain-or : ∀ q {F} {Go Bd : Set} → findFn VP q ≡ just F → ((regFramed F ≡ false) × Go) ⊎ Bd → (Plain F × Go) ⊎ Bd
        plain-or q e (inj₁ (r , g)) = inj₁ ((SI.own-found q e , r) , g)
        plain-or q e (inj₂ x)       = inj₂ x

    -- ★★ THE WINDOWED STEP SIMULATION OF THE PROGRAM EMITTED, from main's start
    stepSim : ∀ ef er → As.Rel (St.v₀ ef er) (St.fs₁ ef er) → RF.RunsAt Plain mainF (St.v₀ ef er) → Plain mainF
            → StepSimG {FS} ldConst frOf VP (St.v₀ ef er) R (St.start-fs ef er)
    stepSim ef er ini at own = record
      { R = W.WRel parts ; start-ending = refl ; start-log = refl ; fs₁ = St.fs₁ ef er ; first = (refl , refl) Flat.∷ Flat.[] ; init = start ini
      ; obs = W.obsW parts ; step = W.step parts }
      where
        start : As.Rel (St.v₀ ef er) (St.fs₁ ef er) → W.WRel parts (St.v₀ ef er) (St.fs₁ ef er)
        start (inj₁ L) = W.w-pl L (mainF , own , at)
                           (Once.LinCore.VCode.Emit.FramedLock.Map.on P.M (inj₁ (_ , FM.spot [] _ refl , 0 , s≤s z≤n , refl))) [] end
        start (inj₂ S) = W.w-st S
