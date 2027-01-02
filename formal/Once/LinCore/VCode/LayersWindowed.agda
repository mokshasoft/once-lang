-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.LayersWindowed (was `LayerSimG`, T4b) — plan 0.159 R4 (D745): ★ THE JOINT, WINDOWED.
--
-- `VCode.Layers.lowered-of`, over `VCode.Trace.LoweredWithTrace.T.VLoweredT` (VLowered with each
-- run's trace) and `VCode.Emit.StepSimulationWindowed.EmitSimG` (the emission matching a run whose
-- trace and last window are given). Each `match` is at a state of a run
-- `VLoweredT` gave the trace of:
--   * a whole run's end `N`: halted, so its window is vacuous;
--   * an `EndLeft` state `N₀`: running before the halted end, so `N₀ < N`
--     and its window is in the end's trace;
--   * a cut run's `N`: running perhaps, its residue not known. If the state
--     before it is a fused pair's head (`vld ⨾ vop ⨾ …`) the emission's
--     segment straddles the cut, and the match backs off to `N - 1`: the
--     load step keeps the log and is no control step (`VCode.Emit.StepSimulationWindowed.fz-log`,
--     `fz-ctrl`), and `N - 1`'s window is in the cut's trace. Otherwise the
--     window is vacuous.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _<_; s≤s)
open import Data.Nat.Properties using (≤-trans; ≤-refl; <⇒≤; +-identityʳ; n≤1+n; *-monoʳ-≤)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Product.Base using (Σ; _×_; _,_; proj₂)
open import Data.Unit.Base using (tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (AbstractTrace; AbstractInstr; LocState)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open import Once.Adequacy.FlatEvents using (module FlatEventTrace)
import Data.Nat
import Once.LinCore.VCode.Trace.Residue

module Once.LinCore.VCode.LayersWindowed (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (Defs; LTm; One)
open import Once.LinCore.Events.Total fmt ans bw using (World; module World)
open import Once.LinCore.Image.Machine fmt bw using (Codeᴵ)
open import Once.LinCore.Image.Run fmt ans bw using (Ret)
open import Once.LinCore.Apex.Lowered fmt ans bw using (Final; f-end; f-halt; EndLeft; Lowered)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module Machine)
open import Once.LinCore.VCode.Layers fmt ans bw using (locOf; Obs; vctrls; VLowered; module VLowered; VEndLeft; halted-of; ending-of; log-of)
open import Once.LinCore.VCode.Trace.LoweredWithTrace fmt ans bw using (module T)
open import Once.LinCore.VCode.Emit.StepSimulationWindowed fmt ans bw using (fzB; Win; Ok; EmitSimG; module EmitSimG; LitLog; fz-log; fz-ctrl; vctrls-snoc; tr-take)

module _ {FS : FrameSemantics} (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) where
  open FlatMachine {FS} using (FlatState; module FlatState)
  open FlatState using (floc)
  open FlatStepsAPI {FS} using (FlatSteps)
  open FlatEventTrace {FS} using (chain-ctrls)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VProg; VState; module VState; stepS; stepsS)
  open T {FS} ldConst fr using (VLoweredT; module VLoweredT)

  module _ (lf : LitLog {FS} ldConst fr) {Γ} {ds : Defs Γ} {f : LTm Γ One One} {W : World} {σ₀ : World.WSt W}
           (VT : VLoweredT ds f W σ₀) {image : AbstractTrace} {fs₀ : FlatState}
           (E : EmitSimG {FS} ldConst fr (VLowered.vprog (VLoweredT.V VT)) (VLowered.v-start (VLoweredT.V VT)) image fs₀) where
    private
      V = VLoweredT.V VT
      P = VLowered.vprog V
      v₀ = VLowered.v-start V
    open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; VResR; frozen; before)
    open EmitSimG E using (match)

    private
      σ : ℕ → VState
      σ N = stepsS P N v₀

      hlt : VState → Bool
      hlt τ = LocState.halted (locOf {FS} ldConst fr τ)

      flt : VState → Bool
      flt τ = LocState.faulted (locOf {FS} ldConst fr τ)

      lg : VState → _
      lg τ = LocState.ev-log (locOf {FS} ldConst fr τ)

      t≢f : true ≡ false → ⊥
      t≢f ()

      steps-suc : ∀ n v → stepsS P (suc n) v ≡ stepS P (stepsS P n v)
      steps-suc zero    v = refl
      steps-suc (suc n) v = steps-suc n (stepS P v)

      -- the window at a state the trace covers the one before of… and the state itself
      winIn : ∀ n N → n < N → Tr N v₀ → Win {FS} ldConst fr P n v₀
      winIn zero    N lt t = tt
      winIn (suc n) N lt t = λ _ → t (suc n) lt

      -- the window at a halted state: vacuous
      winH : ∀ N → hlt (σ N) ≡ true → Win {FS} ldConst fr P N v₀
      winH zero    h = tt
      winH (suc n) h = λ _ r → ⊥-elim (t≢f (trans (sym h) r))

      -- a match at a state before a halted end, in the end's trace
      matchIn : ∀ N₀ N → N₀ < N → Tr N v₀ → Ok {FS} ldConst fr (σ N₀) → _
      matchIn N₀ N lt t ok = match N₀ (tr-take {FS} ldConst fr P (<⇒≤ lt) t) (winIn N₀ N lt t) ok

      -- (a running state owes nothing)
      okR : ∀ {τ} → hlt τ ≡ false → Ok {FS} ldConst fr τ
      okR h₀ h = ⊥-elim (t≢f (trans (sym h) h₀))

      endLeft : ∀ {T sh U′} {c′ : Codeᴵ sh U′} {r′ : Ret U′ T} (fin : Final c′ r′) {N fs′}
              → hlt (σ N) ≡ true → Tr N v₀
              → Obs {FS} ldConst fr (floc fs′) ≡ Obs {FS} ldConst fr (locOf {FS} ldConst fr (σ N)) → VEndLeft {FS} ldConst fr P v₀ fin N → EndLeft {FS} image fs₀ fin fs′
      endLeft f-end {N} {fs′} hN t o (N₀ , h₀ , e) =
        let (M₀ , fs₁ , ch₀ , o₀ , _) = matchIn N₀ N (before {N} {N₀} v₀ hN h₀) t (okR {σ N₀} h₀)
        in fs₁ , suc M₀ , ch₀ , trans (halted-of {FS} ldConst fr o₀) h₀
           , trans (ending-of {FS} ldConst fr o) (trans e (cong (λ b → (true , b)) (sym (cong proj₂ (ending-of {FS} ldConst fr o₀)))))
      endLeft f-halt {N} {fs′} hN t o (N₀ , h₀ , e) =
        let (M₀ , fs₁ , ch₀ , o₀ , _) = matchIn N₀ N (before {N} {N₀} v₀ hN h₀) t (okR {σ N₀} h₀)
        in fs₁ , suc M₀ , ch₀ , trans (halted-of {FS} ldConst fr o₀) h₀ , trans (ending-of {FS} ldConst fr o) (trans e (sym (ending-of {FS} ldConst fr o₀)))

      -- ★ a cut at `N`: a match there, or (a fused pair straddling the cut) one step before
      cutB : ∀ n (b : Bool) → fzB (VState.code (σ n)) ≡ b → Tr (suc n) v₀ → Ok {FS} ldConst fr (σ (suc n)) → ∀ {L} → lg (σ (suc n)) ≡ L
           → Σ ℕ λ M → Σ FlatState λ fs → Σ (FlatSteps image (suc M) fs₀ fs) λ ch
             → LocState.ev-log (floc fs) ≡ L × vctrls {FS} ldConst fr P (suc n) v₀ ≤ chain-ctrls ch
      cutB n false e t ok lq =
        let (M , fs′ , ch , o , c) = match (suc n) t (λ z → ⊥-elim (t≢f (trans (sym z) e))) ok
        in M , fs′ , ch , trans (log-of {FS} ldConst fr o) lq , c
      cutB n true e t ok lq =
        let (M , fs′ , ch , o , c) = match n (tr-take {FS} ldConst fr P (n≤1+n n) t) (winIn n (suc n) ≤-refl t)
                                   -- (halted there, it is the cut's state)
                                   (λ h → let q = trans (steps-suc n v₀) (frozen (σ n) h) in trans (cong flt (sym q)) (ok (trans (cong hlt q) h)))
            lgq : lg (σ n) ≡ lg (σ (suc n))
            lgq = trans (sym (fz-log {FS} ldConst fr lf P (σ n) e)) (cong lg (sym (steps-suc n v₀)))
            ctq : vctrls {FS} ldConst fr P (suc n) v₀ ≡ vctrls {FS} ldConst fr P n v₀
            ctq = trans (vctrls-snoc {FS} ldConst fr P n v₀)
                        (trans (cong (vctrls {FS} ldConst fr P n v₀ +_) (fz-ctrl {FS} ldConst fr (σ n) e)) (+-identityʳ _))
        in M , fs′ , ch , trans (log-of {FS} ldConst fr o) (trans lgq lq) , subst (_≤ chain-ctrls ch) (sym ctq) c

      -- the cut at `N`
      cut : ∀ N → Tr N v₀ → Ok {FS} ldConst fr (σ N) → ∀ {L} → lg (σ N) ≡ L
          → Σ ℕ λ M → Σ FlatState λ fs → Σ (FlatSteps image (suc M) fs₀ fs) λ ch
            → LocState.ev-log (floc fs) ≡ L × vctrls {FS} ldConst fr P N v₀ ≤ chain-ctrls ch
      cut zero    t ok lq =
        let (M , fs′ , ch , o , c) = match zero t tt ok
        in M , fs′ , ch , trans (log-of {FS} ldConst fr o) lq , c
      cut (suc n) t ok lq = cutB n (fzB (VState.code (σ n))) refl t ok lq

    -- ★★ the register path's `Lowered`, of the VCode run's traces and the windowed emission
    lowered-ofG : Lowered {FS} ds f W σ₀
    lowered-ofG = record
      { image = image ; start-fs = fs₀
      ; start-ending = EmitSimG.start-ending E ; start-log = EmitSimG.start-log E
      ; ends = λ run w fin →
          let (N , h , lgq , el) = VLowered.ends V run w fin
              t = VLoweredT.ends-tr VT run w fin
              (M , fs′ , ch , o , _) = match N t (winH N h) (λ _ → VLoweredT.ends-nf VT run w fin)
          in suc M , fs′ , ch , trans (halted-of {FS} ldConst fr o) h , trans (log-of {FS} ldConst fr o) lgq , endLeft fin h t o el
      ; rate = VLowered.rate V
      ; from-startC = λ run w →
          let (N , lgq , lp) = VLowered.from-startC V run w
              (M , fs′ , ch , lq , c) = cut N (VLoweredT.from-tr VT run w) (λ _ → VLoweredT.from-nf VT run w) lgq
          in M , fs′ , ch , lq , ≤-trans lp (*-monoʳ-≤ (suc (VLowered.rate V)) (s≤s c)) }
