-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.StepSimulation (was `EmitStep`, T4b) — plan 0.159 R4 (D540): ★ THE EMISSION'S
-- SIMULATION, STEP BY STEP.
--
-- `VCode.Layers.EmitSim` is about whole runs. Its proof is a step simulation:
-- a relation `R` between the VCode machine's states and the flat machine's,
-- holding after the image's start step, giving equal observables, and kept
-- by each VCode step through a flat run (possibly empty: a halted machine,
-- a coalesced move) with no fewer control steps. `emitSim` proves
-- `EmitSim` from it, by induction on the VCode run. What is left of R4 is
-- the relation (names ↔ their locations, the VCode stack ↔ the flat
-- frames, the code ↔ the pc) and the step, per instruction.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; z≤n)
open import Data.Nat using (_<_; _∸_; s≤s; _≤?_; _≤′_; ≤′-refl; ≤′-step)
open import Data.Nat.Properties using (≤-trans; ≤-refl; +-mono-≤; +-monoʳ-≤; +-identityʳ; +-assoc; ≰⇒>; <⇒≤; m+[n∸m]≡n; m∸n≤m; ≤⇒≤′; ≤′⇒≤)
open import Relation.Nullary using (Dec; yes; no)
open import Data.List.Base using ([])
open import Data.Bool.Base using (false; Bool; true)
open import Data.Unit.Base using (⊤)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; subst; sym; trans; cong)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (AbstractTrace; AbstractInstr; LocState; ending)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open import Once.Adequacy.FlatEvents using (module FlatEventTrace)
import Data.Nat

module Once.LinCore.VCode.Emit.StepSimulation (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.VCode.Syntax fmt using (VFun; VCode; _⨾_; ret; leave; vcall; vcallt; vcallc; vpush; vpushz; vkeep; vpop; module Machine)
open import Once.LinCore.VCode.Emit.StepKind using (Kind; still; words; back; into)
open import Once.LinCore.VCode.Layers fmt ans bw using (locOf; Obs; vctrl; vctrls; EmitSim)

-- (plan 0.159 4a) what the next instruction does to the frames
kindC : VCode ℕ → Kind
kindC (vcall _ _ _ ⨾ _)    = into
kindC (vcallt _ _ _ ⨾ _)   = into
kindC (vcallc _ _ _ _ ⨾ _) = into
kindC (vpush _ ⨾ _)        = words
kindC (vpushz _ _ ⨾ _)     = words
kindC (vkeep _ ⨾ _)        = words
kindC (vpop _ ⨾ _)         = words
kindC (ret _)              = back
kindC leave                = back
{-# CATCHALL #-}
kindC _                    = still

module _ {FS : FrameSemantics} (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) where
  open FlatMachine {FS} using (FlatState; module FlatState)
  open FlatState using (floc)
  open FlatStepsAPI {FS} using (FlatSteps; FlatSteps-++; [])
  open FlatEventTrace {FS} using (chain-ctrls; chain-ctrls-++; ctrls-≤ʳ)
  open import Once.LinCore.VCode.Emit.Steady {FS} using (Mv)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VProg; VState; module VState; stepS; stepsS)

  -- a state after `j + 1` of a segment's `K + 1` steps shows what the last shows, or what the first did, no control
  -- step made (a load before the branch on its word, emitted as one instruction: the branch may fault)
  Quiet : VProg → ℕ → VState → ℕ → Set
  Quiet P K σ j = (Obs ldConst fr (locOf ldConst fr (stepsS P (suc j) σ)) ≡ Obs ldConst fr (locOf ldConst fr (stepsS P (suc K) σ)))
                ⊎ (Obs ldConst fr (locOf ldConst fr σ) ≡ Obs ldConst fr (locOf ldConst fr (stepsS P (suc j) σ)) × vctrls ldConst fr P (suc j) σ ≡ 0)

  -- ★ (D649) a segment: `K + 1` VCode steps (`K = 0` a plain step, more an arm's loop), a flat run to a related
  -- state, no fewer control steps; every VCode state before the last quiet
  record Seg (P : VProg) (image : AbstractTrace) (R : VState → FlatState → Set)
             (Lands : VState → FlatState → Set) (σ : VState) (fs : FlatState) : Set where
    field
      K   : ℕ
      M   : ℕ
      fs′ : FlatState
      ch  : FlatSteps image M fs fs′
      rel : R (stepsS P (suc K) σ) fs′
      ctl : vctrls ldConst fr P (suc K) σ ≤ chain-ctrls ch
      qt  : ∀ j → j < K → Quiet P K σ j
      -- (plan 0.159 4a) no frame moved by code that moves none; none pushed once in another function
      mv  : Mv (kindC (VState.code σ)) ch
      -- … of more than one step: none after the first moves a frame either
      al  : ∀ j → j < K → kindC (VState.code (stepsS P (suc j) σ)) ≡ still
      -- … and a call's end is where asked (`Landing.Landed`: at its callee's code)
      lnd : kindC (VState.code σ) ≡ into → LocState.halted (floc fs) ≡ false → Lands (stepsS P (suc K) σ) fs′

  -- nothing asked of a call's end
  Anywhere : VState → FlatState → Set
  Anywhere _ _ = ⊤

  -- a segment, its end in another relation
  related : ∀ {P image R R′ Lands σ fs} (g : Seg P image R Lands σ fs) → R′ (stepsS P (suc (Seg.K g)) σ) (Seg.fs′ g) → Seg P image R′ Anywhere σ fs
  related g r = record { K = Seg.K g ; M = Seg.M g ; fs′ = Seg.fs′ g ; ch = Seg.ch g ; rel = r ; ctl = Seg.ctl g ; qt = Seg.qt g ; mv = Seg.mv g ; al = Seg.al g }

  -- one VCode step: a segment
  one : ∀ {P image R Lands σ fs} → (Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps image M fs fs′) λ ch → R (stepS P σ) fs′ × vctrl ldConst fr σ ≤ chain-ctrls ch
         × Mv (kindC (VState.code σ)) ch × (kindC (VState.code σ) ≡ into → LocState.halted (floc fs) ≡ false → Lands (stepS P σ) fs′))
      → Seg P image R Lands σ fs
  one {σ = σ} (M , fs′ , ch , r , c , z , l) = record
    { K = 0 ; M = M ; fs′ = fs′ ; ch = ch ; rel = r
    ; ctl = subst (_≤ chain-ctrls ch) (sym (+-identityʳ (vctrl ldConst fr σ))) c ; qt = λ j () ; mv = z ; al = λ j () ; lnd = l }

  -- the control steps of a prefix are no more
  vctrls-mono : ∀ {P} a b σ → a ≤ b → vctrls ldConst fr P a σ ≤ vctrls ldConst fr P b σ
  vctrls-mono zero    b       σ le       = z≤n
  vctrls-mono {P} (suc a) (suc b) σ (s≤s le) = +-monoʳ-≤ (vctrl ldConst fr σ) (vctrls-mono a b (stepS P σ) le)

  -- `N` VCode steps answered: a flat run to their observables, with no fewer control steps
  Ran : VProg → AbstractTrace → ℕ → VState → FlatState → Set
  Ran P image N σ fs = Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps image M fs fs′) λ ch
                       → Obs ldConst fr (floc fs′) ≡ Obs ldConst fr (locOf ldConst fr (stepsS P N σ)) × vctrls ldConst fr P N σ ≤ chain-ctrls ch

  -- ★ a run ending inside a segment: answered by the segment's end, or by the state it starts from
  inside : ∀ {P image R Lands σ fs} (g : Seg P image R Lands σ fs) → Obs ldConst fr (floc fs) ≡ Obs ldConst fr (locOf ldConst fr σ)
         → Obs ldConst fr (floc (Seg.fs′ g)) ≡ Obs ldConst fr (locOf ldConst fr (stepsS P (suc (Seg.K g)) σ))
         → ∀ {N} → N ≤′ Seg.K g → Ran P image (suc N) σ fs
  inside {P} {image} {R} {_} {σ} {fs} g o₀ o₁ {N} le = by (at le (Seg.qt g))
    where
      open Seg g using (K; M; fs′; ch; ctl)
      at : ∀ {k} → N ≤′ k → (∀ j → j < k → Quiet P k σ j) → Quiet P k σ N
      at ≤′-refl      q = inj₁ refl
      at (≤′-step lt) q = q N (s≤s (≤′⇒≤ lt))
      by : Quiet P K σ N → Ran P image (suc N) σ fs
      by (inj₁ e)       = M , fs′ , ch , trans o₁ (sym e) , ≤-trans (vctrls-mono (suc N) (suc K) σ (s≤s (≤′⇒≤ le))) ctl
      by (inj₂ (e , z)) = 0 , fs , [] , trans o₀ e , subst (_≤ 0) (sym z) z≤n

  -- ★ a step simulation of program `P` from `v₀` by `image` from `fs₀`
  record StepSim (P : VProg) (v₀ : VState) (image : AbstractTrace) (fs₀ : FlatState) : Set₁ where
    field
      R : VState → FlatState → Set
      -- the flat machine starts running, with an empty log; its first step is the image's start
      start-ending : ending (floc fs₀) ≡ (false , false)
      start-log    : LocState.ev-log (floc fs₀) ≡ []
      fs₁   : FlatState
      first : FlatSteps image 1 fs₀ fs₁
      init  : R v₀ fs₁
      -- related states show the same
      obs  : ∀ {σ fs} → R σ fs → Obs ldConst fr (floc fs) ≡ Obs ldConst fr (locOf ldConst fr σ)
      -- ★ (D649) a segment of VCode steps: a flat run keeping the relation, with no fewer control steps
      step : ∀ {σ fs} → R σ fs → Seg P image R Anywhere σ fs

  module _ {P : VProg} {v₀ : VState} {image : AbstractTrace} {fs₀ : FlatState} (S : StepSim P v₀ image fs₀) where
    open StepSim S using (R; fs₁; first; init; obs; step)

    private
      steps-+ : ∀ a b σ → stepsS P (a + b) σ ≡ stepsS P b (stepsS P a σ)
      steps-+ zero    b σ = refl
      steps-+ (suc a) b σ = steps-+ a b (stepS P σ)

      vctrls-+ : ∀ a b σ → vctrls ldConst fr P (a + b) σ ≡ vctrls ldConst fr P a σ + vctrls ldConst fr P b (stepsS P a σ)
      vctrls-+ zero    b σ = refl
      vctrls-+ (suc a) b σ = trans (cong (vctrl ldConst fr σ +_) (vctrls-+ a b (stepS P σ)))
                                   (sym (+-assoc (vctrl ldConst fr σ) (vctrls ldConst fr P a (stepS P σ)) _))

    -- `N` VCode steps from related states (`N ≤ fuel`): a flat run to their observables, with no fewer control
    -- steps; inside a segment, its end
    run : ∀ fuel N {σ fs} → N ≤ fuel → R σ fs → Ran P image N σ fs
    run fuel       zero    le r = 0 , _ , [] , obs r , z≤n
    run (suc fuel) (suc N) {σ} {fs} (s≤s le) r = go (N ≤? Seg.K sg)
      where
        sg = step r
        open Seg sg using (K; M; fs′; ch; rel; ctl)
        go : Dec (N ≤ K) → Ran P image (suc N) σ fs
        go (yes le′) = inside sg (obs r) (obs rel) (≤⇒≤′ le′)
        go (no gt) =
          let K<N = ≰⇒> gt
              N′  = N ∸ K
              sp  : suc K + N′ ≡ suc N
              sp  = cong suc (m+[n∸m]≡n (<⇒≤ K<N))
              (M₂ , fs₃ , ch₂ , o₂ , c₂) = run fuel N′ (≤-trans (m∸n≤m N K) le) rel
          in M + M₂ , fs₃ , FlatSteps-++ ch ch₂
             , subst (λ n → Obs ldConst fr (floc fs₃) ≡ Obs ldConst fr (locOf ldConst fr (stepsS P n σ))) sp
                     (trans o₂ (cong (λ v → Obs ldConst fr (locOf ldConst fr v)) (sym (steps-+ (suc K) N′ σ))))
             , subst (λ n → vctrls ldConst fr P n σ ≤ chain-ctrls (FlatSteps-++ ch ch₂)) sp
                     (subst (_≤ chain-ctrls (FlatSteps-++ ch ch₂)) (sym (vctrls-+ (suc K) N′ σ))
                       (subst (vctrls ldConst fr P (suc K) σ + vctrls ldConst fr P N′ (stepsS P (suc K) σ) ≤_) (sym (chain-ctrls-++ ch ch₂))
                              (+-mono-≤ ctl c₂)))

    -- ★★ the emission's simulation, of its step simulation
    emitSim : EmitSim ldConst fr P v₀ image fs₀
    emitSim = record
      { start-ending = StepSim.start-ending S ; start-log = StepSim.start-log S
      ; match = λ N →
          let (M , fs′ , ch , o , c) = run N N ≤-refl init
          in M , fs′ , FlatSteps-++ first ch , o , ≤-trans c (ctrls-≤ʳ first ch) }
