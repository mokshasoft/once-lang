-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.StepSimulationWindowed (was `EmitStepG`, T4b) — plan 0.159 R4 (D745): ★ THE EMISSION'S STEP
-- SIMULATION WITH A RESIDUE WINDOW.
--
-- `VCode.Emit.StepSimulation.StepSim` asks its step of every related state. Here the step
-- (`StepSimG.step`) is also given the VCode run's residue at the state
-- (`VCode.Trace.Residue.VR.VResR`) and, when the state is a fused pair's load
-- (`vld ⨾ vop ⨾ …`, `Fz`; a literal's, `vlit ⨾ vop ⨾ …`, folded as its immediate), at the next one: the emission fuses the pair into
-- one segment and asks the SigOp's residue too. `runG`/`emitSimG` copy
-- `VCode.Emit.StepSimulation.run`/`emitSim`, passing the window read off the run's trace
-- (`VR.Tr`); at the run's last state the window is the caller's (`Win`).
--
-- Also here, VCode alone: a fused pair's load (literal) step keeps the log and is no
-- control step (`fz-log`, `fz-ctrl`) — what `VCode.LayersWindowed` backs off over when
-- a fused pair straddles a cut (D745 open question 3).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; z≤n)
open import Data.Nat using (_<_; _∸_; s≤s; _≤?_; _≤′_; ≤′-refl; ≤′-step)
open import Data.Nat.Properties using (≤-trans; ≤-refl; ≤-reflexive; +-mono-≤; +-monoʳ-≤; +-assoc; +-comm; +-suc; ≰⇒>; m+[n∸m]≡n; m≤n+m; ≤⇒≤′; ≤′⇒≤; +-monoʳ-<)
open import Relation.Nullary using (Dec; yes; no)
open import Data.List.Base using ([])
open import Data.Unit.Base using (⊤)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.Maybe.Base using (Maybe; just; nothing; maybe′)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; subst; sym; trans; cong)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (AbstractTrace; AbstractInstr; LocState; ending; StoredValue; load-at; module AbstractExec)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open import Once.Adequacy.FlatEvents using (module FlatEventTrace)
import Once.CCC.Machine.FlatLog
import Once.CCC.Machine.SMCore
import Data.Nat
import Once.LinCore.VCode.Trace.Residue

module Once.LinCore.VCode.Emit.StepSimulationWindowed (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.VCode.Syntax fmt using (VFun; VCode; _⨾_; jmp; brt; ret; leave; vmov; vld; vaddr; valloc; vfree; vfreec; vlit; vtag; vcode; vnz; vz; vst; vop; vcall; vcallt; vcallc; vpush; vpop; vpushz; vkeep; vtake; vgive; vbump; vbumpt; vfits; vroom; module Machine; module Step)
open import Once.LinCore.VCode.Layers fmt ans bw using (locOf; Obs; vctrl; vctrls)
open import Once.LinCore.VCode.Emit.StepSimulation fmt ans bw using (Ran; inside; Seg; module Seg; Anywhere)

------------------------------------------------------------------------
-- 1. ★ THE FUSED PAIR'S HEAD, VCode alone
------------------------------------------------------------------------

-- a code that starts with a SigOp
isVop : VCode ℕ → Bool
isVop (vop _ _ _ ⨾ _) = true
{-# CATCHALL #-}
isVop _ = false

-- ★ a code that starts with a load or a literal, a SigOp after it (the emission may fuse the two)
fzB : VCode ℕ → Bool
fzB (vld _ _ _ ⨾ c) = isVop c
fzB (vlit _ _ ⨾ c)  = isVop c
{-# CATCHALL #-}
fzB _ = false

-- a code that starts with a load, or with a literal
data FzAt : VCode ℕ → Set where
  at  : ∀ h p j c → FzAt (vld h p j ⨾ c)
  atL : ∀ {b} d (v : Lit b) c → FzAt (vlit d v ⨾ c)

fz-shape : ∀ c → fzB c ≡ true → FzAt c
fz-shape (vld h p j ⨾ c) _ = at h p j c
fz-shape (vmov _ _ ⨾ _) ()
fz-shape (vst _ _ _ ⨾ _) ()
fz-shape (vaddr _ _ _ ⨾ _) ()
fz-shape (valloc _ _ ⨾ _) ()
fz-shape (vfree _ _ ⨾ _) ()
fz-shape (vfreec _ _ _ ⨾ _) ()
fz-shape (vlit d v ⨾ c) _ = atL d v c
fz-shape (vtag _ _ ⨾ _) ()
fz-shape (vcode _ _ ⨾ _) ()
fz-shape (vnz _ _ ⨾ _) ()
fz-shape (vz _ _ ⨾ _) ()
fz-shape (vop _ _ _ ⨾ _) ()
fz-shape (vcall _ _ _ ⨾ _) ()
fz-shape (vcallc _ _ _ _ ⨾ _) ()
fz-shape (vpush _ ⨾ _) ()
fz-shape (vpop _ ⨾ _) ()
fz-shape (vpushz _ _ ⨾ _) ()
fz-shape (vkeep _ ⨾ _) ()
fz-shape (vcallt _ _ _ ⨾ _) ()
fz-shape (vtake _ _ ⨾ _) ()
fz-shape (vgive _ _ ⨾ _) ()
fz-shape (vbump _ _ ⨾ _) ()
fz-shape (vbumpt _ _ ⨾ _) ()
fz-shape (vfits ⨾ _) ()
fz-shape (vroom _ ⨾ _) ()
fz-shape (jmp _ _) ()
fz-shape (brt _ _ _ _ _) ()
fz-shape (ret _) ()
fz-shape leave ()

module _ {FS : FrameSemantics} (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) where
  open FlatMachine {FS} using (FlatState; module FlatState; gate-ok)
  open FlatState using (floc)
  open FlatStepsAPI {FS} using (FlatSteps; FlatSteps-++; [])
  open FlatEventTrace {FS} using (chain-ctrls; chain-ctrls-++; ctrls-≤ʳ)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VProg; VState; vstate; module VState; stepS; stepsS)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; mem; module Mem; named; run; withI; faultM)
  open AbstractExec {FS} using (exec-abstract)
  private
    module VRP (P : VProg) = Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; VResR; frozens; steps-+)

  -- ★ the state is a fused pair's head
  Fz : VState → Set
  Fz σ = fzB (VState.code σ) ≡ true

  ----------------------------------------------------------------------
  -- ★ a load step keeps the log, and is no control step
  ----------------------------------------------------------------------

  -- what the log of a literal's step asks: its load is no SigOp
  LitLog : Set
  LitLog = ∀ {b} (v : Lit b) → Once.CCC.Machine.FlatLog.LogFree (ldConst v)

  private
    lg : Mem → _
    lg m = LocState.ev-log (Mem.loc m)

    ite-log : ∀ b {X Y : VState} {L} → lg (VState.vmem X) ≡ L → lg (VState.vmem Y) ≡ L → lg (VState.vmem (if b then X else Y)) ≡ L
    ite-log true  x y = x
    ite-log false x y = y

    run-log : ∀ I → Once.CCC.Machine.FlatLog.LogFree I → ∀ s al b
            → lg (if b then (mem (proj₁ (exec-abstract I s al)) (proj₂ (exec-abstract I s al))) else faultM (mem s al)) ≡ LocState.ev-log s
    run-log I lf s al true  = Once.CCC.Machine.FlatLog.LogPres.exec-abstract-log {FS} I lf s al
    run-log I lf s al false = refl

    ld-log : ∀ h j (e : ℕ → Maybe (StoredValue FS)) s al (o : Maybe (StoredValue FS))
           → lg (proj₂ (maybe′ (λ x → named h e (run (load-at j) (withI x (mem s al)))) (e , faultM (mem s al)) o)) ≡ LocState.ev-log s
    ld-log h j e s al nothing  = refl
    ld-log h j e s al (just x) = run-log (load-at j) _ s′ al (gate-ok (load-at j) s′ al)
      where s′ = record s { regs = Once.CCC.Machine.SMCore.writeReg (LocState.regs s) Once.CCC.Machine.SMCore.Input1 x }

    vld-log : ∀ P frm bl h p j c e s al st
            → lg (VState.vmem (stepS P (vstate frm bl (vld h p j ⨾ c) e (mem s al) st))) ≡ LocState.ev-log s
    vld-log P frm bl h p j c e s al st = ite-log (LocState.halted s) refl (ld-log h j e s al (e p))

    vlit-log : LitLog → ∀ P frm bl {b} d (v : Lit b) c e s al st
             → lg (VState.vmem (stepS P (vstate frm bl (vlit d v ⨾ c) e (mem s al) st))) ≡ LocState.ev-log s
    vlit-log lf P frm bl d v c e s al st = ite-log (LocState.halted s) refl (run-log (ldConst v) (lf v) s al (gate-ok (ldConst v) s al))

    ite0 : ∀ b → (if b then 0 else 0) ≡ 0
    ite0 true  = refl
    ite0 false = refl

    vld-log′ : LitLog → ∀ P frm bl c e m st → FzAt c → lg (VState.vmem (stepS P (vstate frm bl c e m st))) ≡ lg m
    vld-log′ lf P frm bl .(vld h p j ⨾ c) e (mem s al) st (at h p j c) = vld-log P frm bl h p j c e s al st
    vld-log′ lf P frm bl .(vlit d v ⨾ c) e (mem s al) st (atL d v c) = vlit-log lf P frm bl d v c e s al st

    vld-ctrl : ∀ frm bl c e m st → FzAt c → vctrl {FS} ldConst fr (vstate frm bl c e m st) ≡ 0
    vld-ctrl frm bl .(vld h p j ⨾ c) e m st (at h p j c) = ite0 (LocState.halted (Mem.loc m))
    vld-ctrl frm bl .(vlit d v ⨾ c) e m st (atL d v c) = ite0 (LocState.halted (Mem.loc m))

  -- ★ (D745 open question 3) a fused pair's load step keeps the log
  fz-log : LitLog → ∀ P σ → Fz σ → LocState.ev-log (locOf {FS} ldConst fr (stepS P σ)) ≡ LocState.ev-log (locOf {FS} ldConst fr σ)
  fz-log lf P σ z = vld-log′ lf P (VState.frame σ) (VState.blocks σ) (VState.code σ) (VState.env σ) (VState.vmem σ) (VState.stack σ)
                   (fz-shape (VState.code σ) z)

  -- …and is no control step
  fz-ctrl : ∀ σ → Fz σ → vctrl {FS} ldConst fr σ ≡ 0
  fz-ctrl σ z = vld-ctrl (VState.frame σ) (VState.blocks σ) (VState.code σ) (VState.env σ) (VState.vmem σ) (VState.stack σ)
                  (fz-shape (VState.code σ) z)

  -- the control steps of `n + 1` steps: those of `n`, then the last's
  vctrls-snoc : ∀ P n σ → vctrls {FS} ldConst fr P (suc n) σ ≡ vctrls {FS} ldConst fr P n σ + vctrl {FS} ldConst fr (stepsS P n σ)
  vctrls-snoc P zero    σ = +-comm (vctrl {FS} ldConst fr σ) 0
  vctrls-snoc P (suc n) σ =
    trans (cong (vctrl {FS} ldConst fr σ +_) (vctrls-snoc P n (stepS P σ)))
          (sym (+-assoc (vctrl {FS} ldConst fr σ) (vctrls {FS} ldConst fr P n (stepS P σ)) _))

  ----------------------------------------------------------------------
  -- 2. ★ THE WINDOW and the trace's parts
  ----------------------------------------------------------------------

  -- ★ the run's last state's residue, if the state before it is a fused pair's head (nothing for no step)
  Win : VProg → ℕ → VState → Set
  Win P zero    σ = ⊤
  Win P (suc N) σ = Fz (stepsS P N σ) → VRP.VResR P (stepsS P (suc N) σ)

  -- a trace's tail
  tr-drop : ∀ P a b σ → VRP.Tr P (a + b) σ → VRP.Tr P b (stepsS P a σ)
  tr-drop P a b σ t j lt = subst (VRP.VResR P) (VRP.steps-+ P a j σ) (t (a + j) (+-monoʳ-< a lt))

  -- a trace's prefix
  tr-take : ∀ P {a b σ} → a ≤ b → VRP.Tr P b σ → VRP.Tr P a σ
  tr-take P le t j lt = t j (≤-trans lt le)

  ----------------------------------------------------------------------
  -- 3. ★ THE WINDOWED STEP SIMULATION
  ----------------------------------------------------------------------

  -- a state that has halted has not faulted: what a source's run says of its states (`LoweredWithTrace.ends-nf`, `from-nf`)
  Ok : VState → Set
  Ok σ = LocState.halted (locOf {FS} ldConst fr σ) ≡ true → LocState.faulted (locOf {FS} ldConst fr σ) ≡ false

  -- ★ (plan 0.159 4a, 3f) a VCode run into a fault, nothing shown before it: no source's run has one, so the emission
  -- owes nothing for it
  record Falls (P : VProg) (σ : VState) : Set where
    field
      K     : ℕ
      stops : LocState.halted (locOf {FS} ldConst fr (stepsS P (suc K) σ)) ≡ true
      fault : LocState.faulted (locOf {FS} ldConst fr (stepsS P (suc K) σ)) ≡ true
      quiet : ∀ j → j ≤ K → (Obs {FS} ldConst fr (locOf {FS} ldConst fr σ) ≡ Obs {FS} ldConst fr (locOf {FS} ldConst fr (stepsS P j σ)))
                            × vctrls {FS} ldConst fr P j σ ≡ 0

  -- ★ a step simulation whose step is given the residue: the state's, and the next's at a fused pair's head
  record StepSimG (P : VProg) (v₀ : VState) (image : AbstractTrace) (fs₀ : FlatState) : Set₁ where
    field
      R : VState → FlatState → Set
      start-ending : ending (floc fs₀) ≡ (false , false)
      start-log    : LocState.ev-log (floc fs₀) ≡ []
      fs₁   : FlatState
      first : FlatSteps image 1 fs₀ fs₁
      init  : R v₀ fs₁
      obs  : ∀ {σ fs} → R σ fs → Obs {FS} ldConst fr (floc fs) ≡ Obs {FS} ldConst fr (locOf {FS} ldConst fr σ)
      step : ∀ {σ fs} → R σ fs → VRP.VResR P σ → (Fz σ → VRP.VResR P (stepS P σ)) → Seg {FS} ldConst fr P image R (Anywhere {FS} ldConst fr) σ fs ⊎ Falls P σ

  -- ★ the emission's simulation, for runs whose trace (and last window) is given, and that end in no fault
  record EmitSimG (P : VProg) (v₀ : VState) (image : AbstractTrace) (fs₀ : FlatState) : Set where
    field
      start-ending : ending (floc fs₀) ≡ (false , false)
      start-log    : LocState.ev-log (floc fs₀) ≡ []
      match : ∀ N → VRP.Tr P N v₀ → Win P N v₀ → Ok (stepsS P N v₀)
            → Σ ℕ λ M → Σ FlatState λ fs → Σ (FlatSteps image (suc M) fs₀ fs) λ ch
              → Obs {FS} ldConst fr (floc fs) ≡ Obs {FS} ldConst fr (locOf {FS} ldConst fr (stepsS P N v₀))
              × vctrls {FS} ldConst fr P N v₀ ≤ chain-ctrls ch

  module _ {P : VProg} {v₀ : VState} {image : AbstractTrace} {fs₀ : FlatState} (S : StepSimG P v₀ image fs₀) where
    open StepSimG S using (R; fs₁; first; init; obs; step)
    open VRP P using (Tr; VResR; steps-+; frozens)

    private
      O : VState → _
      O σ = Obs {FS} ldConst fr (locOf {FS} ldConst fr σ)

      vctrls-+ : ∀ a b σ → vctrls {FS} ldConst fr P (a + b) σ ≡ vctrls {FS} ldConst fr P a σ + vctrls {FS} ldConst fr P b (stepsS P a σ)
      vctrls-+ zero    b σ = refl
      vctrls-+ (suc a) b σ = trans (cong (vctrl {FS} ldConst fr σ +_) (vctrls-+ a b (stepS P σ)))
                                   (sym (+-assoc (vctrl {FS} ldConst fr σ) (vctrls {FS} ldConst fr P a (stepS P σ)) _))

      -- the window at a run's first state: the next state's residue, from the trace or the last window
      win₀ : ∀ N σ → Tr (suc N) σ → Win P (suc N) σ → Fz σ → VResR (stepS P σ)
      win₀ zero    σ t w = w
      win₀ (suc N) σ t w = λ _ → t 1 (s≤s (s≤s z≤n))

    -- ★ `N` VCode steps from related states, their trace and last window given: as `VCode.Emit.StepSimulation.run`
    runG : ∀ fuel N {σ fs} → N ≤ fuel → R σ fs → Tr N σ → Win P N σ → Ok (stepsS P N σ) → Ran {FS} ldConst fr P image N σ fs
    runG fuel       zero    le r t w _ = 0 , _ , [] , obs r , z≤n
    runG (suc fuel) (suc N) {σ} {fs} (s≤s le) r t w ok = by (step r (t 0 (s≤s z≤n)) (win₀ N σ t w))
      where
       falls : (F : Falls P σ) → Dec (suc N ≤ Falls.K F) → Ran {FS} ldConst fr P image (suc N) σ fs
       falls F (yes l) = 0 , fs , [] , trans (obs r) (proj₁ (Falls.quiet F (suc N) l)) , ≤-reflexive (proj₂ (Falls.quiet F (suc N) l))
       falls F (no g)  = ⊥-elim (t≢f (trans (sym (trans (cong flt (same)) (Falls.fault F))) (ok (trans (cong hlt (same)) (Falls.stops F)))))
         where
           hlt flt : VState → Bool
           hlt τ = LocState.halted (locOf {FS} ldConst fr τ)
           flt τ = LocState.faulted (locOf {FS} ldConst fr τ)
           t≢f : true ≡ false → ⊥
           t≢f ()
           K₀ = Falls.K F
           -- the fault's state stays
           same : stepsS P (suc N) σ ≡ stepsS P (suc K₀) σ
           same = trans (cong (λ n → stepsS P n σ) (sym (m+[n∸m]≡n (≰⇒> g))))
                        (trans (steps-+ (suc K₀) (suc N ∸ suc K₀) σ) (frozens (suc N ∸ suc K₀) (stepsS P (suc K₀) σ) (Falls.stops F)))
       seg : Seg {FS} ldConst fr P image R (Anywhere {FS} ldConst fr) σ fs → Ran {FS} ldConst fr P image (suc N) σ fs
       seg sg = go (N ≤? Seg.K sg)
        where
        open Seg sg using (K; M; fs′; ch; rel; ctl)
        go : Dec (N ≤ K) → Ran {FS} ldConst fr P image (suc N) σ fs
        go (yes le′) = inside {FS} ldConst fr sg (obs r) (obs rel) (≤⇒≤′ le′)
        go (no gt) =
          let K<N = ≰⇒> gt
              d   = N ∸ suc K
              eN  : suc K + d ≡ N
              eN  = m+[n∸m]≡n K<N
              sp  : suc K + suc d ≡ suc N
              sp  = trans (+-suc (suc K) d) (cong suc eN)
              σ′  = stepsS P (suc K) σ
              -- the rest's trace and last window, from the run's
              t′  : Tr (suc d) σ′
              t′  = tr-drop P (suc K) (suc d) σ (subst (λ n → Tr n σ) (sym sp) t)
              eL  : stepsS P d σ′ ≡ stepsS P N σ
              eL  = trans (sym (steps-+ (suc K) d σ)) (cong (λ n → stepsS P n σ) eN)
              eS  : stepsS P (suc d) σ′ ≡ stepsS P (suc N) σ
              eS  = trans (sym (steps-+ (suc K) (suc d) σ)) (cong (λ n → stepsS P n σ) sp)
              w′  : Win P (suc d) σ′
              w′  = λ z → subst VResR (sym eS) (w (subst Fz eL z))
              le₂ : suc d ≤ fuel
              le₂ = ≤-trans (subst (suc d ≤_) eN (s≤s (m≤n+m d K))) le
              (M₂ , fs₃ , ch₂ , o₂ , c₂) = runG fuel (suc d) le₂ rel t′ w′ (subst Ok (sym eS) ok)
          in M + M₂ , fs₃ , FlatSteps-++ ch ch₂
             , subst (λ n → Obs {FS} ldConst fr (floc fs₃) ≡ O (stepsS P n σ)) sp
                     (trans o₂ (cong O (sym (steps-+ (suc K) (suc d) σ))))
             , subst (λ n → vctrls {FS} ldConst fr P n σ ≤ chain-ctrls (FlatSteps-++ ch ch₂)) sp
                     (subst (_≤ chain-ctrls (FlatSteps-++ ch ch₂)) (sym (vctrls-+ (suc K) (suc d) σ))
                       (subst (vctrls {FS} ldConst fr P (suc K) σ + vctrls {FS} ldConst fr P (suc d) σ′ ≤_) (sym (chain-ctrls-++ ch ch₂))
                              (+-mono-≤ ctl c₂)))
       by : Seg {FS} ldConst fr P image R (Anywhere {FS} ldConst fr) σ fs ⊎ Falls P σ → Ran {FS} ldConst fr P image (suc N) σ fs
       by (inj₁ sg) = seg sg
       by (inj₂ F)  = falls F (suc N ≤? Falls.K F)

    -- ★★ the emission's windowed simulation, of its windowed step simulation
    emitSimG : EmitSimG P v₀ image fs₀
    emitSimG = record
      { start-ending = StepSimG.start-ending S ; start-log = StepSimG.start-log S
      ; match = λ N t w ok →
          let (M , fs′ , ch , o , c) = runG N N ≤-refl init t w ok
          in M , fs′ , FlatSteps-++ first ch , o , ≤-trans c (ctrls-≤ʳ first ch) }
