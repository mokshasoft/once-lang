-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Walk.Step — plan 0.159 arm 3 (foldl) B: ★★ AN ACCUMULATOR SITE AS A STEP OF THE BASE
-- SIMULATION. The site's image code `unpair ⨾ call κ ⨾ pair ⨾ oncify ⨾ icall ⨾ c` (`Lowering.SiteView.SiteK`) is the
-- image of one core term, the fold beside the accumulator and the closure's owned call: `site h alg = levω ∘l (lcata F h
-- alg ⊗l lid)` (`CoreOpt.AccLoop.callT`'s, `callTB`'s middle), owned or lent (`h`). A run of it in the core (`WalkOut`:
-- nothing shown, plain, no round) gives the image's path over the whole site (`Image.SimulationRun.simI`), which the
-- image's actual step (the `unpair`) starts; the machine's call of the entry to the site's end at the run's value
-- relates its end (`Arm.Recursion.Step.rec-stepK`, over any stretch of code).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_; _≤_; s≤s; z≤n)
import Data.Nat
import Data.Nat.Properties
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState)

module Once.LinCore.VCode.Arm.Walk.Step
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; Tm; LF; LF∙; μt; LTy; lcata; owns; borrows; Hold; algE; algF;
  Fn; many; _⊗t_; _∘l_; _⊗l_; lid; levω)
open import Once.LinCore.Image.Machine fmt bw using (Codeᴵ; compᴵ; halted)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Image.Run fmt ans bw using (Ret; StepI)
open import Once.LinCore.Image.Simulation fmt ans bw using (StepsI; loops; OutI; module OutI)
open import Once.LinCore.Image.SimulationLoop fmt ans bw using (ctx)
open import Once.LinCore.Image.SimulationRun fmt ans bw using (simI; ios-erase)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; _∥_; Slots; Stk; _∷ˢ_; see; Cfg)
open import Once.LinCore.Image.Universe fmt bw using (module ProgramW; univ; module In)
open import Once.LinCore.Core.Values fmt bw using (MV; Trace; mpair)
open import Once.LinCore.Events.Semantics fmt ans bw using (Run; gives; cnt; ios; ios-weave)
open import Once.LinCore.Events.Spends fmt ans bw using (rounds)
open import Once.LinCore.Image.PlainRuns fmt ans bw using (Plain)
open import Once.LinCore.Image.HoldsImage fmt ans bw using (InvH)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module Machine; module Step)
open import Once.LinCore.VCode.Sim.TopOperandOwned fmt ans bw using (Inj)
open import Once.LinCore.VCode.Arm.Monoid.Step fmt ans bw using (clen)
import Once.LinCore.VCode.Arm.Recursion.Step
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Trace.Residue

-- ★ the site's core term: the fold beside the accumulator, then the closure's owned call
site : ∀ {Γ F E E′ I g B R} (pa : SrcPath) (h : Hold F E E′ I) (alg : Tm Γ (algE h) (LF∙ (algF h) (Fn many g B R)) (Fn many g B R))
     → Tm Γ E′ (I ⊗t B) R
site {F = F} pa h alg = levω ∘l (lcata F {at = pa} h alg ⊗l lid)

-- ★ the core's run of the site: nothing shown, plain, no round
record WalkOut {Γ} (ds : Defs Γ) {F E E′ I g B R} (pa : SrcPath) (h : Hold F E E′ I)
               (alg : Tm Γ (algE h) (LF∙ (algF h) (Fn many g B R)) (Fn many g B R))
               (e : MV E′) (v : MV I) (a : MV B) (n : ℕ) : Set where
  constructor wout
  field
    {w}  : MV R
    {n′} : ℕ
    {t}  : Trace
    run  : Run ds (site pa h alg) e (mpair v a) n (gives w n′) t
    nio  : ios t ≡ []
    pl   : Plain run
    r0   : rounds run ≡ 0

-- the site's code is five instructions before what follows it
site-clen : ∀ {Γ} (ds : Defs Γ) {F E E′ I g B R} (pa : SrcPath) (h : Hold F E E′ I)
            (alg : Tm Γ (algE h) (LF∙ (algF h) (Fn many g B R)) (Fn many g B R)) {Es S U′} (c : Codeᴵ (E′ ∷ Es ∣ R ∷ S) U′)
          → clen c Data.Nat.< clen (compᴵ ds (site pa h alg) c)
site-clen ds pa owns        alg c = Data.Nat.Properties.m<n+m (clen c) {5} (s≤s z≤n)
site-clen ds pa (borrows p) alg c = Data.Nat.Properties.m<n+m (clen c) {5} (s≤s z≤n)

module WS {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → Once.LinCore.Core.FlatTypes.⟦ b ⟧b → StoredValue FS)
          (Pv : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U)
  open In U using (CIn)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf using (VRelated; module VRelated; T₀; FrameKeep)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; module Mem)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; module VState; stepsS)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr Pv using (Tr)
  open Once.LinCore.VCode.Arm.Recursion.Step.RS fmt ans bw {FS} ds f ldConst fr wordOf Pv using (RecStep; rec-stepK)

  -- ★★ THE SITE, A STEP: the image's path the core's run's (`simI`), the machine's call to the site's end at its value
  walk-step : ∀ {Γ′} {ds′ : Defs Γ′} {F E E′ I g B R Es S U′} {pa : SrcPath} {h : Hold F E E′ I}
                {alg : Tm Γ′ (algE h) (LF∙ (algF h) (Fn many g B R)) (Fn many g B R)}
                {c : Codeᴵ (E′ ∷ Es ∣ R ∷ S) U′} {r : Ret U′ T₀}
                {es : Slots (E′ ∷ Es)} {v : MV I} {a : MV B} {os : Stk S} {n σ hh}
                {sh′ U″} {c′ : Codeᴵ sh′ U″} {r′ : Ret U″ T₀} {m′ n′ t}
            → (V : VRelated (compᴵ ds′ (site pa h alg) c) r (es ∥ mpair v a ∷ˢ os) n σ)
            → InvH (es ∥ (mpair v a ∷ˢ os)) r n hh → Inj (VRelated.v-θ V) hh
            → CIn (compᴵ ds′ (site pa h alg) c) → (c ≡ halted → ⊥)
            → StepI (compᴵ ds′ (site pa h alg) c) r (es ∥ mpair v a ∷ˢ os) n t c′ r′ m′ n′
            → (∀ (x : MV R) i → cnt x i ≡ 0)
            → (wo : WalkOut ds′ pa h alg (see es) v a n)
            → (∀ n″ → Σ ℕ λ N → Σ VState λ σ′ → stepsS Pv N σ ≡ σ′
                    × Σ (VRelated c r (es ∥ WalkOut.w wo ∷ˢ os) n″ σ′) (λ W → VRelated.v-θ W ≡ VRelated.v-θ V)
                    × LocState.ev-log (Mem.loc (VState.vmem σ′)) ≡ LocState.ev-log (Mem.loc (VState.vmem σ))
                    × FrameKeep σ σ′
                    × Tr N σ)
            → RecStep c r es os c′ r′ m′ n′ t σ
  walk-step {ds′ = ds′} {pa = pa} {h = h} {alg = alg} {c = c} {r = r} {es = es} {os = os} V inv inj C nh st c0 wo lc =
    rec-stepK V inv inj C nh (site-clen ds′ pa h alg c) st (WalkOut.w wo) (WalkOut.n′ wo) (c0 (WalkOut.w wo)) (OutI.steps P)
      (trans (ios-weave (OutI.woven P)) (trans (ios-erase (WalkOut.t wo)) (WalkOut.nio wo))) (trans (OutI.lp P) (WalkOut.r0 wo))
      (lc (WalkOut.n′ wo))
    where P = simI (WalkOut.run wo) (WalkOut.pl wo) (ctx es refl os c r)
