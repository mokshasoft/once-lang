-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Base.AccSite — plan 0.159 arm 3 (foldl) B: ★★ THE ACCUMULATOR SITE LANDS
-- (`Sim.Base.Assembly.BB.AccLands`), from what each key with an entry owes (`SiteOwed`): the core's run of the site
-- (`Arm.Walk.Step.WalkOut`), the machine's call of the entry to the site's end at that run's value (`WalkCall`), at a
-- placement of its own (plan 0.159 arm 4: a list built or relinked). The site is seen whole
-- (`Lowering.SiteView.site-inv`), its key a fold, owned or lent, by its entry (`Lower.AccV`: no other key has one); its code is then the site's core term's image (`Arm.Walk.Step.site`),
-- and `Arm.Walk.Step.walk-step` the step, landed as `Sim.Base.Recursion.land-rec` lands a fold's call.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _+_; _≤_; z≤n)
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.List.Properties using (++-identityʳ)
open import Data.Bool.Base using (true; false)
open import Data.Maybe.Base using (just; nothing; is-just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.List.Membership.Propositional using (_∈_)
open import Function.Base using (case_of_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState)

module Once.LinCore.VCode.Sim.Base.AccSite
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; Tm; LF∙; μt; lcata; owns; borrows; Hold; algE; algF; Fn; many;
  _⊗t_; shapeF; lentOn)
open import Once.LinCore.Image.Machine fmt bw using (Codeᴵ; _⨾_; call; pair; oncify; icall; unpair; kfold; kbfold; Key; BSig; bsig;
  compᴵ)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Image.Run fmt ans bw using (Ret; StepI; Shuffle; sh-unpair)
open import Once.LinCore.Image.Simulation fmt ans bw using (loops)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; _∥_; Slots; Stk; _∷ˢ_; see; Cfg)
open import Once.LinCore.Image.Universe fmt bw using (allK; univ; module In; module ProgramW)
open import Once.LinCore.Core.Values fmt bw using (MV; mpair)
open import Once.LinCore.Events.Semantics fmt ans bw using (cnt)
open import Once.LinCore.Image.HoldsImage fmt ans bw using (InvI; module InvI; InvH)
open import Once.LinCore.VCode.Sim.TopOperandOwned fmt ans bw using (Inj)
open import Once.LinCore.VCode.Arm.Monoid.Step fmt ans bw using (inj-less)
open import Once.LinCore.VCode.Arm.Recursion.Step fmt ans bw using (held-drop)
open import Once.LinCore.Machine.OpStep fmt ans bw using (ioEvent)
open import Once.LinCore.VCode.Layers fmt ans bw using (locOf)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module Machine; module Step)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.VCode.Sim.Base.Relation fmt ans bw using (hf-nh)
open import Once.LinCore.VCode.Arm.Walk.Step fmt ans bw using (site; WalkOut; module WalkOut; module WS)
import Once.LinCore.VCode.Lowering.SiteView
import Once.LinCore.VCode.Lowering.PointLowering
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Base.Relation
import Once.LinCore.VCode.Sim.Step.Shuffle
import Once.LinCore.VCode.Trace.Residue
import Once.LinCore.VCode.Arm.Recursion.Step

module SA {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
          (Pv : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open In U using (CIn)
  open Lowering U ncty using (accFn₀; AccV; av-f; av-b; av-o; accV; accFnV)
  open Once.LinCore.VCode.Lowering.PointLowering.Md fmt bw U ncty using (mK; mT₁; mT₂; mArm; isK)
  open Once.LinCore.VCode.Lowering.SiteView.SV fmt bw U ncty using (SiteK; sk; site-inv)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf using (VRelated; module VRelated; T₀; frame-keep; FrameKeep; vp-low; FrameOK; InK)
  open Once.LinCore.VCode.Sim.Base.Relation.BR fmt ans bw {FS} ds f ldConst fr wordOf using (BaseR; base; module BaseR; module L)
  open L Pv using (Land; land)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; module Mem)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; module VState; stepsS)
  open WS {FS} ds f ldConst fr wordOf Pv using (walk-step)
  open Once.LinCore.VCode.Arm.Recursion.Step.RS fmt ans bw {FS} ds f ldConst fr wordOf Pv using (RecStep; module RecStep)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr Pv using (Tr)
  open Once.LinCore.VCode.Sim.Step.Shuffle.SS fmt ans bw {FS} ds f ldConst fr wordOf using (SiteOnV)

  -- the machine's call of the entry, to the site's end `c` at the core's value `w`, at a placement of its own
  -- (injective at the end's holds: a list built extends the placement, one relinked reuses freed blocks)
  WalkCall : ∀ {sh₀ U₀ E′ Es S R} {c₀ : Codeᴵ sh₀ U₀} {r₀ : Ret U₀ T₀} {m₀ n₀ σ} (V : VRelated c₀ r₀ m₀ n₀ σ)
               {U′} (c : Codeᴵ (E′ ∷ Es ∣ R ∷ S) U′) (r : Ret U′ T₀) (es : Slots (E′ ∷ Es)) (os : Stk S) (w : MV R) → Set
  WalkCall {σ = σ} V c r es os w =
    ∀ n″ {h₀} → InvH (es ∥ (w ∷ˢ os)) r n″ h₀ → Σ ℕ λ N → Σ VState λ σ′ → stepsS Pv N σ ≡ σ′
         × Σ (VRelated c r (es ∥ w ∷ˢ os) n″ σ′) (λ W → Inj (VRelated.v-θ W) h₀)
         × LocState.ev-log (Mem.loc (VState.vmem σ′)) ≡ LocState.ev-log (Mem.loc (VState.vmem σ))
         × FrameKeep σ σ′
         × Tr N σ

  -- …at the placement kept (an answer of words, `Sim.Step.WalkSite.walk-call`)
  WalkCallK : ∀ {sh₀ U₀ E′ Es S R} {c₀ : Codeᴵ sh₀ U₀} {r₀ : Ret U₀ T₀} {m₀ n₀ σ} (V : VRelated c₀ r₀ m₀ n₀ σ)
                {U′} (c : Codeᴵ (E′ ∷ Es ∣ R ∷ S) U′) (r : Ret U′ T₀) (es : Slots (E′ ∷ Es)) (os : Stk S) (w : MV R) → Set
  WalkCallK {σ = σ} V c r es os w =
    ∀ n″ → Σ ℕ λ N → Σ VState λ σ′ → stepsS Pv N σ ≡ σ′
         × Σ (VRelated c r (es ∥ w ∷ˢ os) n″ σ′) (λ W → VRelated.v-θ W ≡ VRelated.v-θ V)
         × LocState.ev-log (Mem.loc (VState.vmem σ′)) ≡ LocState.ev-log (Mem.loc (VState.vmem σ))
         × FrameKeep σ σ′
         × Tr N σ

  -- a call at the placement kept, to an answer holding no cell, is one: the end's holds fewer (`held-drop`)
  call-kept : ∀ {E′ Es S U′ I R} {c₀ : Codeᴵ (E′ ∷ Es ∣ I ∷ S) U′} {r : Ret U′ T₀} {es : Slots (E′ ∷ Es)} {v : MV I} {os : Stk S}
                {n σ h} (V : VRelated c₀ r (es ∥ v ∷ˢ os) n σ) {c : Codeᴵ (E′ ∷ Es ∣ R ∷ S) U′} {w : MV R}
            → InvH (es ∥ (v ∷ˢ os)) r n h → Inj (VRelated.v-θ V) h → (∀ i → cnt w i ≡ 0)
            → WalkCallK V c r es os w → WalkCall V c r es os w
  call-kept {r = r} {es = es} {v = v} {os = os} V {w = w} inv inj c0 K n″ {h₀} inv″ = case K n″ of λ where
    (N , σ′ , STEPS , (W , TH) , LOG , KP , T) →
      N , σ′ , STEPS
      , (W , subst (λ θ → Inj θ h₀) (sym TH) (inj-less inj (held-drop es v w os r c0 inv inv″)))
      , LOG , KP , T

  -- ★ what a site owes, at its fold (owned or lent) with an entry: the machine's call ends at the core's run's value
  record SiteOwed {Γ′} (ds′ : Defs Γ′) {F E E′ I g B R} (pa : SrcPath) (h : Hold F E E′ I)
                  (alg : Tm Γ′ (algE h) (LF∙ (algF h) (Fn many g B R)) (Fn many g B R)) : Set where
    field
      o-run  : ∀ e v a n → WalkOut ds′ pa h alg e v a n
      o-call : ∀ {Es S U′} {c : Codeᴵ (E′ ∷ Es ∣ R ∷ S) U′} {r : Ret U′ T₀} {es : Slots (E′ ∷ Es)} {v : MV I} {a : MV B}
                 {os : Stk S} {n σ hh}
             → (V : VRelated (compᴵ ds′ (site pa h alg) c) r (es ∥ mpair v a ∷ˢ os) n σ)
             → InvH (es ∥ (mpair v a ∷ˢ os)) r n hh → Inj (VRelated.v-θ V) hh → FrameOK σ → CIn (compᴵ ds′ (site pa h alg) c)
             → InK (VRelated.v-pt V)
             → WalkCall V c r es os (WalkOut.w (o-run (see es) v a n))

  -- ★ every key with an entry owes it (`Shape.OwedAccLands`: proved per program, or owed)
  record Owes : Set₁ where
    field
      owes-f : ∀ {Γ′} {ds′ : Defs Γ′} {F E g B R} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ F (Fn many g B R)) (Fn many g B R)}
             → (bsig (just E) (μt F) (Fn many g B R) , kfold {at = pa} ds′ F alg) ∈ allK U
             → is-just (accFn₀ (kfold {at = pa} ds′ F alg)) ≡ true → SiteOwed ds′ pa owns alg
      owes-b : ∀ {Γ′} {ds′ : Defs Γ′} {F E g B R} {pa : SrcPath} {p : lentOn ≡ true}
                 {alg : Tm Γ′ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) (Fn many g B R)) (Fn many g B R)}
             → (bsig (just (μt F ⊗t E)) One (Fn many g B R) , kbfold {at = pa} ds′ F p alg) ∈ allK U
             → is-just (accFn₀ (kbfold {at = pa} ds′ F p alg)) ≡ true → SiteOwed ds′ pa (borrows p) alg

  -- ★★ the site's step lands, at a fold with what it owes
  land-walk : ∀ {Γ′} {ds′ : Defs Γ′} {F E E′ I g B R Es S U′} {pa : SrcPath} {h : Hold F E E′ I}
                {alg : Tm Γ′ (algE h) (LF∙ (algF h) (Fn many g B R)) (Fn many g B R)}
                {c : Codeᴵ (E′ ∷ Es ∣ R ∷ S) U′} {r : Ret U′ T₀}
                {es : Slots (E′ ∷ Es)} {v : MV I} {a : MV B} {os : Stk S} {n σ hh k₀}
                {sh′ U″} {c′ : Codeᴵ sh′ U″} {r′ : Ret U″ T₀} {m′ n′ t}
            → SiteOwed ds′ pa h alg
            → (st : StepI (compᴵ ds′ (site pa h alg) c) r (es ∥ mpair v a ∷ˢ os) n t c′ r′ m′ n′)
            → InvI (es ∥ mpair v a ∷ˢ os) r n hh → CIn (compᴵ ds′ (site pa h alg) c)
            → (b : BaseR (compᴵ ds′ (site pa h alg) c) r (es ∥ mpair v a ∷ˢ os) n σ k₀) → InK (VRelated.v-pt (BaseR.rel b))
            → Land st σ k₀
  land-walk {h = owns} {σ = σ} {k₀ = k₀} {t = t} O st inv C (base V (_ , _ , _ , _ , _ , hfc) inj hfr fok) kin =
    case walk-step C (hf-nh hfc) st inv (SiteOwed.o-run O _ _ _ _)
                   (SiteOwed.o-call O V (InvI.i-h inv) (inj (InvI.i-h inv)) fok C kin) of λ where
      S → land (RecStep.N S) (loops (RecStep.rest S) + 0) (RecStep.rest S) (RecStep.nio S)
               (base (RecStep.base S) hfc (RecStep.inj′ S) hfr (frame-keep {σ = σ} {τ = stepsS Pv (RecStep.N S) σ} (RecStep.keep S) fok)) refl
               (trans (RecStep.log S) (sym (trans (cong (λ z → LocState.ev-log (locOf {FS} ldConst fr σ) ++ map ioEvent z) (RecStep.iot S)) (++-identityʳ _))))
               (subst (λ z → z + 0 ≤ _) (sym (RecStep.zl S)) z≤n)
               (RecStep.tr S)
  land-walk {h = borrows p} {σ = σ} {k₀ = k₀} {t = t} O st inv C (base V (_ , _ , _ , _ , _ , hfc) inj hfr fok) kin =
    case walk-step C (hf-nh hfc) st inv (SiteOwed.o-run O _ _ _ _)
                   (SiteOwed.o-call O V (InvI.i-h inv) (inj (InvI.i-h inv)) fok C kin) of λ where
      S → land (RecStep.N S) (loops (RecStep.rest S) + 0) (RecStep.rest S) (RecStep.nio S)
               (base (RecStep.base S) hfc (RecStep.inj′ S) hfr (frame-keep {σ = σ} {τ = stepsS Pv (RecStep.N S) σ} (RecStep.keep S) fok)) refl
               (trans (RecStep.log S) (sym (trans (cong (λ z → LocState.ev-log (locOf {FS} ldConst fr σ) ++ map ioEvent z) (RecStep.iot S)) (++-identityʳ _))))
               (subst (λ z → z + 0 ≤ _) (sym (RecStep.zl S)) z≤n)
               (RecStep.tr S)

  -- the key's fold, by its entry: owned, lent, no other
  landV : ∀ {Es E X g B R S U′} (κ : Key (bsig (just E) X (Fn many g B R))) (vk : AccV κ) {c : Codeᴵ (E ∷ Es ∣ R ∷ S) U′}
            {r : Ret U′ T₀} {es : Slots (E ∷ Es)} {v : MV X} {a : MV B} {os : Stk S} {n σ hh k₀}
        → Owes → (ev : CIn (call κ ⨾ pair ⨾ oncify ⨾ icall ⨾ c)) → is-just (accFnV κ vk) ≡ true
        → InvI (es ∥ mpair v a ∷ˢ os) r n hh
        → (C : CIn (unpair ⨾ call κ ⨾ pair ⨾ oncify ⨾ icall ⨾ c))
        → (b : BaseR (unpair ⨾ call κ ⨾ pair ⨾ oncify ⨾ icall ⨾ c) r (es ∥ mpair v a ∷ˢ os) n σ k₀) → InK (VRelated.v-pt (BaseR.rel b))
        → Land (StepI.i-shuffle {k = call κ ⨾ pair ⨾ oncify ⨾ icall ⨾ c} {r = r} {n = n} (sh-unpair {es = es} {a = v} {b = a} {os = os})) σ k₀
  landV _ (av-f {at = pa} ds′ F alg) O ev e inv C b kin =
    land-walk {ds′ = ds′} {pa = pa} {h = owns} {alg = alg} (Owes.owes-f O (proj₁ ev) e) (StepI.i-shuffle sh-unpair) inv C b kin
  landV _ (av-b {at = pa} ds′ F p alg) O ev e inv C b kin =
    land-walk {ds′ = ds′} {pa = pa} {h = borrows p} {alg = alg} (Owes.owes-b O (proj₁ ev) e) (StepI.i-shuffle sh-unpair) inv C b kin
  landV κ av-o O ev () inv C b kin

  -- the site, seen whole
  landK : ∀ {Es A B S U′} {k : Codeᴵ (Es ∣ A ∷ B ∷ S) U′} {r : Ret U′ T₀} {m m′ t n σ hh k₀}
            (s : Shuffle (unpair {Es = Es} {A = A} {B = B} {S = S}) m m′ t) → Owes → (ec : CIn k) → SiteK k ec
        → InvI m r n hh → (C : CIn (unpair ⨾ k)) → (b : BaseR (unpair ⨾ k) r m n σ k₀) → InK (VRelated.v-pt (BaseR.rel b))
        → Land (StepI.i-shuffle {k = k} {r = r} {n = n} s) σ k₀
  landK sh-unpair O ec (sk κ c ev e) inv C b kin = landV κ (accV κ) O ev e inv C b kin

  -- ★★ THE SITE LANDS (`Sim.Base.Assembly.BB.AccLands`)
  land-acc : Owes → ∀ {Es A B S U′} {k : Codeᴵ (Es ∣ A ∷ B ∷ S) U′} {r : Ret U′ T₀} {m m′ t n σ h k₀}
               (s : Shuffle (unpair {Es = Es} {A = A} {B = B} {S = S}) m m′ t)
           → InvI m r n h → (b : BaseR (unpair ⨾ k) r m n σ k₀) → SiteOnV (BaseR.rel b)
           → Land (StepI.i-shuffle {k = k} {r = r} {n = n} s) σ k₀
  land-acc O {k = k} s inv b@(base (record { v-pt = vp-low ρ (Once.LinCore.VCode.Lowering.PointLowering.At.vlow nm (ei , ec) (mK _ _) ok σ′ fi) }) hf inj hfr fok) e =
    landK s O ec (site-inv k ec e) inv (ei , ec) b isK
  land-acc O s inv (base (record { v-pt = vp-low ρ (Once.LinCore.VCode.Lowering.PointLowering.At.vlow _ _ (mT₁ _ _ _ _ _) _ _ _) }) _ _ _ _) ()
  land-acc O s inv (base (record { v-pt = vp-low ρ (Once.LinCore.VCode.Lowering.PointLowering.At.vlow _ _ (mT₂ _ _ _) _ _ _) }) _ _ _ _) ()
  land-acc O s inv (base (record { v-pt = vp-low ρ (Once.LinCore.VCode.Lowering.PointLowering.At.vlow _ _ (mArm _ _ _ _ _ _ _) _ _ _) }) _ _ _ _) ()
