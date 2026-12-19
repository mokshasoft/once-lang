-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Step.LayerOut (was `VStepOut`, T4b) — plan 0.159 R2b (D617): ★ VStepSim's step, the
-- LAYER-OUT case (`eout`, `eoutq`): the top entry a `μ` cell; the VCode
-- machine loads its layer's words into fresh names (`VCode.Machine.LoadCell.ldN-run`), the
-- next point's top entry those names. Other names keep their words (they
-- sit below the counter, the fresh ones at or above: `VCode.Sim.Names`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _<_; _≤_)
import Data.Nat
import Data.Nat.Properties
open import Data.List using (List; []; _∷_; length)
import Data.List.Properties
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.SavedFrames using (savedOf)

module Once.LinCore.VCode.Sim.Step.LayerOut
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; μt; LF∙)
open import Once.LinCore.Image.Machine fmt bw
open import Once.LinCore.Image.Run fmt ans bw using (Ret)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; Cfg; _∥_; Slots; Stk; vw; see)
open import Once.LinCore.Image.Universe fmt bw
open import Once.LinCore.Core.Values fmt bw using (MV; mmu; wsz)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module Machine; module Step)
open import Once.LinCore.VCode.Compile.Lower fmt bw
open import Once.LinCore.VCode.Lowering.PointLowering fmt bw
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Machine.LoadCell

module SO {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (P : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf
  open At U ncty using (VLow; vlow; module VLow; Next; module Next; nextAt; codeOf)
  open Lowering U ncty using (seqI)
  open Rel {FS} U wordOf using (W; At; cellPtr)
  open VRelW {FS} U wordOf using (VV; vmuC; vnil; vcons; vv-len; place; θR; hpR)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; gets; sets; Mem; module Mem)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepsS)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (Below; gets-∷; freshV-ge; freshV-end; freshV-below; freshV-len; gets-sets-fresh; below-up)
  open Once.LinCore.VCode.Sim.Names.V fmt ans bw {FS} U wordOf ldConst using (ValN; CfgN; BelowA; envN-see; envN-sets; stkN-sets; belowA-up)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (ldN-run)

  logOf : VState → _
  logOf σ = LocState.ev-log (Mem.loc (VState.vmem σ))

  -- a tagged `μ` cell's words (`lay-cell`): its pointer at the names, its layer's at the cell
  mu-words : ∀ {rd e F₁} {i} {v : MV (LF∙ F₁ (μt F₁))} ns → muLay F₁ ≡ lay-cell → ValN rd e ns (mmu i v)
           → Σ (List W) λ wv → gets e ns ≡ just (cellPtr (place (θR rd) i) ∷ []) × VV rd v wv × At (hpR rd) (place (θR rd) i) 0 wv
  mu-words ns _  (_ , g , vmuC _ pv at _) = _ , g , pv , at
  mu-words ns () (_ , g , vnil _)
  mu-words ns () (_ , g , vcons _ _ _)

  -- a one-word value's name
  one-name : ∀ {e c x} ns → gets e ns ≡ just (x ∷ []) → Below c ns → e (hd ns) ≡ just x × hd ns < c
  one-name {e} []       () _
  one-name {e} (p ∷ ns) g (b ∷ _) =
    let (w , ws′ , eq , ep , _) = gets-∷ e p ns g
    in trans ep (cong just (sym (Data.List.Properties.∷-injectiveˡ eq))) , b


  -- a relation's places, its state rewritten
  θ-subst : ∀ {sh U′} {c : Codeᴵ sh U′} {r : Ret U′ T₀} {m : Cfg sh} {n} {σ₁ σ₂ : VState} (e : σ₁ ≡ σ₂) (W : VRelated c r m n σ₁)
          → VRelated.v-θ (subst (VRelated c r m n) e W) ≡ VRelated.v-θ W
  θ-subst refl W = refl

  -- ★ the step (D709: the placement kept)
  step-eout : ∀ {F₁ Es S U′} {k : Codeᴵ (LF∙ F₁ (μt F₁) ∷ μt F₁ ∷ Es ∣ S) U′} {r : Ret U′ T₀}
                {es : Slots (μt F₁ ∷ Es)} {os : Stk S} {i v n σ}
            → muLay F₁ ≡ lay-cell → see es ≡ mmu i v → (V : VRelated (eout ⨾ k) r (es ∥ os) n σ)
            → Σ ℕ λ N → Σ (VRelated k r (vw v es ∥ os) n (stepsS P N σ)) (λ W → VRelated.v-θ W ≡ VRelated.v-θ V)
                × logOf (stepsS P N σ) ≡ logOf σ × FrameKeep σ (stepsS P N σ)
  step-eout {F₁} {Es} {es = es} {os} {i} {v} {n} {σ} lc eqs
    record { v-θ = θ ; v-pt = vp-low {F} ρ L@(vlow ((nn ∷ nv) ∥ₙ no) (ei , ec) kk kg σL fi)
           ; v-here = (hc , hb , hf , (pe , po) , ((bn , bv) , bo)) ; v-kr = kr ; v-run = ru } =
    length dn , (subst (λ τ → VRelated _ _ (vw v es ∥ os) n τ) (sym EQ) rel′ , θ-subst (sym EQ) rel′) , trans (cong logOf EQ′) (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ Rn))))) , keep-by {σ = σ} EQ (fk (cong AllocState.frame-slots AL) (cong savedOf AL) refl refl (cong AllocState.next-heap-ref AL) (λ x _ → cong (λ a → AllocState.freed a x) AL))
    where
      c   = St.fresh σL
      NW  = wsz (LF∙ F₁ (μt F₁))
      dn  = proj₁ (freshV NW c)
      Nx  = nextAt F L lc
      rd  = rdOf θ σ
      e   = VState.env σ
      mw  = mu-words {rd} {e} nn lc (subst (ValN rd e nn) eqs (envN-see nn nv es pe))
      wv  = proj₁ mw
      pv  = proj₁ (proj₂ (proj₂ mw))
      on  = one-name {e} {c} nn (proj₁ (proj₂ mw)) bn
      len : length dn ≡ length wv
      len = trans (freshV-len NW c) (sym (vv-len pv))
      ge  = freshV-ge NW c
      nd  = Data.List.Relation.Unary.All.map (λ g → Data.Nat.Properties.<⇒≢ (Data.Nat.Properties.<-≤-trans (proj₂ on) g)) ge
      σ₀  = vstate (VState.frame σ) (VState.blocks σ) (seqI (ldN (hd nn) 0 dn) (codeOf F (Next.L′ Nx))) e (VState.vmem σ) (VState.stack σ)
      eqσ : σ ≡ σ₀
      eqσ = cong (λ cd → record σ { code = cd })
              (trans hc (trans (Next.at Nx) (cong (λ is → seqI is (codeOf F (Next.L′ Nx))) (Data.List.Properties.++-identityʳ (ldN (hd nn) 0 dn)))))
      Rn  = ldN-run (VState.frame σ) (VState.blocks σ) (codeOf F (Next.L′ Nx)) (VState.stack σ) (hd nn) (place θ i) 0 dn wv e (VState.vmem σ)
                    (proj₁ on) nd (proj₂ (proj₂ (proj₂ mw))) len ru
      m′  = proj₁ Rn
      AL  = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ Rn))))
      hq  = cong₂ _,_ (proj₁ (proj₂ (proj₂ Rn))) AL
      e′  = sets e dn wv
      σ′  = vstate (VState.frame σ) (VState.blocks σ) (codeOf F (Next.L′ Nx)) e′ m′ (VState.stack σ)
      EQ′ : stepsS P (length dn) σ ≡ σ′
      EQ′ = trans (cong (stepsS P (length dn)) eqσ) (proj₁ (proj₂ Rn))
      EQ  = EQ′
      up  : c ≤ proj₂ (freshV NW c)
      up  = subst (c ≤_) (sym (freshV-end NW c)) (Data.Nat.Properties.m≤n+m c NW)
      cfgR : CfgN rd e′ (VLow.nm (Next.L′ Nx)) (vw v es ∥ os)
      cfgR = ((wv , gets-sets-fresh e NW c wv (vv-len pv) , pv) , envN-sets c dn wv (nn ∷ nv) es (bn , bv) ge pe)
             , stkN-sets c dn wv no os bo ge po
      rel′ : VRelated _ _ (vw v es ∥ os) n σ′
      rel′ = record
        { v-θ    = θ
        ; v-pt   = vp-low ρ (Next.L′ Nx)
        ; v-here = refl , hb , hf , subst (λ q → CfgN (θ , q) e′ (VLow.nm (Next.L′ Nx)) (vw v es ∥ os)) (sym hq) cfgR
                   , (freshV-below NW c , belowA-up {c = c} {Ts = μt F₁ ∷ Es} (nn ∷ nv) (bn , bv) up) , belowA-up {c = c} no bo up
        ; v-kr   = subst (λ q → KR (θ , q) _ kk _ (VState.stack σ)) (sym hq) kr
        ; v-run  = proj₁ (proj₂ (proj₂ (proj₂ Rn))) }

  -- ★ the quiet read (a copy's): the same lowering
  step-eoutq : ∀ {F₁ Es S U′} {k : Codeᴵ (LF∙ F₁ (μt F₁) ∷ μt F₁ ∷ Es ∣ S) U′} {r : Ret U′ T₀}
                {es : Slots (μt F₁ ∷ Es)} {os : Stk S} {i v n σ}
            → muLay F₁ ≡ lay-cell → see es ≡ mmu i v → (V : VRelated (eoutq ⨾ k) r (es ∥ os) n σ)
            → Σ ℕ λ N → Σ (VRelated k r (vw v es ∥ os) n (stepsS P N σ)) (λ W → VRelated.v-θ W ≡ VRelated.v-θ V)
                × logOf (stepsS P N σ) ≡ logOf σ × FrameKeep σ (stepsS P N σ)
  step-eoutq {F₁} {Es} {es = es} {os} {i} {v} {n} {σ} lc eqs
    record { v-θ = θ ; v-pt = vp-low {F} ρ L@(vlow ((nn ∷ nv) ∥ₙ no) (ei , ec) kk kg σL fi)
           ; v-here = (hc , hb , hf , (pe , po) , ((bn , bv) , bo)) ; v-kr = kr ; v-run = ru } =
    length dn , (subst (λ τ → VRelated _ _ (vw v es ∥ os) n τ) (sym EQ) rel′ , θ-subst (sym EQ) rel′) , trans (cong logOf EQ′) (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ Rn))))) , keep-by {σ = σ} EQ (fk (cong AllocState.frame-slots AL) (cong savedOf AL) refl refl (cong AllocState.next-heap-ref AL) (λ x _ → cong (λ a → AllocState.freed a x) AL))
    where
      c   = St.fresh σL
      NW  = wsz (LF∙ F₁ (μt F₁))
      dn  = proj₁ (freshV NW c)
      Nx  = nextAt F L lc
      rd  = rdOf θ σ
      e   = VState.env σ
      mw  = mu-words {rd} {e} nn lc (subst (ValN rd e nn) eqs (envN-see nn nv es pe))
      wv  = proj₁ mw
      pv  = proj₁ (proj₂ (proj₂ mw))
      on  = one-name {e} {c} nn (proj₁ (proj₂ mw)) bn
      len : length dn ≡ length wv
      len = trans (freshV-len NW c) (sym (vv-len pv))
      ge  = freshV-ge NW c
      nd  = Data.List.Relation.Unary.All.map (λ g → Data.Nat.Properties.<⇒≢ (Data.Nat.Properties.<-≤-trans (proj₂ on) g)) ge
      σ₀  = vstate (VState.frame σ) (VState.blocks σ) (seqI (ldN (hd nn) 0 dn) (codeOf F (Next.L′ Nx))) e (VState.vmem σ) (VState.stack σ)
      eqσ : σ ≡ σ₀
      eqσ = cong (λ cd → record σ { code = cd })
              (trans hc (trans (Next.at Nx) (cong (λ is → seqI is (codeOf F (Next.L′ Nx))) (Data.List.Properties.++-identityʳ (ldN (hd nn) 0 dn)))))
      Rn  = ldN-run (VState.frame σ) (VState.blocks σ) (codeOf F (Next.L′ Nx)) (VState.stack σ) (hd nn) (place θ i) 0 dn wv e (VState.vmem σ)
                    (proj₁ on) nd (proj₂ (proj₂ (proj₂ mw))) len ru
      m′  = proj₁ Rn
      AL  = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ Rn))))
      hq  = cong₂ _,_ (proj₁ (proj₂ (proj₂ Rn))) AL
      e′  = sets e dn wv
      σ′  = vstate (VState.frame σ) (VState.blocks σ) (codeOf F (Next.L′ Nx)) e′ m′ (VState.stack σ)
      EQ′ : stepsS P (length dn) σ ≡ σ′
      EQ′ = trans (cong (stepsS P (length dn)) eqσ) (proj₁ (proj₂ Rn))
      EQ  = EQ′
      up  : c ≤ proj₂ (freshV NW c)
      up  = subst (c ≤_) (sym (freshV-end NW c)) (Data.Nat.Properties.m≤n+m c NW)
      cfgR : CfgN rd e′ (VLow.nm (Next.L′ Nx)) (vw v es ∥ os)
      cfgR = ((wv , gets-sets-fresh e NW c wv (vv-len pv) , pv) , envN-sets c dn wv (nn ∷ nv) es (bn , bv) ge pe)
             , stkN-sets c dn wv no os bo ge po
      rel′ : VRelated _ _ (vw v es ∥ os) n σ′
      rel′ = record
        { v-θ    = θ
        ; v-pt   = vp-low ρ (Next.L′ Nx)
        ; v-here = refl , hb , hf , subst (λ q → CfgN (θ , q) e′ (VLow.nm (Next.L′ Nx)) (vw v es ∥ os)) (sym hq) cfgR
                   , (freshV-below NW c , belowA-up {c = c} {Ts = μt F₁ ∷ Es} (nn ∷ nv) (bn , bv) up) , belowA-up {c = c} no bo up
        ; v-kr   = subst (λ q → KR (θ , q) _ kk _ (VState.stack σ)) (sym hq) kr
        ; v-run  = proj₁ (proj₂ (proj₂ (proj₂ Rn))) }
