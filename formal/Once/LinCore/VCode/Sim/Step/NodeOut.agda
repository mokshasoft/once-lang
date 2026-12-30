-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Step.NodeOut (was `VStepOutM`, T4b) — plan 0.159 R2b (D733): ★ A NODE TAKEN APART
-- (`lOutμ`, `lay-cell`) on the machine and in the base relation. The
-- lowering loads the cell's words into fresh names (`ldN`), then frees the
-- cell (`vfree`). The heap and the marks change at the node's block only
-- (`Frm` over `[θ i]`): every other value of the configuration and of the
-- frames is off it (`VCode.Sim.TopOperandOwned.off-top`), the layer too (the image counts `i`
-- once, the placement one-to-one on held ids). The placement is kept; the
-- image's trace frees `i` (no allocation: `inj-keep`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _+_; _<_; _≤_; s≤s; z≤n)
import Data.Nat
import Data.Nat.Properties
open import Data.List using (List; []; _∷_; length; _++_)
import Data.List.Properties
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥)
open import Relation.Nullary.Negation.Core using (¬_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; AllocState; module AllocState; LocState; module LocState)
open import Once.CCC.Machine.SavedFrames using (savedOf)

module Once.LinCore.VCode.Sim.Step.NodeOut
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; μt; LF∙; lOutμ)
open import Once.LinCore.Image.Machine fmt bw
open import Once.LinCore.Image.Run fmt ans bw using (Ret; StepI)
open import Once.LinCore.Image.HoldsImage fmt ans bw using (InvH; module InvH; InvI)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; _∥_; Slots; Stk; _∷ˢ_)
open import Once.LinCore.Image.Universe fmt bw
open import Once.LinCore.Core.Values fmt bw using (MV; mmu; mone; wsz; Id)
open import Once.LinCore.Events.Semantics fmt ans bw using (cnt; δ; δ-same; Run; gives)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW)
open import Once.LinCore.VCode.Syntax fmt using (VFun; vfree; module Machine; module Step)
open import Once.LinCore.VCode.Compile.Lower fmt bw
open import Once.LinCore.VCode.Lowering.PointLowering fmt bw
open import Once.LinCore.VCode.Sim.TopOperandOwned fmt ans bw using (Inj)
open import Once.LinCore.VCode.Sim.PrimRunView fmt ans bw using (prun; out-inv)
open import Once.LinCore.VCode.Sim.Base.Relation fmt ans bw using (Mute)
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Sim.FreeKeepsWords
import Once.LinCore.VCode.Sim.FreeKeepsReturnStack
import Once.LinCore.VCode.Sim.TopOperandOwned
import Once.LinCore.VCode.Sim.Base.Relation
import Once.LinCore.VCode.Sim.Step.SumTag
import Once.CCC.Codegen.ChainFreeOk
import Once.LinCore.VCode.Trace.Residue
import Once.LinCore.VCode.Trace.Straight
open import Data.Unit.Base using (tt)

module SM {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (P : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf
  open Pk U ncty using (plain-uf)
  open At U ncty using (VLow; vlow; module VLow; Next; module Next; nextAt; codeOf)
  open Lowering U ncty using (seqI)
  open Rel {FS} U wordOf using (W; At; cellPtr)
  open VRelW {FS} U wordOf using (VV; vmuC; vnil; vcons; vv-len; place; θR; hpR; alR; LiveB)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; gets; sets; Mem; mem; module Mem; withI)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepsS)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (Below; gets-∷; sets-miss; freshV-ge; freshV-end; freshV-below; freshV-len; gets-sets-fresh)
  open Once.LinCore.VCode.Sim.Names.V fmt ans bw {FS} U wordOf ldConst using (ValN; CfgN; envN-sets; stkN-sets; belowA-up)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (ldN-run; steps-+; free-step; free-run)
  open Once.LinCore.VCode.Sim.FreeKeepsWords.F fmt ans bw {FS} U wordOf using (Frm; Off; vv-frame)
  open Once.LinCore.VCode.Sim.FreeKeepsWords.N fmt ans bw {FS} U wordOf ldConst using (envN-frame; stkN-frame)
  open Once.LinCore.VCode.Sim.FreeKeepsReturnStack.K fmt ans bw {FS} ds f ldConst fr wordOf using (kr-frame)
  open Once.LinCore.VCode.Sim.TopOperandOwned.O fmt ans bw {FS} ds f ldConst fr wordOf using (off-top; top-le)
  open Once.LinCore.VCode.Sim.Base.Relation.BR fmt ans bw {FS} ds f ldConst fr wordOf using (BaseR; module L)
  open Once.LinCore.VCode.Sim.Step.SumTag.ST fmt ans bw {FS} ds f ldConst fr wordOf P using (land-move)
  open Once.CCC.Codegen.ChainFreeOk {FS} using (freeAll; freeAll-miss; freeAll-mark-miss)
  open L P using (Land)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; tr-+; tr-1)
  open Once.LinCore.VCode.Trace.Straight.TS fmt ans bw {FS} U ncty wordOf ldConst fr P using (tr-ldN)

  logOf : VState → _
  logOf σ = LocState.ev-log (Mem.loc (VState.vmem σ))

  private
    mu-cell : ∀ {rd e F₁} {i} {v : MV (LF∙ F₁ (μt F₁))} ns → muLay F₁ ≡ lay-cell → ValN rd e ns (mmu i v)
            → Σ (List W) λ wv → gets e ns ≡ just (cellPtr (place (θR rd) i) ∷ []) × VV rd v wv × At (hpR rd) (place (θR rd) i) 0 wv
                × LiveB (alR rd) (θR rd i) (cellW lay-cell (wsz (LF∙ F₁ (μt F₁))))
    mu-cell ns _  (_ , g , vmuC _ pv at lb) = _ , g , pv , at , lb
    mu-cell ns () (_ , g , vnil _)
    mu-cell ns () (_ , g , vcons _ _ _)

    one-name : ∀ {e c x} ns → gets e ns ≡ just (x ∷ []) → Below c ns → e (hd ns) ≡ just x × hd ns < c
    one-name {e} []       () _
    one-name {e} (p ∷ ns) g (b ∷ _) =
      let (w , ws′ , eq , ep , _) = gets-∷ e p ns g
      in trans ep (cong just (sym (Data.List.Properties.∷-injectiveˡ eq))) , b

    seqI-++ : ∀ xs ys c → seqI (xs ++ ys) c ≡ seqI xs (seqI ys c)
    seqI-++ []       ys c = refl
    seqI-++ (x ∷ xs) ys c = cong (seqI (x ∷ [])) (seqI-++ xs ys c)

    twice : ∀ {a} → 1 ≤ a → 1 + a ≤ 1 → ⊥
    twice (s≤s z≤n) (s≤s ())

  -- ★ the step: the layer's words loaded, the cell freed, the placement kept
  step-outμ : ∀ {Δ} {ds′ : Defs Δ} {F₁ Es S U′} {k : Codeᴵ (Es ∣ LF∙ F₁ (μt F₁) ∷ S) U′} {r : Ret U′ T₀}
                {es : Slots Es} {os : Stk S} {i} {v : MV (LF∙ F₁ (μt F₁))} {n σ h}
            → muLay F₁ ≡ lay-cell → (V : VRelated (prim ds′ (lOutμ {F = F₁}) ⨾ k) r (es ∥ mmu i v ∷ˢ os) n σ)
            → InvH (es ∥ (mmu i v ∷ˢ os)) r n h → Inj (VRelated.v-θ V) h
            → Σ ℕ λ N → Σ VState λ σ′ → (stepsS P N σ ≡ σ′)
                × Σ (VRelated k r (es ∥ v ∷ˢ os) n σ′) (λ W → VRelated.v-θ W ≡ VRelated.v-θ V)
                × logOf σ′ ≡ logOf σ × FrameKeep σ σ′ × Tr N σ
  step-outμ{F₁ = F₁} {k = k} {r} {es} {os} {i} {v} {n} {σ} {h} lc
    record { v-θ = θ ; v-pt = vp-low {F} ρ L@(vlow (en ∥ₙ (np ∷ ns₀)) (ei , ec) kk ok σL fi)
           ; v-here = (hc , hb , hf , (pe , (px , po)) , (be , (bp , bo))) ; v-kr = kr ; v-run = ru } inv inj =
    length dn + 1 , σ′ , EQ , (rel′ , refl) , trans (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ R1))))) refl
    , fk (cong AllocState.frame-slots AL1) (cong savedOf AL1) refl refl (cong AllocState.next-heap-ref AL1) KFREE
    , tr-+ {length dn} {1} {σ} T1 T2
    where
      c   = St.fresh σL
      NW  = wsz (LF∙ F₁ (μt F₁))
      K   = cellW lay-cell NW
      dn  = proj₁ (freshV NW c)
      Nx  = nextAt F L (lc , plain-uf refl refl L)
      L′  = Next.L′ Nx
      cK  = codeOf F L′
      e   = VState.env σ
      m   = VState.vmem σ
      H   = LocState.heapMem (Mem.loc m)
      al  = Mem.alloc m
      mc  = mu-cell {rdOf θ σ} {e} np lc px
      wv  = proj₁ mc
      pv  = proj₁ (proj₂ (proj₂ mc))
      lb  = proj₂ (proj₂ (proj₂ (proj₂ mc)))
      on  = one-name {e} {c} np (proj₁ (proj₂ mc)) bp
      len : length dn ≡ length wv
      len = trans (freshV-len NW c) (sym (vv-len pv))
      ge  = freshV-ge NW c
      nd  = Data.List.Relation.Unary.All.map (λ g → Data.Nat.Properties.<⇒≢ (Data.Nat.Properties.<-≤-trans (proj₂ on) g)) ge
      ptr = cellPtr (place θ i)
      σ₀  = vstate (VState.frame σ) (VState.blocks σ) (seqI (ldN (hd np) 0 dn) (seqI (vfree (hd np) K ∷ []) cK)) e m (VState.stack σ)
      eqσ : σ ≡ σ₀
      eqσ = cong (λ cd → record σ { code = cd }) (trans hc (trans (Next.at Nx) (seqI-++ (ldN (hd np) 0 dn) (vfree (hd np) K ∷ []) cK)))
      R1  = ldN-run (VState.frame σ) (VState.blocks σ) (seqI (vfree (hd np) K ∷ []) cK) (VState.stack σ) (hd np) (place θ i) 0 dn wv e m
                    (proj₁ on) nd (proj₁ (proj₂ (proj₂ (proj₂ mc)))) len ru
      m₁  = proj₁ R1
      -- ★ (D744) the loads' trace, then the free's
      T1 : Tr (length dn) σ
      T1 = subst (Tr (length dn)) (sym eqσ)
             (tr-ldN (VState.frame σ) (VState.blocks σ) (seqI (vfree (hd np) K ∷ []) cK) (VState.stack σ) (hd np) (place θ i) 0 dn wv e m
                     (proj₁ on) nd (proj₁ (proj₂ (proj₂ (proj₂ mc)))) len ru)
      T2 : Tr 1 (stepsS P (length dn) σ)
      T2 = subst (Tr 1) (sym (trans (cong (stepsS P (length dn)) eqσ) (proj₁ (proj₂ R1)))) (tr-1 (λ _ → tt))
      AL1 : Mem.alloc m₁ ≡ al
      AL1 = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ R1))))
      e₁  = sets e dn wv
      ep₁ : e₁ (hd np) ≡ just ptr
      ep₁ = trans (sets-miss e dn wv (hd np) nd) (proj₁ on)
      s′  = Mem.loc (withI ptr m₁)
      FA  = freeAll (θ i ∷ []) s′ (Mem.alloc m₁)
      m₂  = mem (proj₁ FA) (proj₂ FA)
      R2  : _
      R2  = free-run K m₁ (θ i) (trans (cong (λ a → AllocState.block-size a (θ i)) AL1) (proj₁ (proj₂ lb)))
                     (trans (cong (λ a → AllocState.freed a (θ i)) AL1) (proj₁ lb)) (Data.Nat.Properties.m≤m⊔n 1 NW)
      σ′  = vstate (VState.frame σ) (VState.blocks σ) cK e₁ m₂ (VState.stack σ)
      EQ : stepsS P (length dn + 1) σ ≡ σ′
      EQ = trans (steps-+ (length dn) 1 σ)
             (trans (cong (stepsS P 1) (trans (cong (stepsS P (length dn)) eqσ) (proj₁ (proj₂ R1))))
                    (trans (free-step (VState.frame σ) (VState.blocks σ) cK (VState.stack σ) (hd np) K e₁ m₁ ep₁ (proj₁ (proj₂ (proj₂ (proj₂ R1)))))
                           (cong (λ q → vstate (VState.frame σ) (VState.blocks σ) cK e₁ q (VState.stack σ)) R2)))
      H₂  = LocState.heapMem (proj₁ FA)
      fm : Frm H H₂ al (proj₂ FA) (θ i ∷ [])
      fm = record
        { h-miss = λ hl q → trans (freeAll-miss (θ i ∷ []) s′ (Mem.alloc m₁) hl q) (cong (λ G → G hl) (proj₁ (proj₂ (proj₂ R1))))
        ; a-size = λ x → cong (λ a → AllocState.block-size a x) AL1
        ; a-next = cong AllocState.next-heap-ref AL1
        ; a-free = λ x q → trans (freeAll-mark-miss (θ i ∷ []) s′ (Mem.alloc m₁) x q) (cong (λ a → AllocState.freed a x) AL1) }
      KFREE : ∀ x → AllocState.next-heap-ref al ≤ x → AllocState.freed (proj₂ FA) x ≡ AllocState.freed al x
      KFREE x le = Frm.a-free fm x ((λ q → Data.Nat.Properties.<-irrefl (sym q) (Data.Nat.Properties.<-≤-trans (proj₁ (proj₂ (proj₂ lb))) le)) ∷ [])
      -- everything but the node off its block
      one≤ : 1 ≤ cnt (mmu i v) i
      one≤ = subst (λ d → 1 ≤ d + cnt v i) (sym (δ-same i)) (s≤s z≤n)
      OFF = off-top θ es (mmu i v) os r inv inj (i ∷ []) (one≤ ∷ [])
      tl : ∀ j → cnt (mmu i v) j ≤ h j
      tl = top-le es (mmu i v) os r inv
      offv : Off θ v (θ i ∷ [])
      offv j hj pj = ne ∷ []
        where
          ne : ¬ θ j ≡ θ i
          ne eq = twice (subst (λ q → 1 ≤ cnt v q) (inj j i (Data.Nat.Properties.≤-trans hj (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤n+m (cnt v j) (δ i j)) (tl j)))
                                                             (Data.Nat.Properties.≤-trans one≤ (tl i)) pj eq) hj)
                        (subst (λ d → d + cnt v i ≤ 1) (δ-same i) (Data.Nat.Properties.≤-trans (tl i) (InvH.i-le1 inv i)))
      up  : c ≤ proj₂ (freshV NW c)
      up  = subst (c ≤_) (sym (freshV-end NW c)) (Data.Nat.Properties.m≤n+m c NW)
      cfgR : CfgN (θ , H₂ , proj₂ FA) e₁ (VLow.nm L′) (es ∥ v ∷ˢ os)
      cfgR = envN-sets c dn wv en es be ge (envN-frame fm en es (proj₁ OFF) pe)
           , ( (wv , gets-sets-fresh e NW c wv (vv-len pv) , vv-frame fm offv pv)
             , stkN-sets c dn wv ns₀ os bo ge (stkN-frame fm ns₀ os (proj₁ (proj₂ OFF)) po))
      rel′ : VRelated k r (es ∥ v ∷ˢ os) n σ′
      rel′ = record
        { v-θ    = θ
        ; v-pt   = vp-low ρ L′
        ; v-here = refl , hb , hf , cfgR , belowA-up en be up , (freshV-below NW c , belowA-up ns₀ bo up)
        ; v-kr   = kr-frame fm (proj₂ (proj₂ OFF)) kr
        ; v-run  = proj₁ (proj₂ (proj₂ (proj₂ R1))) }

  -- ★ step₀'s case: a node taken apart (the run's view: `VCode.Sim.PrimRunView.out-inv`)
  land-outμ-cell : ∀ {Δ} {ds′ : Defs Δ} {F₁ Es S U′} {k : Codeᴵ (Es ∣ LF∙ F₁ (μt F₁) ∷ S) U′} {r : Ret U′ T₀}
                     {es : Slots Es} {os : Stk S} {x : MV (μt F₁)} {w n n′ t σ h k₀}
                 → muLay F₁ ≡ lay-cell → (R : Run ds′ (lOutμ {F = F₁}) mone x n (gives w n′) t)
                 → InvI (es ∥ x ∷ˢ os) r n h → BaseR (prim ds′ (lOutμ {F = F₁}) ⨾ k) r (es ∥ x ∷ˢ os) n σ k₀
                 → Land (StepI.i-prim {k = k} {r = r} {es = es} {os = os} R) σ k₀
  land-outμ-cell lc R = go lc (out-inv (prun R)) R
    where
      go : ∀ {Δ} {ds′ : Defs Δ} {F₁ Es S U′} {k : Codeᴵ (Es ∣ LF∙ F₁ (μt F₁) ∷ S) U′} {r : Ret U′ T₀}
             {es : Slots Es} {os : Stk S} {x : MV (μt F₁)} {w n n′ t σ h k₀}
         → muLay F₁ ≡ lay-cell → Σ Id (λ i → (x ≡ mmu i w) × (n′ ≡ n) × All Mute t) → (R : Run ds′ (lOutμ {F = F₁}) mone x n (gives w n′) t)
         → InvI (es ∥ x ∷ˢ os) r n h → BaseR (prim ds′ (lOutμ {F = F₁}) ⨾ k) r (es ∥ x ∷ˢ os) n σ k₀
         → Land (StepI.i-prim {k = k} {r = r} {es = es} {os = os} R) σ k₀
      go lc′ (i , refl , e₂ , mt) R = land-move (λ V inv inj → step-outμ lc′ V inv inj) R (refl , e₂ , mt)
