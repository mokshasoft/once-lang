-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Step.Exchange (was `VStepXchg`, T4b) — plan 0.159 R2b (D726): ★ THE EXCHANGE OF A
-- TAGGED CELL (`StepI.i-xchg`, `lay-cell`) on the machine and in the base
-- relation. The node `mmu i v` takes the carried layer `w` and gives up its
-- own: the lowering loads the cell's words into fresh names (`ldN`), then
-- stores the carried layer's words into the same cell (`stN`). The heap
-- changes at `i`'s block only (`Frm` over `[θ i]`): every other value of the
-- configuration and of the frames is off it (`VCode.Sim.TopOperandOwned.off-top`), the old layer
-- too (the image counts `i` once, the placement injective on held ids).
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
open import Data.Sum.Base using (inj₁)
open import Data.Bool.Base using (false)
open import Data.Empty using (⊥)
open import Function.Base using (case_of_)
open import Relation.Nullary.Negation.Core using (¬_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.SavedFrames using (savedOf)

module Once.LinCore.VCode.Sim.Step.Exchange
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; μt; LF∙)
open import Once.LinCore.Image.Machine fmt bw
open import Once.LinCore.Image.Run fmt ans bw using (Ret; StepI; Xchg; xg)
open import Once.LinCore.Image.Simulation fmt ans bw using (done)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; Cfg; _∥_; Slots; Stk; _∷ˢ_)
open import Once.LinCore.Image.Universe fmt bw
open import Once.LinCore.Core.Values fmt bw using (MV; mmu; wsz)
open import Once.LinCore.Events.Semantics fmt ans bw using (cnt; δ; δ-same)
open import Once.LinCore.Image.HoldsImage fmt ans bw using (InvH; module InvH; InvI; module InvI)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module Machine; module Step)
open import Once.LinCore.VCode.Compile.Lower fmt bw
open import Once.LinCore.VCode.Lowering.PointLowering fmt bw
open import Once.LinCore.VCode.Sim.TopOperandOwned fmt ans bw using (Inj)
open import Once.LinCore.VCode.Sim.Base.Relation fmt ans bw using (inj-keep)
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Sim.FreeKeepsWords
import Once.LinCore.VCode.Sim.FreeKeepsReturnStack
import Once.LinCore.VCode.Sim.TopOperandOwned
import Once.LinCore.VCode.Sim.Base.Relation
import Once.LinCore.VCode.Trace.Residue
import Once.LinCore.VCode.Trace.Exchange

module SX {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (P : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf
  open At U ncty using (VLow; vlow; module VLow; Next; module Next; nextAt; codeOf)
  open Lowering U ncty using (seqI)
  open Rel {FS} U wordOf using (W; At; cellPtr)
  open VRelW {FS} U wordOf using (VV; vmuC; vnil; vcons; vv-len; place; θR; hpR; alR; LiveB)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; gets; sets; Mem; module Mem)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepsS)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (Below; gets-∷; gets-len; sets-miss; gets-sets-below; freshV-ge; freshV-end; freshV-below; freshV-len; gets-sets-fresh; below-up)
  open Once.LinCore.VCode.Sim.Names.V fmt ans bw {FS} U wordOf ldConst using (ValN; CfgN; BelowA; envN-sets; stkN-sets; belowA-up)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (ldN-run; stN-run; steps-+)
  open Once.LinCore.VCode.Sim.FreeKeepsWords.F fmt ans bw {FS} U wordOf using (Frm; Off; vv-frame)
  open Once.LinCore.VCode.Sim.FreeKeepsWords.N fmt ans bw {FS} U wordOf ldConst using (envN-frame; stkN-frame)
  open Once.LinCore.VCode.Sim.FreeKeepsReturnStack.K fmt ans bw {FS} ds f ldConst fr wordOf using (kr-frame)
  open Once.LinCore.VCode.Sim.TopOperandOwned.O fmt ans bw {FS} ds f ldConst fr wordOf using (off-top; top-le)
  open Once.LinCore.VCode.Sim.Base.Relation.BR fmt ans bw {FS} ds f ldConst fr wordOf using (BaseR; base; module L)
  open L P using (Land; land)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr)
  open Once.LinCore.VCode.Trace.Exchange.XT fmt bw {FS} ldConst fr P U ncty using (tr-ldst; tr-stN; tr-plus)

  logOf : VState → _
  logOf σ = LocState.ev-log (Mem.loc (VState.vmem σ))

  private
    -- a tagged cell's words, its block live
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

    θ-subst : ∀ {sh U′} {c : Codeᴵ sh U′} {r : Ret U′ T₀} {m : Cfg sh} {n} {σ₁ σ₂ : VState} (e : σ₁ ≡ σ₂) (W : VRelated c r m n σ₁)
            → VRelated.v-θ (subst (VRelated c r m n) e W) ≡ VRelated.v-θ W
    θ-subst refl W = refl

    twice : ∀ {a} → 1 ≤ a → 1 + a ≤ 1 → ⊥
    twice (s≤s z≤n) (s≤s ())

  -- ★ the step (the placement kept)
  step-xchg-cell : ∀ {F₁ Es S U′} {k : Codeᴵ (Es ∣ μt F₁ ∷ LF∙ F₁ (μt F₁) ∷ S) U′} {r : Ret U′ T₀}
                     {es : Slots Es} {os : Stk S} {i} {v w : MV (LF∙ F₁ (μt F₁))} {n σ h}
                 → muLay F₁ ≡ lay-cell → (V : VRelated (xchg refl ⨾ k) r (es ∥ mmu i v ∷ˢ w ∷ˢ os) n σ)
                 → InvH (es ∥ (mmu i v ∷ˢ w ∷ˢ os)) r n h → Inj (VRelated.v-θ V) h
                 → Σ ℕ λ N → Σ (VRelated k r (es ∥ mmu i w ∷ˢ v ∷ˢ os) n (stepsS P N σ)) (λ W → VRelated.v-θ W ≡ VRelated.v-θ V)
                     × logOf (stepsS P N σ) ≡ logOf σ × FrameKeep σ (stepsS P N σ) × Tr N σ
  step-xchg-cell {F₁} {Es} {S} {k = k} {r} {es} {os} {i} {v} {w} {n} {σ} {h} lc
    record { v-θ = θ ; v-pt = vp-low {F} ρ L@(vlow (en ∥ₙ (np ∷ nl ∷ nr)) (ei , ec) kk kg σL fi)
           ; v-here = (hc , hb , hf , (pe , (px , (pa , pr))) , (be , (bp , (bl , br)))) ; v-kr = kr ; v-run = ru } inv inj =
    length dn + length nl , (subst (λ τ → VRelated k r (es ∥ mmu i w ∷ˢ v ∷ˢ os) n τ) (sym EQ) rel′ , θ-subst (sym EQ) rel′)
    , trans (cong logOf EQ) (trans (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ R2)))))) (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ R1))))))
    , keep-by {σ = σ} EQ (fk (cong AllocState.frame-slots ALL) (cong savedOf ALL) refl refl (cong AllocState.next-heap-ref ALL) (λ x _ → cong (λ a → AllocState.freed a x) ALL))
    , TRc
    where
      c   = St.fresh σL
      NW  = wsz (LF∙ F₁ (μt F₁))
      dn  = proj₁ (freshV NW c)
      Nx  = nextAt F L lc
      L′  = Next.L′ Nx
      rd  = rdOf θ σ
      e   = VState.env σ
      m   = VState.vmem σ
      H   = LocState.heapMem (Mem.loc m)
      al  = Mem.alloc m
      mc  = mu-cell {rd} {e} np lc px
      wv  = proj₁ mc
      pv  = proj₁ (proj₂ (proj₂ mc))
      lb  = proj₂ (proj₂ (proj₂ (proj₂ mc)))
      wsa = proj₁ pa
      ga  = proj₁ (proj₂ pa)
      pw  = proj₂ (proj₂ pa)
      on  = one-name {e} {c} np (proj₁ (proj₂ mc)) bp
      len : length dn ≡ length wv
      len = trans (freshV-len NW c) (sym (vv-len pv))
      ge  = freshV-ge NW c
      nd  = Data.List.Relation.Unary.All.map (λ g → Data.Nat.Properties.<⇒≢ (Data.Nat.Properties.<-≤-trans (proj₂ on) g)) ge
      cK  = codeOf F L′
      σ₀  = vstate (VState.frame σ) (VState.blocks σ) (seqI (ldN (hd np) 0 dn) (seqI (stN (hd np) 0 nl) cK)) e m (VState.stack σ)
      codeEq : VState.code σ ≡ seqI (ldN (hd np) 0 dn) (seqI (stN (hd np) 0 nl) cK)
      codeEq = trans hc (trans (Next.at Nx) (seqI-++ (ldN (hd np) 0 dn) (stN (hd np) 0 nl) cK))
      eqσ : σ ≡ σ₀
      eqσ = cong (λ cd → record σ { code = cd }) codeEq
      R1  = ldN-run (VState.frame σ) (VState.blocks σ) (seqI (stN (hd np) 0 nl) cK) (VState.stack σ) (hd np) (place θ i) 0 dn wv e m
                    (proj₁ on) nd (proj₁ (proj₂ (proj₂ (proj₂ mc)))) len ru
      m₁  = proj₁ R1
      AL1 = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ R1))))
      e₁  = sets e dn wv
      ep₁ : e₁ (hd np) ≡ just (cellPtr (place θ i))
      ep₁ = trans (sets-miss e dn wv (hd np) nd) (proj₁ on)
      ga₁ : gets e₁ nl ≡ just wsa
      ga₁ = trans (gets-sets-below e c dn wv nl bl ge) ga
      fr₁ : AllocState.freed (Mem.alloc m₁) (θ i) ≡ false
      fr₁ = trans (cong (λ a → AllocState.freed a (θ i)) AL1) (proj₁ lb)
      lnl : length nl ≡ NW
      lnl = trans (sym (gets-len e nl ga)) (vv-len pw)
      le₁ : 0 + length nl ≤ AllocState.block-size (Mem.alloc m₁) (θ i)
      le₁ = subst (length nl ≤_) (sym (trans (cong (λ a → AllocState.block-size a (θ i)) AL1) (proj₁ (proj₂ lb))))
                  (subst (_≤ cellW lay-cell NW) (sym lnl) (Data.Nat.Properties.m≤n⊔m 1 NW))
      R2  = stN-run (VState.frame σ) (VState.blocks σ) cK (VState.stack σ) (hd np) (place θ i) 0 nl wsa e₁ m₁ ep₁ ga₁ fr₁ le₁
                    (proj₁ (proj₂ (proj₂ (proj₂ R1))))
      m₂  = proj₁ R2
      ALL : Mem.alloc m₂ ≡ al
      ALL = trans (proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ R2)))))) AL1
      H₂  = LocState.heapMem (Mem.loc m₂)
      TRc : Tr (length dn + length nl) σ
      TRc = tr-plus {length dn} {length nl} (trans (cong (stepsS P (length dn)) eqσ) (proj₁ (proj₂ R1)))
              (tr-ldst σ (hd np) dn nl cK codeEq (trans (freshV-len NW c) (sym lnl)))
              (tr-stN (VState.frame σ) (VState.blocks σ) cK (VState.stack σ) (hd np) 0 nl e₁ m₁)
      σ′  = vstate (VState.frame σ) (VState.blocks σ) cK e₁ m₂ (VState.stack σ)
      EQ : stepsS P (length dn + length nl) σ ≡ σ′
      EQ = trans (steps-+ (length dn) (length nl) σ)
             (trans (cong (stepsS P (length nl)) (trans (cong (stepsS P (length dn)) eqσ) (proj₁ (proj₂ R1)))) (proj₁ (proj₂ R2)))
      -- the heap: written at `i`'s block only
      fm : Frm H H₂ al (Mem.alloc m₂) (θ i ∷ [])
      fm = record
        { h-miss = λ hl q → trans (proj₁ (proj₂ (proj₂ (proj₂ R2))) hl (inj₁ (Data.List.Relation.Unary.All.head q)))
                                  (cong (λ G → G hl) (proj₁ (proj₂ (proj₂ R1))))
        ; a-size = λ x → cong (λ a → AllocState.block-size a x) ALL
        ; a-next = cong AllocState.next-heap-ref ALL
        ; a-free = λ x _ → cong (λ a → AllocState.freed a x) ALL }
      -- everything but the node off its block
      one≤ : 1 ≤ cnt (mmu i v) i
      one≤ = subst (λ d → 1 ≤ d + cnt v i) (sym (δ-same i)) (s≤s z≤n)
      OFF = off-top θ es (mmu i v) (w ∷ˢ os) r inv inj (i ∷ []) (one≤ ∷ [])
      tl : ∀ j → cnt (mmu i v) j ≤ h j
      tl = top-le es (mmu i v) (w ∷ˢ os) r inv
      offv : Off θ v (θ i ∷ [])
      offv j hj pj = ne ∷ []
        where
          ne : ¬ θ j ≡ θ i
          ne eq = twice (subst (λ q → 1 ≤ cnt v q) (inj j i (Data.Nat.Properties.≤-trans hj (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤n+m (cnt v j) (δ i j)) (tl j)))
                                                             (Data.Nat.Properties.≤-trans one≤ (tl i)) pj eq) hj)
                        (subst (λ d → d + cnt v i ≤ 1) (δ-same i) (Data.Nat.Properties.≤-trans (tl i) (InvH.i-le1 inv i)))
      rd₂ = rdOf θ σ′
      up  : c ≤ proj₂ (freshV NW c)
      up  = subst (c ≤_) (sym (freshV-end NW c)) (Data.Nat.Properties.m≤n+m c NW)
      cfgR : CfgN rd₂ e₁ (VLow.nm L′) (es ∥ mmu i w ∷ˢ v ∷ˢ os)
      cfgR = envN-sets c dn wv en es be ge (envN-frame fm en es (proj₁ OFF) pe)
           , ( (cellPtr (place θ i) ∷ [] , trans (gets-sets-below e c dn wv np bp ge) (proj₁ (proj₂ mc))
               , vmuC lc (vv-frame fm (proj₁ (proj₁ (proj₂ OFF))) pw) (proj₁ (proj₂ (proj₂ R2)))
                      (subst (λ a → LiveB a (θ i) (cellW lay-cell NW)) (sym ALL) lb))
             , ( (wv , gets-sets-fresh e NW c wv (vv-len pv) , vv-frame fm offv pv)
               , stkN-sets c dn wv nr os br ge (stkN-frame fm nr os (proj₂ (proj₁ (proj₂ OFF))) pr)))
      rel′ : VRelated k r (es ∥ mmu i w ∷ˢ v ∷ˢ os) n σ′
      rel′ = record
        { v-θ    = θ
        ; v-pt   = vp-low ρ L′
        ; v-here = refl , hb , hf , cfgR
                   , belowA-up en be up , (below-up np bp up , (freshV-below NW c , belowA-up nr br up))
        ; v-kr   = kr-frame fm (proj₂ (proj₂ OFF)) kr
        ; v-run  = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ R2)))) }

  -- ★ step₀'s case: the exchange of a tagged cell
  land-xchg-cell : ∀ {Es F₁ S U′} {k : Codeᴵ (Es ∣ μt F₁ ∷ LF∙ F₁ (μt F₁) ∷ S) U′} {r : Ret U′ T₀} {es}
                     {x x′ : MV (μt F₁)} {a a′ : MV (LF∙ F₁ (μt F₁))} {os n σ h k₀}
                 → muLay F₁ ≡ lay-cell → (g : Xchg refl x a x′ a′) → InvI (es ∥ x ∷ˢ a ∷ˢ os) r n h
                 → BaseR (xchg refl ⨾ k) r (es ∥ x ∷ˢ a ∷ˢ os) n σ k₀
                 → Land (StepI.i-xchg {k = k} {r = r} {es = es} {os = os} {n = n} g) σ k₀
  land-xchg-cell {k = k} {r} {es} {os = os} {n} {σ} {k₀ = k₀} lc g@xg inv (base V (_ , hfk) inj hfr fok) =
    case step-xchg-cell lc V (InvI.i-h inv) (inj (InvI.i-h inv)) of λ where
      (N , (W , θW) , LOG , K , T) →
        land N k₀ done refl
             (base W hfk (λ {h′} inv′ → subst (λ θ → Inj θ h′) (sym θW)
                (inj-keep (StepI.i-xchg {k = k} {r = r} {es = es} {os = os} {n = n} g) (InvI.i-h inv) [] (inj (InvI.i-h inv)) inv′)) hfr (frame-keep K fok))
             refl (trans LOG (sym (Data.List.Properties.++-identityʳ _))) (Data.Nat.Properties.m≤n+m k₀ _) T
