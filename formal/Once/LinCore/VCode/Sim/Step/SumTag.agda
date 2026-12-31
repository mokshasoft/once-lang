-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Step.SumTag (was `VStepTag`, T4b) — plan 0.159 R2b (D731): ★ A SUM BUILT (`linl`,
-- `linr`) on the machine and in the base relation. The lowering loads the
-- tag into a fresh name `t` (`vtag t 0/1`); the sum's names are `t`, the
-- payload's names, then `t` again as padding up to the wider side
-- (`sumN`). The image moves the payload (no event): the placement, the heap
-- and the allocator are kept.
-- FrameOK after the step comes by `subst` over the run (as
-- `VCode.Sim.Step.NodeIn`). Before D732's `VPRun` view, `land-inl`/`land-inr`
-- took ~8 s each and the module 42 s alone.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _⊔_; _∸_)
import Data.Nat
import Data.Nat.Properties
open import Data.List using (List; []; _∷_; length; _++_; replicate)
import Data.List.Properties
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All.Properties
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Function.Base using (case_of_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; SV-Tag; LocState; module LocState)

module Once.LinCore.VCode.Sim.Step.SumTag
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; _⊕t_; Bt; linl; linr; lconst; lit)
open import Once.LinCore.Image.Machine fmt bw
open import Once.LinCore.Image.Run fmt ans bw using (Ret; StepI)
open import Once.LinCore.Image.Simulation fmt ans bw using (done)
open import Once.LinCore.Image.HoldsImage fmt ans bw using (InvH; InvI; module InvI)
open import Once.LinCore.Image.Configurations fmt bw using (Cfg; _∣_; _∥_; Slots; Stk; _∷ˢ_)
open import Once.LinCore.Image.Universe fmt bw
open import Once.LinCore.Core.Values fmt bw using (MV; minl; minr; mone; mbase; wsz)
open import Once.LinCore.Events.Semantics fmt ans bw using (Run; gives)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW)
open import Once.LinCore.VCode.Syntax fmt using (VFun; vtag; vlit; module Machine; module Step)
open import Once.LinCore.VCode.Compile.Lower fmt bw
open import Once.LinCore.VCode.Lowering.PointLowering fmt bw
open import Once.LinCore.VCode.Sim.TopOperandOwned fmt ans bw using (Inj)
open import Once.LinCore.VCode.Sim.Base.Relation fmt ans bw using (inj-keep; Mute; mute-na; mute-nio)
open import Once.LinCore.VCode.Sim.PrimRunView fmt ans bw using (prun; inl-inv; inr-inv; const-inv)
open import Once.LinCore.Machine.OpStep fmt ans bw using (ioEvent)
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Sim.Base.Relation
import Once.LinCore.VCode.Trace.Residue
import Once.LinCore.VCode.Trace.ResidueLowering

module ST {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (P : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf
  open At U ncty using (VLow; vlow; module VLow; Next; module Next; nextAt; codeOf)
  open Pk U ncty using (plain-uf)
  open Md U ncty using (IsT)
  open Lowering U ncty using (seqI)
  open Rel {FS} U wordOf using (W)
  open VRelW {FS} U wordOf using (VV; vinl; vinr; vbase; vv-len)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; gets; set; Mem; module Mem)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepsS)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (Below; gets-len; gets-∷⁺; gets-++⁺; set-hit; gets-sets-below; below-up; gets-sets-fresh; freshV-below)
  open Once.LinCore.VCode.Sim.Names.V fmt ans bw {FS} U wordOf ldConst using (ValN; CfgN; envN-sets; stkN-sets; belowA-up)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (tag-step; tagM; lit-step; outM; LitOK)
  open Once.LinCore.VCode.Sim.Base.Relation.BR fmt ans bw {FS} ds f ldConst fr wordOf using (BaseR; base; module BaseR; module L)
  open L P using (Land; module Land; land)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr)
  open Once.LinCore.VCode.Trace.ResidueLowering.SL fmt bw {FS} ldConst fr P U ncty using (tr-seq)

  logOf : VState → _
  logOf σ = LocState.ev-log (Mem.loc (VState.vmem σ))

  private
    gets-rep : ∀ e c w k → e c ≡ just w → gets e (replicate k c) ≡ just (replicate k w)
    gets-rep e c w zero    ec = refl
    gets-rep e c w (suc k) ec = gets-∷⁺ e c (replicate k c) ec (gets-rep e c w k ec)

  -- ★ the sum's names after the tag: the tag, the payload's words, the tag as padding
  sum-gets : ∀ e c d ns {ws} M → Below c ns → gets e ns ≡ just ws
           → gets (set e c (SV-Tag d)) (sumN c ns M) ≡ just (SV-Tag d ∷ ws ++ replicate (M ∸ length ns) (SV-Tag d))
  sum-gets e c d ns M bl g =
    gets-∷⁺ (set e c (SV-Tag d)) c (ns ++ replicate (M ∸ length ns) c) (set-hit e c (SV-Tag d))
      (gets-++⁺ (set e c (SV-Tag d)) ns (replicate (M ∸ length ns) c)
         (trans (gets-sets-below e c (c ∷ []) (SV-Tag d ∷ []) ns bl (Data.Nat.Properties.≤-refl ∷ [])) g)
         (gets-rep (set e c (SV-Tag d)) c (SV-Tag d) (M ∸ length ns) (set-hit e c (SV-Tag d))))

  sum-len : ∀ (ns : List ℕ) (ws : List W) x {a} M → length ws ≡ length ns → length ns ≡ a → a ≤ M
          → length (ws ++ replicate (M ∸ length ns) x) ≡ M
  sum-len ns ws x M lw refl le =
    trans (Data.List.Properties.length-++ ws)
          (trans (cong₂ _+_ lw (Data.List.Properties.length-replicate (M ∸ length ns)))
                 (Data.Nat.Properties.m+[n∸m]≡n le))

  sum-below : ∀ c ns M → Below c ns → Below (suc c) (sumN c ns M)
  sum-below c ns M bl =
    Data.Nat.Properties.n<1+n c
    ∷ Data.List.Relation.Unary.All.Properties.++⁺ (below-up ns bl (Data.Nat.Properties.n≤1+n c))
        (Data.List.Relation.Unary.All.Properties.replicate⁺ (M ∸ length ns) (Data.Nat.Properties.n<1+n c))

  -- ★ the step: one tag loaded, the placement kept
  step-inl : ∀ {Δ} {ds′ : Defs Δ} {A B Es S U′} {k : Codeᴵ (Es ∣ (A ⊕t B) ∷ S) U′} {r : Ret U′ T₀}
               {es : Slots Es} {os : Stk S} {a : MV A} {n σ}
           → (V : VRelated (prim ds′ (linl {A = A} {B = B}) ⨾ k) r (es ∥ a ∷ˢ os) n σ) → PlainP (VRelated.v-pt V)
           → Σ ℕ λ N → Σ VState λ σ′ → (stepsS P N σ ≡ σ′)
               × Σ (VRelated k r (es ∥ minl {B = B} a ∷ˢ os) n σ′) (λ W → VRelated.v-θ W ≡ VRelated.v-θ V)
               × logOf σ′ ≡ logOf σ × FrameKeep σ σ′ × Tr N σ
  step-inl {A = A} {B} {k = k} {r} {es} {os} {a} {n} {σ}
    record { v-θ = θ ; v-pt = vp-low {F} ρ L@(vlow (en ∥ₙ (na ∷ ns₀)) (ei , ec) kk ok σL fi)
           ; v-here = (hc , hb , hf , (pe , (pv , po)) , (be , (bv , bo))) ; v-kr = kr ; v-run = ru } uf =
    1 , σ′ , EQ , (rel′ , refl) , refl , fk refl refl refl refl refl (λ _ _ → refl)
      , tr-seq (vtag c 0 ∷ []) cK σ (trans hc (Next.at Nx)) (tt , tt)
    where
      c   = St.fresh σL
      M   = wsz A ⊔ wsz B
      Nx  = nextAt F L (tt , uf)
      L′  = Next.L′ Nx
      cK  = codeOf F L′
      e   = VState.env σ
      m   = VState.vmem σ
      tg  = SV-Tag 0
      e₁  = set e c tg
      σ₀  = vstate (VState.frame σ) (VState.blocks σ) (seqI (vtag c 0 ∷ []) cK) e m (VState.stack σ)
      eqσ : σ ≡ σ₀
      eqσ = cong (λ cd → record σ { code = cd }) (trans hc (Next.at Nx))
      σ′  = vstate (VState.frame σ) (VState.blocks σ) cK e₁ (tagM m 0) (VState.stack σ)
      EQ : stepsS P 1 σ ≡ σ′
      EQ = trans (cong (stepsS P 1) eqσ) (tag-step (VState.frame σ) (VState.blocks σ) cK (VState.stack σ) c 0 e m ru)
      wsa = proj₁ pv
      ga  = proj₁ (proj₂ pv)
      pa  = proj₂ (proj₂ pv)
      lna : length na ≡ wsz A
      lna = trans (sym (gets-len e na ga)) (vv-len pa)
      top : ValN (θ , LocState.heapMem (Mem.loc m) , Mem.alloc m) e₁ (sumN c na M) (minl {B = B} a)
      top = _ , sum-gets e c 0 na M bv ga
              , vinl pa (sum-len na wsa tg M (gets-len e na ga) lna (Data.Nat.Properties.m≤m⊔n (wsz A) (wsz B)))
      ge  : All (c ≤_) (c ∷ [])
      ge  = Data.Nat.Properties.≤-refl ∷ []
      up  : c ≤ suc c
      up  = Data.Nat.Properties.n≤1+n c
      rel′ : VRelated k r (es ∥ minl a ∷ˢ os) n σ′
      rel′ = record
        { v-θ    = θ
        ; v-pt   = vp-low ρ L′
        ; v-here = refl , hb , hf
                   , ( envN-sets c (c ∷ []) (tg ∷ []) en es be ge pe
                     , (top , stkN-sets c (c ∷ []) (tg ∷ []) ns₀ os bo ge po))
                   , belowA-up en be up , (sum-below c na M bv , belowA-up ns₀ bo up)
        ; v-kr   = kr
        ; v-run  = ru }

  -- ★ the right injection: the same, the tag 1
  step-inr : ∀ {Δ} {ds′ : Defs Δ} {A B Es S U′} {k : Codeᴵ (Es ∣ (A ⊕t B) ∷ S) U′} {r : Ret U′ T₀}
               {es : Slots Es} {os : Stk S} {a : MV B} {n σ}
           → (V : VRelated (prim ds′ (linr {A = A} {B = B}) ⨾ k) r (es ∥ a ∷ˢ os) n σ) → PlainP (VRelated.v-pt V)
           → Σ ℕ λ N → Σ VState λ σ′ → (stepsS P N σ ≡ σ′)
               × Σ (VRelated k r (es ∥ minr {A = A} a ∷ˢ os) n σ′) (λ W → VRelated.v-θ W ≡ VRelated.v-θ V)
               × logOf σ′ ≡ logOf σ × FrameKeep σ σ′ × Tr N σ
  step-inr {A = A} {B} {k = k} {r} {es} {os} {a} {n} {σ}
    record { v-θ = θ ; v-pt = vp-low {F} ρ L@(vlow (en ∥ₙ (na ∷ ns₀)) (ei , ec) kk ok σL fi)
           ; v-here = (hc , hb , hf , (pe , (pv , po)) , (be , (bv , bo))) ; v-kr = kr ; v-run = ru } uf =
    1 , σ′ , EQ , (rel′ , refl) , refl , fk refl refl refl refl refl (λ _ _ → refl)
      , tr-seq (vtag c 1 ∷ []) cK σ (trans hc (Next.at Nx)) (tt , tt)
    where
      c   = St.fresh σL
      M   = wsz A ⊔ wsz B
      Nx  = nextAt F L (tt , uf)
      L′  = Next.L′ Nx
      cK  = codeOf F L′
      e   = VState.env σ
      m   = VState.vmem σ
      tg  = SV-Tag 1
      e₁  = set e c tg
      σ₀  = vstate (VState.frame σ) (VState.blocks σ) (seqI (vtag c 1 ∷ []) cK) e m (VState.stack σ)
      eqσ : σ ≡ σ₀
      eqσ = cong (λ cd → record σ { code = cd }) (trans hc (Next.at Nx))
      σ′  = vstate (VState.frame σ) (VState.blocks σ) cK e₁ (tagM m 1) (VState.stack σ)
      EQ : stepsS P 1 σ ≡ σ′
      EQ = trans (cong (stepsS P 1) eqσ) (tag-step (VState.frame σ) (VState.blocks σ) cK (VState.stack σ) c 1 e m ru)
      wsa = proj₁ pv
      ga  = proj₁ (proj₂ pv)
      pa  = proj₂ (proj₂ pv)
      lna : length na ≡ wsz B
      lna = trans (sym (gets-len e na ga)) (vv-len pa)
      top : ValN (θ , LocState.heapMem (Mem.loc m) , Mem.alloc m) e₁ (sumN c na M) (minr {A = A} a)
      top = _ , sum-gets e c 1 na M bv ga
              , vinr pa (sum-len na wsa tg M (gets-len e na ga) lna (Data.Nat.Properties.m≤n⊔m (wsz A) (wsz B)))
      ge  : All (c ≤_) (c ∷ [])
      ge  = Data.Nat.Properties.≤-refl ∷ []
      up  : c ≤ suc c
      up  = Data.Nat.Properties.n≤1+n c
      rel′ : VRelated k r (es ∥ minr {A = A} a ∷ˢ os) n σ′
      rel′ = record
        { v-θ    = θ
        ; v-pt   = vp-low ρ L′
        ; v-here = refl , hb , hf
                   , ( envN-sets c (c ∷ []) (tg ∷ []) en es be ge pe
                     , (top , stkN-sets c (c ∷ []) (tg ∷ []) ns₀ os bo ge po))
                   , belowA-up en be up , (sum-below c na M bv , belowA-up ns₀ bo up)
        ; v-kr   = kr
        ; v-run  = ru }

  -- ★ (D732) a literal: its word loaded into a fresh name (the instance's load, `LitOK`), the placement kept
  step-lit : ∀ {Δ} {ds′ : Defs Δ} {b} {lv : Lit b} {Es S U′} {k : Codeᴵ (Es ∣ Bt b ∷ S) U′} {r : Ret U′ T₀}
               {es : Slots Es} {os : Stk S} {v : MV One} {n σ}
           → LitOK → (V : VRelated (prim ds′ (lconst lv) ⨾ k) r (es ∥ v ∷ˢ os) n σ)
           → Σ ℕ λ N → Σ VState λ σ′ → (stepsS P N σ ≡ σ′)
               × Σ (VRelated k r (es ∥ mbase (lit lv) ∷ˢ os) n σ′) (λ W → VRelated.v-θ W ≡ VRelated.v-θ V)
               × logOf σ′ ≡ logOf σ × FrameKeep σ σ′ × Tr N σ
  step-lit {lv = lv} {k = k} {r} {es} {os} {n = n} {σ} lok
    record { v-θ = θ ; v-pt = vp-low {F} ρ L@(vlow (en ∥ₙ (na ∷ ns₀)) (ei , ec) kk ok σL fi)
           ; v-here = (hc , hb , hf , (pe , (pv , po)) , (be , (bv , bo))) ; v-kr = kr ; v-run = ru } =
    1 , σ′ , EQ , (rel′ , refl) , refl , fk refl refl refl refl refl (λ _ _ → refl)
      , tr-seq (vlit c lv ∷ []) cK σ (trans hc (Next.at Nx)) (tt , tt)
    where
      c   = St.fresh σL
      Nx  = nextAt F L (tt , plain-uf refl refl L)
      L′  = Next.L′ Nx
      cK  = codeOf F L′
      e   = VState.env σ
      m   = VState.vmem σ
      x   = wordOf (lit lv)
      e₁  = set e c x
      σ₀  = vstate (VState.frame σ) (VState.blocks σ) (seqI (vlit c lv ∷ []) cK) e m (VState.stack σ)
      eqσ : σ ≡ σ₀
      eqσ = cong (λ cd → record σ { code = cd }) (trans hc (Next.at Nx))
      σ′  = vstate (VState.frame σ) (VState.blocks σ) cK e₁ (outM m x) (VState.stack σ)
      EQ : stepsS P 1 σ ≡ σ′
      EQ = trans (cong (stepsS P 1) eqσ)
                 (lit-step (VState.frame σ) (VState.blocks σ) cK (VState.stack σ) c lv e m ru (lok lv m ru))
      ge  : All (c ≤_) (c ∷ [])
      ge  = Data.Nat.Properties.≤-refl ∷ []
      up  : c ≤ suc c
      up  = Data.Nat.Properties.n≤1+n c
      rel′ : VRelated k r (es ∥ mbase (lit lv) ∷ˢ os) n σ′
      rel′ = record
        { v-θ    = θ
        ; v-pt   = vp-low ρ L′
        ; v-here = refl , hb , hf
                   , ( envN-sets c (c ∷ []) (x ∷ []) en es be ge pe
                     , ((x ∷ [] , gets-sets-fresh e 1 c (x ∷ []) refl , vbase)
                       , stkN-sets c (c ∷ []) (x ∷ []) ns₀ os bo ge po))
                   , belowA-up en be up , (freshV-below 1 c , belowA-up ns₀ bo up)
        ; v-kr   = kr
        ; v-run  = ru }

  -- ★ (D732) step₀'s case at a prim the image runs as a move: its step on the machine, the run's view
  -- (G1) the same at the base's own point: the step given for its relation alone
  land-move′ : ∀ {Δ} {ds′ : Defs Δ} {Es A B S U′} {g : LTm Δ A B} {k : Codeᴵ (Es ∣ B ∷ S) U′} {r : Ret U′ T₀}
                 {es : Slots Es} {v : MV A} {w₀ w : MV B} {os : Stk S} {n n′ t σ h k₀}
             → (R : Run ds′ g mone v n (gives w n′) t) → (w ≡ w₀) × (n′ ≡ n) × All Mute t
             → InvI (es ∥ v ∷ˢ os) r n h → (b : BaseR (prim ds′ g ⨾ k) r (es ∥ v ∷ˢ os) n σ k₀)
             → (InvH (es ∥ v ∷ˢ os) r n h → Inj (VRelated.v-θ (BaseR.rel b)) h
                → Σ ℕ λ N → Σ VState λ σ′ → (stepsS P N σ ≡ σ′)
                    × Σ (VRelated k r (es ∥ w₀ ∷ˢ os) n σ′) (λ W → VRelated.v-θ W ≡ VRelated.v-θ (BaseR.rel b))
                    × logOf σ′ ≡ logOf σ × FrameKeep σ σ′ × Tr N σ)
             → Land (StepI.i-prim {k = k} {r = r} {es = es} {os = os} R) σ k₀
  land-move′ {k = k} {r} {es} {os = os} {σ = σ} {k₀ = k₀} R (refl , refl , mt) inv (base V (_ , hfk) inj hfr fok) step =
    case step (InvI.i-h inv) (inj (InvI.i-h inv)) of λ where
      (N , σ′ , Eq , (W , θW) , LOG , K , T) → case moved Eq W of λ where
        (W′ , θW′) →
          land N k₀ done refl
            (base W′ hfk
               (λ {h′} inv′ → subst (λ θ → Inj θ h′) (sym (trans θW′ θW))
                  (inj-keep (StepI.i-prim {k = k} {r = r} {es = es} {os = os} R) (InvI.i-h inv) (mute-na mt) (inj (InvI.i-h inv)) inv′))
               hfr (subst FrameOK (sym Eq) (frame-keep K fok)))
            refl
            (trans (cong logOf Eq) (trans LOG (sym (trans (cong (λ z → logOf σ ++ Data.List.map ioEvent z) (mute-nio mt))
                                                          (Data.List.Properties.++-identityʳ _)))))
            (Data.Nat.Properties.m≤n+m k₀ _) T

  land-move : ∀ {Δ} {ds′ : Defs Δ} {Es A B S U′} {g : LTm Δ A B} {k : Codeᴵ (Es ∣ B ∷ S) U′} {r : Ret U′ T₀}
                {es : Slots Es} {v : MV A} {w₀ w : MV B} {os : Stk S} {n n′ t σ h k₀}
            → ((V : VRelated (prim ds′ g ⨾ k) r (es ∥ v ∷ˢ os) n σ) → InvH (es ∥ v ∷ˢ os) r n h → Inj (VRelated.v-θ V) h
               → Σ ℕ λ N → Σ VState λ σ′ → (stepsS P N σ ≡ σ′)
                   × Σ (VRelated k r (es ∥ w₀ ∷ˢ os) n σ′) (λ W → VRelated.v-θ W ≡ VRelated.v-θ V)
                   × logOf σ′ ≡ logOf σ × FrameKeep σ σ′ × Tr N σ)
            → (R : Run ds′ g mone v n (gives w n′) t) → (w ≡ w₀) × (n′ ≡ n) × All Mute t
            → InvI (es ∥ v ∷ˢ os) r n h → BaseR (prim ds′ g ⨾ k) r (es ∥ v ∷ˢ os) n σ k₀
            → Land (StepI.i-prim {k = k} {r = r} {es = es} {os = os} R) σ k₀
  land-move step R e inv b = land-move′ R e inv b (step (BaseR.rel b))

  land-inl : ∀ {Δ} {ds′ : Defs Δ} {A B Es S U′} {k : Codeᴵ (Es ∣ (A ⊕t B) ∷ S) U′} {r : Ret U′ T₀}
               {es : Slots Es} {os : Stk S} {a : MV A} {w : MV (A ⊕t B)} {n n′ t σ h k₀}
           → (R : Run ds′ (linl {A = A} {B = B}) mone a n (gives w n′) t)
           → InvI (es ∥ a ∷ˢ os) r n h → (bb : BaseR (prim ds′ (linl {A = A} {B = B}) ⨾ k) r (es ∥ a ∷ˢ os) n σ k₀)
           → PlainP (VRelated.v-pt (BaseR.rel bb))
           → Land (StepI.i-prim {k = k} {r = r} {es = es} {os = os} R) σ k₀
  land-inl R inv bb uf = land-move′ R (inl-inv (prun R)) inv bb (λ _ _ → step-inl (BaseR.rel bb) uf)

  land-inr : ∀ {Δ} {ds′ : Defs Δ} {A B Es S U′} {k : Codeᴵ (Es ∣ (A ⊕t B) ∷ S) U′} {r : Ret U′ T₀}
               {es : Slots Es} {os : Stk S} {b : MV B} {w : MV (A ⊕t B)} {n n′ t σ h k₀}
           → (R : Run ds′ (linr {A = A} {B = B}) mone b n (gives w n′) t)
           → InvI (es ∥ b ∷ˢ os) r n h → (bb : BaseR (prim ds′ (linr {A = A} {B = B}) ⨾ k) r (es ∥ b ∷ˢ os) n σ k₀)
           → PlainP (VRelated.v-pt (BaseR.rel bb))
           → Land (StepI.i-prim {k = k} {r = r} {es = es} {os = os} R) σ k₀
  land-inr R inv bb uf = land-move′ R (inr-inv (prun R)) inv bb (λ _ _ → step-inr (BaseR.rel bb) uf)

  land-lit : ∀ {Δ} {ds′ : Defs Δ} {b} {lv : Lit b} {Es S U′} {k : Codeᴵ (Es ∣ Bt b ∷ S) U′} {r : Ret U′ T₀}
               {es : Slots Es} {os : Stk S} {v : MV One} {w : MV (Bt b)} {n n′ t σ h k₀}
           → LitOK → (R : Run ds′ (lconst lv) mone v n (gives w n′) t)
           → InvI (es ∥ v ∷ˢ os) r n h → BaseR (prim ds′ (lconst lv) ⨾ k) r (es ∥ v ∷ˢ os) n σ k₀
           → Land (StepI.i-prim {k = k} {r = r} {es = es} {os = os} R) σ k₀
  land-lit lok R = land-move (λ V _ _ → step-lit lok V) R (const-inv (prun R))

  -- ★ (plan 0.159, ana Part B, B3) a move keeps its point in a while's test when its step does (`Next.kk`)
  moved-InT : ∀ {sh U′} {c : Codeᴵ sh U′} {r : Ret U′ T₀} {m : Cfg sh} {n} {σ₁ σ₂ : VState} (e : σ₁ ≡ σ₂) (V : VRelated c r m n σ₂)
            → InT (VRelated.v-pt V) → InT (VRelated.v-pt (proj₁ (moved e V)))
  moved-InT refl V t = t

  move-test : ∀ {Δ} {ds′ : Defs Δ} {Es A B S U′} {g : LTm Δ A B} {k : Codeᴵ (Es ∣ B ∷ S) U′} {r : Ret U′ T₀}
                {es : Slots Es} {v : MV A} {w₀ w : MV B} {os : Stk S} {n n′ t σ h k₀}
            → (R : Run ds′ g mone v n (gives w n′) t) → (e : (w ≡ w₀) × (n′ ≡ n) × All Mute t)
            → (inv : InvI (es ∥ v ∷ˢ os) r n h) → (b : BaseR (prim ds′ g ⨾ k) r (es ∥ v ∷ˢ os) n σ k₀)
            → (step : InvH (es ∥ v ∷ˢ os) r n h → Inj (VRelated.v-θ (BaseR.rel b)) h
                → Σ ℕ λ N → Σ VState λ σ′ → (stepsS P N σ ≡ σ′)
                    × Σ (VRelated k r (es ∥ w₀ ∷ˢ os) n σ′) (λ W → VRelated.v-θ W ≡ VRelated.v-θ (BaseR.rel b))
                    × logOf σ′ ≡ logOf σ × FrameKeep σ σ′ × Tr N σ)
            → (∀ hi ij → InT (VRelated.v-pt (BaseR.rel b)) → InT (VRelated.v-pt (proj₁ (proj₁ (proj₂ (proj₂ (proj₂ (step hi ij))))))))
            → InT (VRelated.v-pt (BaseR.rel b)) → InT (VRelated.v-pt (BaseR.rel (Land.base′ (land-move′ R e inv b step))))
  move-test R (refl , refl , mt) inv (base V _ inj _ _) step kp t =
    moved-InT (proj₁ (proj₂ (proj₂ (step (InvI.i-h inv) (inj (InvI.i-h inv))))))
              (proj₁ (proj₁ (proj₂ (proj₂ (proj₂ (step (InvI.i-h inv) (inj (InvI.i-h inv))))))))
              (kp (InvI.i-h inv) (inj (InvI.i-h inv)) t)

  inl-test : ∀ {Δ} {ds′ : Defs Δ} {A B Es S U′} {k : Codeᴵ (Es ∣ (A ⊕t B) ∷ S) U′} {r : Ret U′ T₀}
               {es : Slots Es} {os : Stk S} {a : MV A} {n σ}
           → (V : VRelated (prim ds′ (linl {A = A} {B = B}) ⨾ k) r (es ∥ a ∷ˢ os) n σ) → (uf : PlainP (VRelated.v-pt V))
           → InT (VRelated.v-pt V) → InT (VRelated.v-pt (proj₁ (proj₁ (proj₂ (proj₂ (proj₂ (step-inl V uf)))))))
  inl-test record { v-pt = vp-low {F} ρ L@(vlow (_ ∥ₙ (_ ∷ _)) _ _ _ _ _) } uf t = subst IsT (sym (Next.kk (nextAt F L (tt , uf)))) t

  inr-test : ∀ {Δ} {ds′ : Defs Δ} {A B Es S U′} {k : Codeᴵ (Es ∣ (A ⊕t B) ∷ S) U′} {r : Ret U′ T₀}
               {es : Slots Es} {os : Stk S} {b : MV B} {n σ}
           → (V : VRelated (prim ds′ (linr {A = A} {B = B}) ⨾ k) r (es ∥ b ∷ˢ os) n σ) → (uf : PlainP (VRelated.v-pt V))
           → InT (VRelated.v-pt V) → InT (VRelated.v-pt (proj₁ (proj₁ (proj₂ (proj₂ (proj₂ (step-inr V uf)))))))
  inr-test record { v-pt = vp-low {F} ρ L@(vlow (_ ∥ₙ (_ ∷ _)) _ _ _ _ _) } uf t = subst IsT (sym (Next.kk (nextAt F L (tt , uf)))) t

  lit-test : ∀ {Δ} {ds′ : Defs Δ} {b} {lv : Lit b} {Es S U′} {k : Codeᴵ (Es ∣ Bt b ∷ S) U′} {r : Ret U′ T₀}
               {es : Slots Es} {os : Stk S} {v : MV One} {n σ}
           → (lok : LitOK) → (V : VRelated (prim ds′ (lconst lv) ⨾ k) r (es ∥ v ∷ˢ os) n σ)
           → InT (VRelated.v-pt V) → InT (VRelated.v-pt (proj₁ (proj₁ (proj₂ (proj₂ (proj₂ (step-lit lok V)))))))
  lit-test lok record { v-pt = vp-low {F} ρ L@(vlow (_ ∥ₙ (_ ∷ _)) _ _ _ _ _) } t =
    subst IsT (sym (Next.kk (nextAt F L (tt , plain-uf refl refl L)))) t

  -- the injections' and a literal's landing, in a while's test
  inl-land-test : ∀ {Δ} {ds′ : Defs Δ} {A B Es S U′} {k : Codeᴵ (Es ∣ (A ⊕t B) ∷ S) U′} {r : Ret U′ T₀}
                    {es : Slots Es} {os : Stk S} {a : MV A} {w : MV (A ⊕t B)} {n n′ t σ h k₀}
                → (R : Run ds′ (linl {A = A} {B = B}) mone a n (gives w n′) t)
                → (inv : InvI (es ∥ a ∷ˢ os) r n h) → (bb : BaseR (prim ds′ (linl {A = A} {B = B}) ⨾ k) r (es ∥ a ∷ˢ os) n σ k₀)
                → (uf : PlainP (VRelated.v-pt (BaseR.rel bb)))
                → InT (VRelated.v-pt (BaseR.rel bb)) → InT (VRelated.v-pt (BaseR.rel (Land.base′ (land-inl R inv bb uf))))
  inl-land-test R inv bb uf = move-test R (inl-inv (prun R)) inv bb (λ _ _ → step-inl (BaseR.rel bb) uf) (λ _ _ → inl-test (BaseR.rel bb) uf)

  inr-land-test : ∀ {Δ} {ds′ : Defs Δ} {A B Es S U′} {k : Codeᴵ (Es ∣ (A ⊕t B) ∷ S) U′} {r : Ret U′ T₀}
                    {es : Slots Es} {os : Stk S} {b : MV B} {w : MV (A ⊕t B)} {n n′ t σ h k₀}
                → (R : Run ds′ (linr {A = A} {B = B}) mone b n (gives w n′) t)
                → (inv : InvI (es ∥ b ∷ˢ os) r n h) → (bb : BaseR (prim ds′ (linr {A = A} {B = B}) ⨾ k) r (es ∥ b ∷ˢ os) n σ k₀)
                → (uf : PlainP (VRelated.v-pt (BaseR.rel bb)))
                → InT (VRelated.v-pt (BaseR.rel bb)) → InT (VRelated.v-pt (BaseR.rel (Land.base′ (land-inr R inv bb uf))))
  inr-land-test R inv bb uf = move-test R (inr-inv (prun R)) inv bb (λ _ _ → step-inr (BaseR.rel bb) uf) (λ _ _ → inr-test (BaseR.rel bb) uf)

  lit-land-test : ∀ {Δ} {ds′ : Defs Δ} {b} {lv : Lit b} {Es S U′} {k : Codeᴵ (Es ∣ Bt b ∷ S) U′} {r : Ret U′ T₀}
                    {es : Slots Es} {os : Stk S} {v : MV One} {w : MV (Bt b)} {n n′ t σ h k₀}
                → (lok : LitOK) → (R : Run ds′ (lconst lv) mone v n (gives w n′) t)
                → (inv : InvI (es ∥ v ∷ˢ os) r n h) → (bb : BaseR (prim ds′ (lconst lv) ⨾ k) r (es ∥ v ∷ˢ os) n σ k₀)
                → InT (VRelated.v-pt (BaseR.rel bb)) → InT (VRelated.v-pt (BaseR.rel (Land.base′ (land-lit lok R inv bb))))
  lit-land-test lok R inv bb = move-test R (const-inv (prun R)) inv bb (λ _ _ → step-lit lok (BaseR.rel bb)) (λ _ _ → lit-test lok (BaseR.rel bb))
