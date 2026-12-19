-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Step.BlockReturn (was `VStepRet`, T4b) — plan 0.159 R2b (D723): ★ A BLOCK'S RETURN
-- (`StepI.i-ret`) on the machine and in the base relation. At a block's
-- `end` the code is `ret` of the result's names (`VCode.Sim.Relation.retK`); the return
-- stack's frame is a suspended caller (`kr-call`). One step: the frame's
-- gate passes (`BaseR.fok`: the reservation in force is this function's),
-- the caller's frame comes back (its saved slots its suspension's, D722),
-- the result's words bound at the caller's fresh names (below which every
-- other name of the caller lies, D723), the heap untouched (`Frm` over
-- nothing freed: the caller's values keep their words relation).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _≤_)
import Data.Nat
open import Data.Nat.Properties using (m≤n+m)
open import Data.Bool using (true; false; if_then_else_)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Properties using (++-identityʳ)
open import Data.List.Relation.Unary.All using ([]; _∷_)
open import Data.Maybe.Base using (Maybe; just)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.SavedFrames using (savedOf)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.Memory.HeapAddress using (HeapLocation)

module Once.LinCore.VCode.Sim.Step.BlockReturn
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm)
open import Once.LinCore.Core.Values fmt bw using (wsz; MV)
open import Once.LinCore.Image.Machine fmt bw using (Codeᴵ; end; _⊳_)
open import Once.LinCore.Image.Run fmt ans bw using (Ret; StepI; frm)
open import Once.LinCore.Image.Simulation fmt ans bw using (done)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; _∥_; Slots; Stk; []ˢ; _∷ˢ_)
open import Once.LinCore.Image.Universe fmt bw
open import Once.LinCore.Image.HoldsImage fmt ans bw using (InvI; module InvI)
open import Once.LinCore.VCode.Sim.TopOperandOwned fmt ans bw using (Inj)
open import Once.LinCore.VCode.Sim.Base.Relation fmt ans bw using (inj-keep)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW)
open import Once.LinCore.VCode.Syntax fmt using (VFun; jmp; module Machine; module Step)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (_∥ₙ_; freshV; module St)
open import Once.LinCore.VCode.Lowering.BlocksGrow fmt bw using (bAt)
open import Once.LinCore.VCode.Lowering.PointLowering fmt bw
import Once.LinCore.VCode.Machine.Leave
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Base.Relation
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Sim.Step.Case
import Once.LinCore.VCode.Sim.Step.LoopEntry
import Once.LinCore.VCode.Sim.FreeKeepsWords
import Once.LinCore.VCode.Sim.FreeKeepsReturnStack
import Once.LinCore.VCode.Trace.Residue

module SR {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (P : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf
  open At U ncty using (VLow; vlow; module VLow; codeOf)
  open Rel {FS} U wordOf using (W)
  open VRelW {FS} U wordOf using (vv-len)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; gets; sets; Mem; mem; module Mem; faultM)
  open Once.LinCore.VCode.Machine.Leave fmt {FS} ldConst fr using (leaveM-ok)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; stepsS; leaveM; susp)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (gets-sets-fresh; freshV-ge)
  open Once.LinCore.VCode.Sim.Names.V fmt ans bw {FS} U wordOf ldConst using (envN-sets; stkN-sets)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (step-run)
  open Once.LinCore.VCode.Sim.FreeKeepsWords.F fmt ans bw {FS} U wordOf using (Frm; Off; vv-frame)
  open Once.LinCore.VCode.Sim.FreeKeepsWords.N fmt ans bw {FS} U wordOf ldConst using (OffE; OffS; envN-frame; stkN-frame)
  open Once.LinCore.VCode.Sim.FreeKeepsReturnStack.K fmt ans bw {FS} ds f ldConst fr wordOf using (OffR; kr-frame; off[]; offE[]; offS[]; offR[])
  open Once.LinCore.VCode.Sim.Base.Relation.BR fmt ans bw {FS} ds f ldConst fr wordOf using (BaseR; base; module L)
  open L P using (Land; land)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (tr-1; tr-step; Tr)
  open Once.LinCore.VCode.Sim.Step.Case.SC fmt ans bw {FS} ds f ldConst fr wordOf P using (bAt-blockAt)
  open Once.LinCore.VCode.Sim.Step.LoopEntry.SL fmt ans bw {FS} ds f ldConst fr wordOf P using (jmp-at; jump-at)

  ----------------------------------------------------------------------
  -- 1. THE FRAMES: leaving keeps the heap and the blocks, brings the caller's frame back
  ----------------------------------------------------------------------

  private
    frm-leave : ∀ (H : HeapLocation → Maybe W) fl (al : AllocState {FS})
              → Frm H H al (FlatMachine.leave-frame-aux {FS} fl al) []
    frm-leave H []      al = record { h-miss = λ _ _ → refl ; a-size = λ _ → refl ; a-next = refl ; a-free = λ _ _ → refl }
    frm-leave H (_ ∷ _) al = record { h-miss = λ _ _ → refl ; a-size = λ _ → refl ; a-next = refl ; a-free = λ _ _ → refl }

    saved-leave : ∀ fl ms (al : AllocState {FS}) {s : Machine.Susp {FS} {ℕ} Data.Nat._≟_ ldConst fr} {ss}
                → SavedOK (fl , ms) (s ∷ ss) → ms ≡ AllocState.marks al
                → FlatMachine.by-call {FS} ms ≡ true
                  × AllocState.frame-slots (FlatMachine.leave-frame-aux {FS} fl al) ≡ Machine.Susp.sframe s
                  × SavedOK (savedOf (FlatMachine.leave-frame-aux {FS} fl al)) ss
    saved-leave []             ms           al () _
    saved-leave (_ ∷ _)        []           al () _
    saved-leave (_ ∷ _)        (false ∷ _)  al () _
    saved-leave ((f , b) ∷ fl) (true ∷ ms)  al {ss = ss} (eb , so) e =
      refl , eb , subst (λ z → SavedOK (fl , FlatMachine.under {FS} z) ss) e so

  ----------------------------------------------------------------------
  -- 2. ★ step₀'s case: the return
  ----------------------------------------------------------------------

  land-ret : ∀ {t Es B S U′} {k : Codeᴵ (t ⊳ Es ∣ B ∷ S) U′} {r : Ret U′ T₀} {es : Slots (t ⊳ Es)} {os : Stk S}
               {e′ : Slots (t ⊳ [])} {b : MV B} {n σ h k₀}
           → InvI (e′ ∥ b ∷ˢ []ˢ) (frm {t = t} {Es = Es} k es os r) n h → BaseR end (frm {t = t} {Es = Es} k es os r) (e′ ∥ b ∷ˢ []ˢ) n σ k₀
           → Land (StepI.i-ret {k = k} {r = r} {es = es} {os = os} {e′ = e′} {b = b} {n = n}) σ k₀
  land-ret {t} {Es} {B} {S} {U′} {k} {r} {es} {os} {e′} {b} {n} {vstate frm₀ bl₀ cd e m sk} {k₀ = k₀} inv
    (base record { v-θ = θ ; v-pt = vp-low ρ₁ (vlow (en₁ ∥ₙ (a₁ ∷ [])) ev₁ k₁ kg₁ σ₁ fi₁)
                 ; v-here = (refl , hb , hf , (pe₁ , ((ws , gw , vv) , tt)) , _)
                 ; v-kr = kr-call {fb = fb} {bl = bl} {e = ec} {st = st} ρ L@(vlow (en ∥ₙ (.(proj₁ (freshV (wsz B) c)) ∷ on)) ev kk kg σL fi)
                                  fb≡ bl≡ (rsm-at refl) pe po c refl be bs blw kr
                 ; v-run = ru }
          _ inj (hfk , hfr) (nx , fsl , so)) =
    land 1 k₀ done refl
         (base (subst (VRelated k r (es ∥ b ∷ˢ os) n) (sym Eq) W′) hfk
               (λ {h′} inv′ → subst (λ θ′ → Inj θ′ h′) (sym (θ-of (sym Eq) W′))
                  (inj-keep (StepI.i-ret {k = k} {r = r} {es = es} {os = os} {e′ = e′} {b = b} {n = n})
                            (InvI.i-h inv) (tt ∷ []) (inj (InvI.i-h inv)) inv′))
               hfr
               (subst FrameOK (sym Eq) FO))
         refl (trans (cong (λ τ → LocState.ev-log (Mem.loc (VState.vmem τ))) Eq) (sym (++-identityʳ _)))
         (m≤n+m k₀ _) (tr-1 (λ _ → tt))
    where
      σ = vstate frm₀ bl₀ cd e m sk
      rs = proj₁ (freshV (wsz B) c)
      al = Mem.alloc m
      al′ = FlatMachine.leave-frame {FS} al
      H = LocState.heapMem (Mem.loc m)
      m′ = mem (Mem.loc m) al′
      SL = saved-leave (AllocState.saved-frames al) (AllocState.marks al) al so refl
      e″ = sets ec rs ws
      σ′ = vstate fb bl (codeOf _ L) e″ m′ st
      Eq : stepS P σ ≡ σ′
      Eq = trans (step-run refl ru)
                 (trans (cong (Machine.retS {FS} {ℕ} Data.Nat._≟_ ldConst fr σ (VState.stack σ)) gw)
                        (cong (λ m″ → vstate fb bl (codeOf _ L) e″ m″ st) (leaveM-ok frm₀ m (proj₁ SL) fsl)))
      fm = frm-leave H (AllocState.saved-frames al) al
      ge = freshV-ge (wsz B) c
      cfg = envN-sets c rs ws en es be ge (envN-frame fm en es (offE[] es) pe)
          , ( (ws , gets-sets-fresh ec (wsz B) c ws (vv-len vv) , vv-frame fm (off[] b) vv)
            , stkN-sets c rs ws on os bs ge (stkN-frame fm on os (offS[] os) po))
      W′ : VRelated k r (es ∥ b ∷ˢ os) n σ′
      W′ = record { v-θ = θ ; v-pt = vp-low ρ L ; v-here = refl , bl≡ , fb≡ , cfg , blw
                  ; v-kr = kr-frame fm (offR[] r) kr ; v-run = ru }
      FO : FrameOK σ′
      FO = ( subst (1 ≤_) (sym (Frm.a-next fm)) (proj₁ nx)
           , λ x le → trans (Frm.a-free fm x []) (proj₂ nx x (subst (_≤ x) (Frm.a-next fm) le)) )
         , proj₂ SL
      θ-of : ∀ {σ₁ σ₂ : VState} (q : σ₁ ≡ σ₂) (V : VRelated k r (es ∥ b ∷ˢ os) n σ₁)
           → VRelated.v-θ (subst (VRelated k r (es ∥ b ∷ˢ os) n) q V) ≡ VRelated.v-θ V
      θ-of refl V = refl
  -- ★ (plan 0.159 tree T4) a null-tested call's cell side: the return, then the jump to the join, whose block holds
  -- the caller's next point over its top names (`Rsm.rsm-jmp`)
  land-ret {t} {Es} {B} {S} {U′} {k} {r} {es} {os} {e′} {b} {n} {vstate frm₀ bl₀ cd e m sk} {k₀ = k₀} inv
    (base record { v-θ = θ ; v-pt = vp-low ρ₁ (vlow (en₁ ∥ₙ (a₁ ∷ [])) ev₁ k₁ kg₁ σ₁ fi₁)
                 ; v-here = (refl , hb , hf , (pe₁ , ((ws , gw , vv) , tt)) , _)
                 ; v-kr = kr-call {fb = fb} {bl = bl} {e = ec} {st = st} ρ L@(vlow (en ∥ₙ (.(proj₁ (freshV (wsz B) c′)) ∷ on)) ev kk kg σL fi)
                                  fb≡ bl≡ (rsm-jmp J c′ bJ refl be′ bs′) pe po c refl be bs blw kr
                 ; v-run = ru }
          _ inj (hfk , hfr) (nx , fsl , so)) =
    land 2 k₀ done refl
         (base (subst (VRelated k r (es ∥ b ∷ˢ os) n) (sym Eq) W′) hfk
               (λ {h′} inv′ → subst (λ θ′ → Inj θ′ h′) (sym (θ-of (sym Eq) W′))
                  (inj-keep (StepI.i-ret {k = k} {r = r} {es = es} {os = os} {e′ = e′} {b = b} {n = n})
                            (InvI.i-h inv) (tt ∷ []) (inj (InvI.i-h inv)) inv′))
               hfr
               (subst FrameOK (sym Eq) FO))
         refl (trans (cong (λ τ → LocState.ev-log (Mem.loc (VState.vmem τ))) Eq) (sym (++-identityʳ _)))
         (m≤n+m k₀ _) TR
    where
      σ = vstate frm₀ bl₀ cd e m sk
      rs = proj₁ (freshV (wsz B) c)
      js = proj₁ (freshV (wsz B) c′)
      al = Mem.alloc m
      al′ = FlatMachine.leave-frame {FS} al
      H = LocState.heapMem (Mem.loc m)
      m′ = mem (Mem.loc m) al′
      SL = saved-leave (AllocState.saved-frames al) (AllocState.marks al) al so refl
      e″ = sets ec rs ws
      e‴ = sets e″ js ws
      σJ = vstate fb bl (jmp J rs) e″ m′ st
      σ′ = vstate fb bl (codeOf _ L) e‴ m′ st
      -- the return: the caller back at its jump
      Eq₁ : stepS P σ ≡ σJ
      Eq₁ = trans (step-run refl ru)
                  (trans (cong (Machine.retS {FS} {ℕ} Data.Nat._≟_ ldConst fr σ (VState.stack σ)) gw)
                         (cong (λ m″ → vstate fb bl (jmp J rs) e″ m″ st) (leaveM-ok frm₀ m (proj₁ SL) fsl)))
      grs : gets e″ rs ≡ just ws
      grs = gets-sets-fresh ec (wsz B) c ws (vv-len vv)
      -- the jump: the join's block, its parameters the results
      Eq₂ : stepS P σJ ≡ σ′
      Eq₂ = trans (jmp-at σJ refl ru)
                  (jump-at σJ J rs (trans (sym (bAt-blockAt bl J)) (subst (λ bs → bAt bs J ≡ _) (sym bl≡) bJ)) grs)
      Eq : stepsS P 2 σ ≡ σ′
      Eq = trans (cong (stepsS P 1) Eq₁) (cong (stepsS P 0) Eq₂)
      TR : Tr 2 σ
      TR = tr-step (λ _ → tt) (subst (Tr 1) (sym Eq₁) (tr-1 (λ _ → tt)))
      fm = frm-leave H (AllocState.saved-frames al) al
      ge = freshV-ge (wsz B) c
      ge′ = freshV-ge (wsz B) c′
      cfg = envN-sets c′ js ws en es be′ ge′ (envN-sets c rs ws en es be ge (envN-frame fm en es (offE[] es) pe))
          , ( (ws , gets-sets-fresh e″ (wsz B) c′ ws (vv-len vv) , vv-frame fm (off[] b) vv)
            , stkN-sets c′ js ws on os bs′ ge′ (stkN-sets c rs ws on os bs ge (stkN-frame fm on os (offS[] os) po)))
      W′ : VRelated k r (es ∥ b ∷ˢ os) n σ′
      W′ = record { v-θ = θ ; v-pt = vp-low ρ L ; v-here = refl , bl≡ , fb≡ , cfg , blw
                  ; v-kr = kr-frame fm (offR[] r) kr ; v-run = ru }
      FO : FrameOK σ′
      FO = ( subst (1 ≤_) (sym (Frm.a-next fm)) (proj₁ nx)
           , λ x le → trans (Frm.a-free fm x []) (proj₂ nx x (subst (_≤ x) (Frm.a-next fm) le)) )
         , proj₂ SL
      θ-of : ∀ {σ₁ σ₂ : VState} (q : σ₁ ≡ σ₂) (V : VRelated k r (es ∥ b ∷ˢ os) n σ₁)
           → VRelated.v-θ (subst (VRelated k r (es ∥ b ∷ˢ os) n) q V) ≡ VRelated.v-θ V
      θ-of refl V = refl
