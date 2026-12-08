-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VStepRet — plan 0.159 R2b (D723): ★ A BLOCK'S RETURN
-- (`StepI.i-ret`) on the machine and in the base relation. At a block's
-- `end` the code is `ret` of the result's names (`VRel.retK`); the return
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
open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.List using (List; []; _∷_; _++_)
open import Data.List.Properties using (++-identityʳ)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Maybe using (Maybe; just; nothing; maybe′)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit using (⊤; tt)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Flat using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.Memory.HeapAddress using (HeapLocation)

module Once.LinCore.VStepRet
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core fmt using (One; Defs; LTm; LTy)
open import Once.LinCore.Values fmt bw using (wsz; MV; Id)
open import Once.LinCore.Image fmt bw using (Codeᴵ; end; _⊳_)
open import Once.LinCore.ImageRun fmt ans bw using (Ret; StepI; []ʳ; frm; _∷ⁱ_)
open import Once.LinCore.ImageSim fmt ans bw using (done)
open import Once.LinCore.Code fmt bw using (_∣_; Cfg; _∥_; Slots; []ᵉ; vw; ln; Stk; []ˢ; _∷ˢ_)
open import Once.LinCore.Keys fmt bw
open import Once.LinCore.HeldI fmt ans bw using (InvI; module InvI)
open import Once.LinCore.VOff fmt ans bw using (Inj)
open import Once.LinCore.VBaseR fmt ans bw using (inj-keep)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VWords fmt ans bw using (module VRelW)
open import Once.LinCore.VCode fmt using (VFun; VBlock; ret; module Machine; module Step)
open import Once.LinCore.VLower fmt bw using (Nm; Nms; _∥ₙ_; St; module St; freshV; module Lowering)
open import Once.LinCore.VLowAt fmt bw
import Once.LinCore.VRel
import Once.LinCore.VBaseR
import Once.LinCore.VNames
import Once.LinCore.VLoad
import Once.LinCore.VFrame
import Once.LinCore.VFrameKR

module SR {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (P : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Once.LinCore.VRel.R fmt ans bw {FS} ds f ldConst fr wordOf
  open At U ncty using (VLow; vlow; module VLow; codeOf)
  open Rel {FS} U wordOf using (W)
  open VRelW {FS} U wordOf using (vv-len)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; gets; sets; Mem; mem; module Mem; faultM)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; stepsS; leaveM; susp)
  open Once.LinCore.VNames.N fmt ans bw {FS} ldConst using (gets-sets-fresh; freshV-ge)
  open Once.LinCore.VNames.V fmt ans bw {FS} U wordOf ldConst using (envN-sets; stkN-sets)
  open Once.LinCore.VLoad.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (step-run)
  open Once.LinCore.VFrame.F fmt ans bw {FS} U wordOf using (Frm; Off; vv-frame)
  open Once.LinCore.VFrame.N fmt ans bw {FS} U wordOf ldConst using (OffE; OffS; envN-frame; stkN-frame)
  open Once.LinCore.VFrameKR.K fmt ans bw {FS} ds f ldConst fr wordOf using (OffR; kr-frame)
  open Once.LinCore.VBaseR.BR fmt ans bw {FS} ds f ldConst fr wordOf using (BaseR; base; module L)
  open L P using (Land; land)

  ----------------------------------------------------------------------
  -- 1. THE FRAMES: leaving keeps the heap and the blocks, brings the caller's frame back
  ----------------------------------------------------------------------

  private
    frm-leave : ∀ (H : HeapLocation → Maybe W) fl (al : AllocState {FS})
              → Frm H H al (FlatMachine.leave-frame-aux {FS} fl al) []
    frm-leave H []      al = record { h-miss = λ _ _ → refl ; a-size = λ _ → refl ; a-next = refl ; a-free = λ _ _ → refl }
    frm-leave H (_ ∷ _) al = record { h-miss = λ _ _ → refl ; a-size = λ _ → refl ; a-next = refl ; a-free = λ _ _ → refl }

    saved-leave : ∀ fl (al : AllocState {FS}) {s : Machine.Susp {FS} {ℕ} Data.Nat._≟_ ldConst fr} {ss}
                → SavedOK fl (s ∷ ss) → fl ≡ AllocState.saved-frames al
                → AllocState.frame-slots (FlatMachine.leave-frame-aux {FS} fl al) ≡ Machine.Susp.sframe s
                  × SavedOK (AllocState.saved-frames (FlatMachine.leave-frame-aux {FS} fl al)) ss
    saved-leave []            al () _
    saved-leave ((f , b) ∷ fl) al (eb , so) _ = eb , so

    -- nothing is off the empty list
    off[] : ∀ {θ A} (v : MV A) → Off θ v []
    off[] v _ _ = []

    offE[] : ∀ {θ Es} (es : Slots Es) → OffE θ [] es
    offE[] []ᵉ         = tt
    offE[] (vw v es)   = off[] v , offE[] es
    offE[] (ln v x es) = (λ _ _ → []) , offE[] es

    offS[] : ∀ {θ S} (os : Stk S) → OffS θ [] os
    offS[] []ˢ       = tt
    offS[] (v ∷ˢ os) = off[] v , offS[] os

    offR[] : ∀ {θ U′} (r : Ret U′ T₀) → OffR θ [] r
    offR[] []ʳ             = tt
    offR[] (frm {t = t} {Es = Es} k es os r) = offE[] es , offS[] os , offR[] r
    offR[] (k ∷ⁱ r)        = offR[] r

    ≡ᵇ-refl : ∀ x → (x Data.Nat.≡ᵇ x) ≡ true
    ≡ᵇ-refl zero    = refl
    ≡ᵇ-refl (suc x) = ≡ᵇ-refl x

    leaveM-ok : ∀ b m → AllocState.frame-slots (Mem.alloc m) ≡ b → leaveM b m ≡ mem (Mem.loc m) (FlatMachine.leave-frame {FS} (Mem.alloc m))
    leaveM-ok b m fs = cong (λ t → if t then mem (Mem.loc m) (FlatMachine.leave-frame {FS} (Mem.alloc m)) else faultM m)
                            (trans (cong (b Data.Nat.≡ᵇ_) fs) (≡ᵇ-refl b))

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
                                  fb≡ bl≡ refl pe po c refl be bs blw kr
                 ; v-run = ru }
          _ inj (hfk , hfr) (fsl , so)) =
    land 1 k₀ done refl
         (base (subst (VRelated k r (es ∥ b ∷ˢ os) n) (sym Eq) W′) hfk
               (λ {h′} inv′ → subst (λ θ′ → Inj θ′ h′) (sym (θ-of (sym Eq) W′))
                  (inj-keep (StepI.i-ret {k = k} {r = r} {es = es} {os = os} {e′ = e′} {b = b} {n = n})
                            (InvI.i-h inv) (tt ∷ []) (inj (InvI.i-h inv)) inv′))
               hfr
               (subst FrameOK (sym Eq) FO))
         refl (trans (cong (λ τ → LocState.ev-log (Mem.loc (VState.vmem τ))) Eq) (sym (++-identityʳ _)))
         (m≤n+m k₀ _)
    where
      σ = vstate frm₀ bl₀ cd e m sk
      rs = proj₁ (freshV (wsz B) c)
      al = Mem.alloc m
      al′ = FlatMachine.leave-frame {FS} al
      H = LocState.heapMem (Mem.loc m)
      m′ = mem (Mem.loc m) al′
      e″ = sets ec rs ws
      σ′ = vstate fb bl (codeOf _ L) e″ m′ st
      Eq : stepS P σ ≡ σ′
      Eq = trans (step-run refl ru)
                 (trans (cong (Machine.retS {FS} {ℕ} Data.Nat._≟_ ldConst fr σ (VState.stack σ)) gw)
                        (cong (λ m″ → vstate fb bl (codeOf _ L) e″ m″ st) (leaveM-ok frm₀ m fsl)))
      fm = frm-leave H (AllocState.saved-frames al) al
      ge = freshV-ge (wsz B) c
      cfg = envN-sets c rs ws en es be ge (envN-frame fm en es (offE[] es) pe)
          , ( (ws , gets-sets-fresh ec (wsz B) c ws (vv-len vv) , vv-frame fm (off[] b) vv)
            , stkN-sets c rs ws on os bs ge (stkN-frame fm on os (offS[] os) po))
      W′ : VRelated k r (es ∥ b ∷ˢ os) n σ′
      W′ = record { v-θ = θ ; v-pt = vp-low ρ L ; v-here = refl , bl≡ , fb≡ , cfg , blw
                  ; v-kr = kr-frame fm (offR[] r) kr ; v-run = ru }
      SL = saved-leave (AllocState.saved-frames al) al so refl
      FO : FrameOK σ′
      FO = proj₁ SL , proj₂ SL
      θ-of : ∀ {σ₁ σ₂ : VState} (q : σ₁ ≡ σ₂) (V : VRelated k r (es ∥ b ∷ˢ os) n σ₁)
           → VRelated.v-θ (subst (VRelated k r (es ∥ b ∷ˢ os) n) q V) ≡ VRelated.v-θ V
      θ-of refl V = refl
