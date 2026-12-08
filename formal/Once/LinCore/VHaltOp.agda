-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VHaltOp — plan 0.159 R2b (D738): ★ AN OP THAT HALTS.
--
-- The image's `i-opend`: an op whose block halts. Its code's first
-- instruction is the op's sigop (`opCode`, either kind); the machine runs it
-- by the world's halting contract at its history (`OpHalt`, D735) in a frame
-- covering its buffer (`FitS`, D736): one step, the machine halted, the
-- sigop's events logged (`VOpRun.halt-run`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _<_; _≤_; _⊔_)
import Data.Nat
import Data.Nat.Properties
open import Data.List using (List; []; _∷_; length; _++_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Maybe using (Maybe; just; nothing; maybe′)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit using (tt)
open import Data.Bool using (Bool; true; false; if_then_else_)
open import Function using (case_of_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Once.Arith.SigOp.Compare using (CmpAt)
open import Once.Spec.Numerics using (TargetNum)
open import Once.Type using (fits-int)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.IR.Semantics.Event using (SigOpEvent)
open import Once.LinCore.Flat using (Base; ⟦_⟧b; Lit; FTy; funit; fvoid; fw; _f*_; _f+_)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; SV-Lit; sv-nz; ending; AbstractInstr; LocState; module LocState; AllocState; module AllocState)
open import Once.CCC.Machine.Flat using (module FlatMachine)

module Once.LinCore.VHaltOp
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core fmt using (One; Defs; LTm; Sig; sdom; scod; ⌜_⌝; lop)
open import Once.LinCore.Image fmt bw
open import Once.LinCore.ImageRun fmt ans bw using (Ret; StepI)
open import Once.LinCore.Code fmt bw using (_∣_; Cfg; _∥_; Slots; Stk; _∷ˢ_)
open import Once.LinCore.Keys fmt bw
open import Once.LinCore.Values fmt bw using (MV; Id; wsz)
open import Once.LinCore.Lower fmt bw using (cmpOf; inMem; opSig)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VWords fmt ans bw using (module VRelW)
open import Once.LinCore.VCode fmt using (VFun; VCode; VIns; vop; vnz; _⨾_; module Machine; module Step)
open import Once.LinCore.VLower fmt bw
open import Once.LinCore.VLowAt fmt bw
open import Once.LinCore.StepOp fmt ans bw using (module Agree)
import Once.LinCore.VRel
import Once.LinCore.VNames
import Once.LinCore.VLoad
import Once.LinCore.VFit
import Once.LinCore.VOpRun
import Once.LinCore.VStepOp

module HO {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (P : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Once.LinCore.VRel.R fmt ans bw {FS} ds f ldConst fr wordOf
  open At U ncty using (VLow; vlow; module VLow; Next; module Next; nextAt; codeOf)
  open Lowering U ncty using (seqI; opCode)
  open Rel {FS} U wordOf using (W; VW)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; gets; Mem; module Mem; opRun)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; stepsS)
  open FlatMachine {FS} using (FlatState; module FlatState)
  open FlatState using (floc)
  open Agree {FS} U wordOf using (OpHalt)
  open Once.LinCore.VNames.N fmt ans bw {FS} ldConst using (gets-len)
  open Once.LinCore.VFit.F fmt bw {FS} ldConst fr using (FitS; f-code)
  open Once.LinCore.VOpRun.O fmt ans bw {FS} U wordOf ldConst using (halt-run; HaltOut; module HaltOut)
  open Once.LinCore.VStepOp.SO fmt ans bw {FS} ds f ldConst fr wordOf P using (op-step; vv-vw; logOf)

  -- the op's code, either kind: its sigop first
  private
    opHead : ∀ (s : Sig) ns c (mo : Maybe (CmpAt (Sig.sA s))) (cK : VCode ℕ)
           → Σ (List ℕ) λ rs → Σ (VCode ℕ) λ rest → seqI (proj₁ (opCode s ns c mo)) cK ≡ vop (opSig s mo) ns rs ⨾ rest
    opHead s ns c nothing  cK = _ , _ , refl
    opHead s ns c (just o) cK = _ , _ , refl

  -- ★ AN OP THAT HALTS: one machine step, halted, the contract's events logged
  halt-step : ∀ {Δ} {ds′ : Defs Δ} {s : Sig} {Es S U′} {k : Codeᴵ (Es ∣ ⌜ scod s ⌝ ∷ S) U′} {r : Ret U′ T₀}
                {es : Slots Es} {os : Stk S} {x : MV ⌜ sdom s ⌝} {E n σ}
            → (V : VRelated (prim ds′ (lop s) ⨾ k) r (es ∥ x ∷ˢ os) n σ) → FitS σ → FrameOK σ
            → (∀ fs → LocState.ev-log (floc fs) ≡ logOf σ → OpHalt s x E fs)
            → (LocState.halted (Mem.loc (VState.vmem (stepsS P 1 σ))) ≡ true) × (ending (Mem.loc (VState.vmem (stepsS P 1 σ))) ≡ ending (Mem.loc (VState.vmem σ))) × (logOf (stepsS P 1 σ) ≡ logOf σ ++ E)
  halt-step {ds′ = ds′} {s = s} {k = k} {r} {es} {os} {x} {E} {n} {σ}
    record { v-θ = θ ; v-pt = vp-low {F} ρ L@(vlow (en ∥ₙ (na ∷ ns₀)) (ei , ec) kk kg σL fi)
           ; v-here = (hc , hb , hf , (pe , (pv , po)) , (be , (bv , bo))) ; v-kr = kr ; v-run = ru } fit fok C =
    go (cmpOf s) refl
    where
      c   = St.fresh σL
      Nx  = nextAt F L tt
      cK  = codeOf F (Next.L′ Nx)
      e   = VState.env σ
      m   = VState.vmem σ
      ws  = proj₁ pv
      ga  = proj₁ (proj₂ pv)
      pa  = proj₂ (proj₂ pv)
      lws : length ws ≡ length na
      lws = gets-len e na ga
      frm : VState.frame σ ≡ AllocState.frame-slots (Mem.alloc m)
      frm = sym (proj₁ (proj₂ fok))
      go : (mo : Maybe (CmpAt (Sig.sA s))) → cmpOf s ≡ mo
         → (LocState.halted (Mem.loc (VState.vmem (stepsS P 1 σ))) ≡ true) × (ending (Mem.loc (VState.vmem (stepsS P 1 σ))) ≡ ending (Mem.loc (VState.vmem σ))) × (logOf (stepsS P 1 σ) ≡ logOf σ ++ E)
      go mo eq = subst (λ z → (LocState.halted (Mem.loc (VState.vmem z)) ≡ true) × (ending (Mem.loc (VState.vmem z)) ≡ ending (Mem.loc m)) × (logOf z ≡ logOf σ ++ E)) (sym EQ)
                   (HaltOut.h-hlt H , HaltOut.h-end H , HaltOut.h-log H)
        where
          OH  = opHead s na c mo cK
          rs  = proj₁ OH
          rest = proj₁ (proj₂ OH)
          cdE : VState.code σ ≡ vop (opSig s mo) na rs ⨾ rest
          cdE = trans (trans hc (Next.at Nx)) (trans (cong (λ q → seqI (proj₁ (opCode s na c q)) cK) eq) (proj₂ (proj₂ OH)))
          nd₀ : needOp (opSig s mo) (length na) (length rs) ≤ VState.frame σ
          nd₀ = Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m⊔n (needOp (opSig s mo) (length na) (length rs)) (needC rest))
                  (subst (λ cd → needC cd ≤ VState.frame σ) cdE (f-code fit))
          nd  : needOp (opSig s mo) (length ws) (length rs) ≤ AllocState.frame-slots (Mem.alloc m)
          nd  = subst (λ a → needOp (opSig s mo) a (length rs) ≤ AllocState.frame-slots (Mem.alloc m)) (sym lws)
                  (subst (needOp (opSig s mo) (length na) (length rs) ≤_) frm nd₀)
          H   : HaltOut E m (opRun (opSig s mo) ws (length rs) m)
          H   = halt-run s mo ws m (length rs) ru nd (vv-vw (sdom s) pa) (λ fs l → subst (λ q → Once.LinCore.VOpRun.O.HaltC fmt ans bw {FS} U wordOf ldConst s q x E fs) eq (C fs l))
          σ₀  = vstate (VState.frame σ) (VState.blocks σ) (vop (opSig s mo) na rs ⨾ rest) e m (VState.stack σ)
          EQ  : stepsS P 1 σ ≡ _
          EQ  = trans (cong (stepsS P 1) (cong (λ cd → record σ { code = cd }) cdE))
                      (op-step (VState.frame σ) (VState.blocks σ) rest (VState.stack σ) (opSig s mo) na rs e m ga ru)
