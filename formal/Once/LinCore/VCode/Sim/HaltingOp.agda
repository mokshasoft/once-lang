-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.HaltingOp (was `VHaltOp`, T4b) — plan 0.159 R2b (D738): ★ AN OP THAT HALTS.
--
-- The image's `i-opend`: an op whose block halts. Its code's first
-- instruction is the op's sigop (`opCode`, either kind); the machine runs it
-- by the world's halting contract at its history (`OpHalt`, D735) in a frame
-- covering its buffer (`FitS`, D736): one step, the machine halted, the
-- sigop's events logged (`VCode.Machine.OpRun.halt-run`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _≤_)
import Data.Nat
import Data.Nat.Properties
open import Data.List.Base using (List; []; _∷_; length; _++_)
open import Data.List.Relation.Unary.All using ([]; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Data.Bool.Base using (true)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Arith.SigOp.Compare using (CmpAt)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; ending; AbstractInstr; LocState; module LocState; AllocState; module AllocState)
open import Once.CCC.Machine.Flat using (module FlatMachine)

module Once.LinCore.VCode.Sim.HaltingOp
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; Sig; sdom; scod; ⌜_⌝; lop)
open import Once.LinCore.Image.Machine fmt bw
open import Once.LinCore.Image.Run fmt ans bw using (Ret)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; _∥_; Slots; Stk; _∷ˢ_)
open import Once.LinCore.Image.Universe fmt bw
open import Once.LinCore.Core.Values fmt bw using (MV)
open import Once.LinCore.Lower fmt bw using (cmpOf; opSig)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VCode; vop; _⨾_; module Machine; module Step)
open import Once.LinCore.VCode.Compile.Lower fmt bw
open import Once.LinCore.VCode.Lowering.PointLowering fmt bw
open import Once.LinCore.Machine.OpStep fmt ans bw using (module Agree)
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Machine.FrameCoversCode
import Once.LinCore.VCode.Machine.OpRun
import Once.LinCore.VCode.Sim.Step.Op
import Once.LinCore.VCode.Machine.LoadCell

module HO {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (P : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf
  open Pk U ncty using (plain-uf)
  open At U ncty using (VLow; vlow; module VLow; Next; module Next; nextAt; codeOf)
  open Lowering U ncty using (seqI; opCode)
  open Rel {FS} U wordOf using (W; VW)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; gets; Mem; module Mem; vopRun)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; stepsS)
  open FlatMachine {FS} using (FlatState; module FlatState)
  open FlatState using (floc)
  open Agree {FS} U wordOf using (OpHalt)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (gets-len)
  open Once.LinCore.VCode.Machine.FrameCoversCode.F fmt bw {FS} ldConst fr using (FitS; module FitS; needS; needOpS; needOpS-nw)
  open FitS using (f-code)
  open Once.LinCore.VCode.Machine.OpRun.O fmt ans bw {FS} U wordOf ldConst using (halt-runV; halt-notW; HaltOut; module HaltOut)
  open Once.LinCore.VCode.Sim.Step.Op.SO fmt ans bw {FS} ds f ldConst fr wordOf P using (vv-vw; logOf)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (op-step)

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
    record { v-θ = θ ; v-pt = vp-low {F} ρ L@(vlow (en ∥ₙ (na ∷ ns₀)) (ei , ec) kk ok σL fi)
           ; v-here = (hc , hb , hf , (pe , (pv , po)) , (be , (bv , bo))) ; v-kr = kr ; v-run = ru } fit fok C =
    go (cmpOf s) refl
    where
      c   = St.fresh σL
      Nx  = nextAt F L (tt , plain-uf refl refl L)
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
          -- (route 1) a halting SigOp is no word SigOp: the code's need is its buffer
          Ch  = λ fs l → subst (λ q → Once.LinCore.VCode.Machine.OpRun.O.HaltC fmt ans bw {FS} U wordOf ldConst s q x E fs) eq (C fs l)
          nd₀ : needOp (opSig s mo) (length na) (length rs) ≤ VState.frame σ
          nd₀ = subst (_≤ VState.frame σ) (needOpS-nw (opSig s mo) (length na) (length rs) (halt-notW s mo ws m (length rs) ru (vv-vw (sdom s) pa) Ch))
                  (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m⊔n (needOpS (opSig s mo) (length na) (length rs)) (needS rest))
                    (subst (λ cd → needS cd ≤ VState.frame σ) cdE (f-code fit)))
          nd  : needOp (opSig s mo) (length ws) (length rs) ≤ AllocState.frame-slots (Mem.alloc m)
          nd  = subst (λ a → needOp (opSig s mo) a (length rs) ≤ AllocState.frame-slots (Mem.alloc m)) (sym lws)
                  (subst (needOp (opSig s mo) (length na) (length rs) ≤_) frm nd₀)
          H   : HaltOut E m (vopRun (opSig s mo) ws (length rs) m)
          H   = halt-runV s mo ws m (length rs) ru nd (vv-vw (sdom s) pa) (λ fs l → subst (λ q → Once.LinCore.VCode.Machine.OpRun.O.HaltC fmt ans bw {FS} U wordOf ldConst s q x E fs) eq (C fs l))
          σ₀  = vstate (VState.frame σ) (VState.blocks σ) (vop (opSig s mo) na rs ⨾ rest) e m (VState.stack σ)
          EQ  : stepsS P 1 σ ≡ _
          EQ  = trans (cong (stepsS P 1) (cong (λ cd → record σ { code = cd }) cdE))
                      (op-step (VState.frame σ) (VState.blocks σ) rest (VState.stack σ) (opSig s mo) na rs e m ga ru)
