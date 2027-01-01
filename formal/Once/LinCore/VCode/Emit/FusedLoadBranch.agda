-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.FusedLoadBranch — plan 0.159: a load and the branch on its word, emitted as one branch
-- on the word in memory, in the relation (`VCode.Emit.AssembleLoadBranch`'s step as a segment), and a branch's arms
-- from any running state of its function (`BrArms`, `VCode.Emit.FusedBranch`'s too).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

import Once.Spec.Name
open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _<_; z≤n; s≤s; _<ᵇ_; _⊔_; _∸_)
import Data.Bool
import Once.LinCore.VCode.Compile.Emit
import Once.LinCore.VCode.Compile.Alloc
import Once.LinCore.VCode.Compile.Check
import Once.LinCore.VCode.Emit.Placed
import Once.LinCore.VCode.Check.Soundness
open import Data.Bool using (Bool; true; false; if_then_else_; _∧_)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
import Data.Empty
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Relation.Nullary.Negation.Core using (¬_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.IR.Semantics.Event using (SigOpEvent)
open import Once.LinCore.Core.FlatTypes using (Base; Lit; int; float)
open import Data.Integer using (+_; -[1+_])
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Locations using (AtDynamic)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open import Once.Adequacy.FlatEvents using (module FlatEventTrace)
open import Once.CCC.Label using (EntryId; e-fn; e-thunk)
open import Data.List.Relation.Unary.All using ([]; _∷_)
open import Once.Memory.HeapAddress using (offsetHL)
import Data.Nat
import Data.Nat.Properties

module Once.LinCore.VCode.Emit.FusedLoadBranch (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open Once.LinCore.VCode.Emit.Placed fmt using (Suffix; here; there; BlockIn; bhere; bthere; Pos)

open import Once.LinCore.VCode.Syntax fmt using (module VFun; VFun; VIns; VCode; VBlock; module VBlock; module Step; module Machine; _⨾_; jmp; brt; ret; leave;
                                          vmov; vld; vaddr; valloc; vfree; vfreec; vlit; vtag; vcode; vnz; vz; vst; vop; vcall; vcallc)
open import Once.LinCore.VCode.Layers fmt ans bw using (vctrl; vctrls; ctrlC; Obs; locOf)
open import Once.LinCore.VCode.Emit.Lit fmt using (module Rel)
open import Once.LinCore.VCode.Emit.StepSimulation fmt ans bw using (Seg; module Seg; Quiet; kindC)
open import Once.LinCore.VCode.Emit.StepKind using (still)
open import Once.LinCore.Core.Syntax fmt using (Sig; module Sig)
open import Once.SigOp.Info using (module SigOpInfo)
import Once.LinCore.VCode.Emit.RegisterResidue
open import Once.LinCore.VCode.Emit.Assemble fmt using (gets-total; module Assemble)
open import Once.LinCore.VCode.Emit.AssembleWords fmt using (module AssembleSt; module AssembleOp)
open import Once.LinCore.VCode.Emit.AssembleCtrl fmt using (module AssembleJmp; module AssembleBrt; module AssembleRet; module AssembleCall)
open import Once.LinCore.VCode.Emit.SuspendedCallers fmt using (module Calls)
open import Once.LinCore.VCode.Compile.Alloc fmt using (memN)
open import Once.LinCore.VCode.Emit.OnceDead fmt using (self; module OnceDeadJ)
open import Once.LinCore.VCode.Emit.AssembleLoadBranch fmt using (module AssembleLdBrJ)
import Once.LinCore.VCode.Emit.Segment
import Once.LinCore.VCode.Emit.Names

module FusedLoadBranches {FS : FrameSemantics} (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (VP : List (VFun ℕ))
             (k : ℕ) (ro : RegOps) (H : Once.Spec.Name.CanonicalName → ℕ) (image : AbstractTrace)
             -- (D656) the instantiation: what the emission inlines and where it reads, the arch computes and reads
             (I : Once.LinCore.VCode.Emit.RegisterResidue.Inst fmt {FS} ro) where
  open FlatMachine {FS} using (FlatState; module FlatState)
  open FlatStepsAPI {FS} using (FlatSteps; [])
  open FlatEventTrace {FS} using (chain-ctrls)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; module Mem; Env; gets; kind)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; stepsS; blockAt; Susp; module Susp)
  open Calls {FS} ldConst fr VP k ro H image using (FunP; module FunP; module Top; chain-inv)
  open Rel {FS} ldConst using (module MemRel)
  open Assemble {FS} ldConst fr VP k ro H image
  open AssembleBrt {FS} ldConst fr VP k ro H image using (step-brt; step-leave; module CBK)
  open AssembleLdBrJ {FS} ldConst fr VP k ro H image using (step-ldBr; module CLB)
  private
    module OD = OnceDeadJ {FS} ldConst fr VP k ro H image

  open Once.LinCore.VCode.Emit.Segment.Segments fmt ans bw {FS} ldConst fr VP k ro H image I
  open Once.LinCore.VCode.Emit.Placed.Sizes fmt ldConst k ro using (code-buf)
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (sizeC)
  private
    ∧-l = Once.LinCore.VCode.Check.Soundness.∧-l fmt
    ∧-r = Once.LinCore.VCode.Check.Soundness.∧-r fmt

  -- ★ a branch's arms, under any environment whose names `D` are defined, from any running state of its function
  module BrArms {frm bl c₀ e₀ m₀ st fs} (L : Live (vstate frm bl c₀ e₀ m₀ st) fs) {t l₀ a₀ l₁ a₁}
                (pos : Pos (FunP.fn (Live.P L)) (brt t l₀ a₀ l₁ a₁)) where
    P   = Live.P L
    bls = VFun.blocks (FunP.fn P)
    JD  = Once.LinCore.VCode.Compile.Check.Defd.jumpD fmt (FunP.LI P) (FunP.Pm P)
    tg : Once.LinCore.VCode.Check.Soundness.codeT fmt bls (brt t l₀ a₀ l₁ a₁) ≡ true
    tg = Once.LinCore.VCode.Check.Soundness.codeT-pos fmt (FunP.fn P) pos (FunP.tgts P)
    bB : length a₀ ⊔ length a₁ ≤ FunP.B P
    bB = Data.Nat.Properties.≤-trans (code-buf (FunP.fn P) pos) (FunP.fnbuf P)
    arm₀ : ∀ e D → CJ.Defined P e D → JD D l₀ a₀ ≡ true → CBK.Arm P bl e l₀ a₀
    arm₀ e D df jd = armEnv L e D df l₀ a₀ (∧-l {Once.LinCore.VCode.Check.Soundness.tgtOK fmt bls l₀ a₀} tg) jd
                       (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m⊔n (length a₀) (length a₁)) bB)
    arm₁ : ∀ e D → CJ.Defined P e D → JD D l₁ a₁ ≡ true → CBK.Arm P bl e l₁ a₁
    arm₁ e D df jd = armEnv L e D df l₁ a₁ (∧-r {Once.LinCore.VCode.Check.Soundness.tgtOK fmt bls l₀ a₀} tg) jd
                       (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤n⊔m (length a₀) (length a₁)) bB)

  -- ★ (plan 0.159) the load and the branch on its word, as one branch: two VCode steps (K = 1). The load shows
  -- nothing new, or (no word there) is the stop already
  module LdBr {h p j t l₀ a₀ l₁ a₁ frm bl e m st fs} (L : Live (vstate frm bl (vld h p j ⨾ brt t l₀ a₀ l₁ a₁) e m st) fs)
              (ok : CFu.memOk (Live.P L) h t p ≡ true) (E : CLB.MemBr (Live.P L) h p j t l₀ a₀ l₁ a₁) where
    P   = Live.P L
    Rn  = Live.run L
    pos = proj₂ (Live.place L)
    ep  = def-use P (vld h p j) Rn p (self {FS} p)
    posH : Pos (FunP.fn P) (vld h p j ⨾ brt h l₀ a₀ l₁ a₁)
    posH = subst (λ z → Pos (FunP.fn P) (vld h p j ⨾ brt z l₀ a₀ l₁ a₁)) (sym (Once.LinCore.VCode.Emit.Names.≡ᵇ⇒≡′ fmt (∧-l {h Data.Nat.≡ᵇ t} ok))) pos
    dead = OD.dead-arms P {h} (∧-l {CE.once P h} (∧-r {h Data.Nat.≡ᵇ t} ok)) posH (self {FS} h)
    private
      module LB = CLB.LdBrAt P h p j t l₀ a₀ l₁ a₁ frm bl e m st fs Rn (proj₂ ep) ok E dead
    posBr = Once.LinCore.VCode.Emit.Placed.pos-tail fmt {ℕ} {FunP.fn P} {vld h p j} {brt t l₀ a₀ l₁ a₁} pos
    S = step-ldBr L (proj₂ ep) ok E dead (brtLab L) (BrArms.arm₀ L posBr (LB.e₂ LB.mw) LB.D₂ (LB.dfn LB.mw) LB.jd₀)
                                                    (BrArms.arm₁ L posBr (LB.e₂ LB.mw) LB.D₂ (LB.dfn LB.mw) LB.jd₁) (posB L)
    σ = vstate frm bl (vld h p j ⨾ brt t l₀ a₀ l₁ a₁) e m st
    z₀ : vctrl {FS} ldConst fr σ ≡ 0
    z₀ = ite0 (LocState.halted (Mem.loc m))
    le-h : ∀ b → 0 + ((if b then 0 else 1) + 0) ≤ 1
    le-h true  = z≤n
    le-h false = s≤s z≤n
    le1 : vctrls {FS} ldConst fr VP 2 σ ≤ 1
    le1 = subst (_≤ 1) (sym (cong₂ _+_ z₀ (cong (λ z → vctrl {FS} ldConst fr z + 0) LB.s₁))) (le-h (LocState.halted (Mem.loc (LB.V LB.mw))))
    seg : ArmSeg σ fs
    seg = record { K = 1 ; M = proj₁ S ; fs′ = proj₁ (proj₂ S) ; ch = proj₁ (proj₂ (proj₂ S)) ; rel = proj₁ (proj₂ (proj₂ (proj₂ S)))
                 ; ctl = Data.Nat.Properties.≤-trans le1 (proj₁ (proj₂ (proj₂ (proj₂ (proj₂ S)))))
                 ; mv = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ S)))) ; lnd = λ ()
                 ; al = λ j′ → al1 j′ LB.mw LB.s₁
                 ; qt = λ j′ → q j′ LB.mw LB.s₁ }
      where
        al1 : ∀ j′ y → stepS VP σ ≡ LB.S₁ y → j′ < 1 → kindC (VState.code (stepsS VP (suc j′) σ)) ≡ still
        al1 zero    (just w) s₁ _ = subst (λ τ → kindC (VState.code τ) ≡ still) (sym s₁) refl
        al1 zero    nothing  s₁ _ = subst (λ τ → kindC (VState.code τ) ≡ still) (sym s₁) refl
        al1 (suc _) _        _  (s≤s ())
        q : ∀ j′ y → stepS VP σ ≡ LB.S₁ y → j′ < 1 → Quiet {FS} ldConst fr VP 1 σ j′
        q zero    (just w) s₁ _ = inj₂ (sym (cong obV s₁) , trans (cong (_+ 0) z₀) refl)
        q zero    nothing  s₁ _ = inj₁ (cong obV (trans s₁ (sym (cong (stepS VP) s₁))))
        q (suc _) y s₁ (s≤s ())

