-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.FusedBranch — plan 0.159: the branches the emission fuses, in the relation: a tag and
-- the branch on it, one jump (D802); a comparison and the branch on it, one compare-and-branch, with or without
-- its literal (plan 0.165 C1). `VCode.Emit.Fusions` picks among them.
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
import Once.LinCore.Machine.LabelCount
import Once.LinCore.VCode.Emit.Vop
import Once.LinCore.VCode.Emit.Jump
import Once.LinCore.VCode.Emit.Joint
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

module Once.LinCore.VCode.Emit.FusedBranch (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open Once.LinCore.VCode.Emit.Placed fmt using (Suffix; here; there; BlockIn; bhere; bthere; Pos)

open import Once.LinCore.VCode.Syntax fmt using (module VFun; VFun; VIns; VCode; VBlock; module VBlock; module Step; module Machine; _⨾_; jmp; brt; ret; leave;
                                          vmov; vld; vaddr; valloc; vfree; vfreec; vlit; vtag; vcode; vnz; vz; vst; vop; vcall; vcallc)
open import Once.LinCore.VCode.Layers fmt ans bw using (vctrl; vctrls; ctrlC; Obs; locOf)
open import Once.LinCore.VCode.Emit.Lit fmt using (module Rel)
open import Once.LinCore.VCode.Emit.StepKind using (still)
open import Once.LinCore.VCode.Emit.StepSimulation fmt ans bw using (Seg; module Seg; Quiet; kindC)
open import Once.LinCore.Core.Syntax fmt using (Sig; module Sig)
open import Once.SigOp.Info using (module SigOpInfo)
import Once.LinCore.VCode.Emit.RegisterResidue
open import Once.LinCore.VCode.Emit.Assemble fmt using (gets-total; module Assemble)
open import Once.LinCore.VCode.Emit.AssembleWords fmt using (module AssembleSt; module AssembleOp)
open import Once.LinCore.VCode.Emit.AssembleCtrl fmt using (module AssembleJmp; module AssembleBrt; module AssembleRet; module AssembleCall)
open import Once.LinCore.VCode.Emit.SuspendedCallers fmt using (module Calls)
open import Once.LinCore.VCode.Emit.RegisterSigop fmt using (module RegAns)
open import Once.LinCore.VCode.Emit.AssembleTag fmt using (module AssembleTagJ)
open import Once.LinCore.VCode.Emit.CmpSeg fmt using (module CmpSegJ)
open import Once.LinCore.VCode.Emit.CmpSegLit fmt using (module CmpSegLitJ)
open import Once.LinCore.VCode.Compile.Alloc fmt using (memN)
open import Once.LinCore.VCode.Emit.AssembleCmp fmt using (module AssembleCmpJ)
open import Once.LinCore.VCode.Emit.OnceDead fmt using (self; module OnceDeadJ)
import Once.LinCore.VCode.Emit.Segment
import Once.LinCore.VCode.Emit.FusedLoadBranch
import Once.LinCore.VCode.Emit.Names

module FusedBranches {FS : FrameSemantics} (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (VP : List (VFun ℕ))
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
  open AssembleOp {FS} ldConst fr VP k ro H image using (step-vop; step-vopR; step-fused; module CVS; module CRS; module CFz; module CL; module CRX)
  open AssembleBrt {FS} ldConst fr VP k ro H image using (step-brt; step-leave; module CBK)
  open AssembleTagJ {FS} ldConst fr VP k ro H image using (step-tagJ; module CT)
  private
    module OD = OnceDeadJ {FS} ldConst fr VP k ro H image
  open CmpSegJ {FS} ldConst fr VP k ro H image using (module CmpSeg; RShape)
  open CmpSegLitJ {FS} ldConst fr VP k ro H image using (module CmpSegL)
  open AssembleCmpJ {FS} ldConst fr VP k ro H image using (CmpOut; module CmpOut; module CC)

  open Once.LinCore.VCode.Emit.Segment.Segments fmt ans bw {FS} ldConst fr VP k ro H image I
  open Once.LinCore.VCode.Emit.FusedLoadBranch.FusedLoadBranches fmt ans bw {FS} ldConst fr VP k ro H image I using (module BrArms)
  open Once.LinCore.VCode.Emit.Placed.Sizes fmt ldConst k ro using (code-buf)
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (sizeC)
  private
    ∧-l = Once.LinCore.VCode.Check.Soundness.∧-l fmt
    ∧-r = Once.LinCore.VCode.Check.Soundness.∧-r fmt

  -- ★ (D802) the tag and the branch on it, one jump: two VCode steps (K = 1), the name dead in the arm
  -- when not written (`VCode.Check.UsedOnce.dead-brt`)
  module TgAt {d t d′ l₀ a₀ l₁ a₁ frm bl e m st fs} (L : Live (vstate frm bl (vtag d t ⨾ brt d′ l₀ a₀ l₁ a₁) e m st) fs)
              (dd : (d Data.Nat.≡ᵇ d′) ≡ true) where
    σ  = vstate frm bl (vtag d t ⨾ brt d′ l₀ a₀ l₁ a₁) e m st
    P  = Live.P L
    Rn = Live.run L
    fn = FunP.fn P
    bls = VFun.blocks fn
    private
      module TA = CT.TagAt P d t d′ l₀ a₀ l₁ a₁ frm bl e m st fs Rn dd
    pos = proj₂ (Live.place L)
    tg : Once.LinCore.VCode.Check.Soundness.codeT fmt bls (brt d′ l₀ a₀ l₁ a₁) ≡ true
    tg = Once.LinCore.VCode.Check.Soundness.codeT-pos fmt fn pos (FunP.tgts P)
    tqBy : ∀ t′ → Once.LinCore.VCode.Check.Soundness.tgtOK fmt bls (CE.pickL P t′ l₀ l₁) (CE.pickL P t′ a₀ a₁) ≡ true
    tqBy zero    = Once.LinCore.VCode.Check.Soundness.∧-l fmt {Once.LinCore.VCode.Check.Soundness.tgtOK fmt bls l₀ a₀} tg
    tqBy (suc _) = Once.LinCore.VCode.Check.Soundness.∧-r fmt {Once.LinCore.VCode.Check.Soundness.tgtOK fmt bls l₀ a₀} tg
    posBr : Pos fn (brt d′ l₀ a₀ l₁ a₁)
    posBr = Once.LinCore.VCode.Emit.Placed.pos-tail fmt {ℕ} {fn} {vtag d t} {brt d′ l₀ a₀ l₁ a₁} pos
    bB : length a₀ ⊔ length a₁ ≤ FunP.B P
    bB = Data.Nat.Properties.≤-trans (code-buf fn posBr) (FunP.fnbuf P)
    lbBy : ∀ t′ → length (CE.pickL P t′ a₀ a₁) Data.Nat.≤ FunP.B P
    lbBy zero    = Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m⊔n (length a₀) (length a₁)) bB
    lbBy (suc _) = Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤n⊔m (length a₀) (length a₁)) bB
    Ar : CBK.Arm P bl TA.e′ TA.l TA.a
    Ar = armEnv L TA.e′ TA.D′ TA.dfn TA.l TA.a (tqBy t) (TA.jdBy t) (lbBy t)
    -- the name's one use the branch: dead in both arms
    posD : Pos fn (vtag d t ⨾ brt d l₀ a₀ l₁ a₁)
    posD = subst (λ z → Pos fn (vtag d t ⨾ brt z l₀ a₀ l₁ a₁)) (sym TA.dq) pos
    JL = Once.LinCore.VCode.Compile.Alloc.Walk.jlive fmt (Once.LinCore.VCode.Compile.Alloc.none fmt) (FunP.LI P) (FunP.Pm P)
    deadBy : ∀ t′ → CE.once P d ≡ true → memN d (JL (CE.pickL P t′ l₀ l₁) (CE.pickL P t′ a₀ a₁)) ≡ false
    deadBy zero    od = OD.dead-arms P od posD (self {FS} d) true
    deadBy (suc _) od = OD.dead-arms P od posD (self {FS} d) false
    dead : CE.once P d ≡ true → memN d (JL TA.l TA.a) ≡ false
    dead = deadBy t
    S = step-tagJ L dd dead Ar (posB L)
    le-h : ∀ b → 0 + ((if b then 0 else 1) + 0) ≤ 1
    le-h true  = z≤n
    le-h false = s≤s z≤n
    le1 : vctrls {FS} ldConst fr VP 2 σ ≤ 1
    le1 = subst (_≤ 1) (sym (cong₂ _+_ (ite0 (LocState.halted (Mem.loc m))) (cong (λ z → vctrl {FS} ldConst fr z + 0) TA.s₁)))
            (le-h (LocState.halted (Mem.loc TA.m′)))
    al1 : ∀ j → j < 1 → kindC (VState.code (stepsS VP (suc j) σ)) ≡ still
    al1 zero    _ = subst (λ τ → kindC (VState.code τ) ≡ still) (sym TA.s₁) refl
    al1 (suc j) (s≤s ())
    seg : ArmSeg σ fs
    seg = record { K = 1 ; M = proj₁ S ; fs′ = proj₁ (proj₂ S) ; ch = proj₁ (proj₂ (proj₂ S)) ; rel = proj₁ (proj₂ (proj₂ (proj₂ S)))
                 ; ctl = Data.Nat.Properties.≤-trans le1 (proj₁ (proj₂ (proj₂ (proj₂ (proj₂ S)))))
                 ; mv = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ S)))) ; lnd = λ ()
                 ; al = al1
                 ; qt = λ j lt → inj₁ (qt2 {σ} TA.s₁ (TA.s₂ Ar) refl j lt) }

  -- ★ (plan 0.165 C1) the comparison cased at once, one compare-and-branch, from any running state `L` of the
  -- frame: the arms, the counts and the quiet inner states over what the segment gives (`CmpOut`)
  module CmpS {frm bl c₀ e₀ m₀ st fs} (L : Live (vstate frm bl c₀ e₀ m₀ st) fs) {s as a t a′ t′ l₀ a₀ l₁ a₁ e m}
              (posS : Pos (FunP.fn (Live.P L)) (vop s as (a ∷ []) ⨾ vnz t a′ ⨾ brt t′ l₀ a₀ l₁ a₁))
              (O : CmpOut (Live.P L) (vstate frm bl (vop s as (a ∷ []) ⨾ vnz t a′ ⨾ brt t′ l₀ a₀ l₁ a₁) e m st) frm bl st fs t a′ t′ l₀ a₀ l₁ a₁
                          (CJ.Run.lab {Live.P L} (Live.run L))) where
    open CmpOut O using (e₂; m₁; m₂; D₂)
    σ   = vstate frm bl (vop s as (a ∷ []) ⨾ vnz t a′ ⨾ brt t′ l₀ a₀ l₁ a₁) e m st
    P   = Live.P L
    fn  = FunP.fn P
    posBr : Pos fn (brt t′ l₀ a₀ l₁ a₁)
    posBr = Once.LinCore.VCode.Emit.Placed.pos-tail fmt {ℕ} {fn} {vnz t a′} {brt t′ l₀ a₀ l₁ a₁}
              (Once.LinCore.VCode.Emit.Placed.pos-tail fmt {ℕ} {fn} {vop s as (a ∷ [])} {vnz t a′ ⨾ brt t′ l₀ a₀ l₁ a₁} posS)
    A₀ = BrArms.arm₀ L posBr e₂ D₂ (CmpOut.dfn O) (CmpOut.jd₀ O)
    A₁ = BrArms.arm₁ L posBr e₂ D₂ (CmpOut.dfn O) (CmpOut.jd₁ O)
    S = CmpOut.result O (brtLab L) A₀ A₁ (posB L)
    τ₁ = vstate frm bl (vnz t a′ ⨾ brt t′ l₀ a₀ l₁ a₁) (CmpOut.e₁ O) m₁ st
    τ₂ = vstate frm bl (brt t′ l₀ a₀ l₁ a₁) e₂ m₂ st
    le-h : ∀ b → (if b then 0 else 1) ≤ 1
    le-h true  = z≤n
    le-h false = s≤s z≤n
    -- the flag writes the registers alone; the SigOp nothing observed
    m₁₂ : obV τ₁ ≡ obV τ₂
    m₁₂ = sym (cong (Obs {FS} ldConst fr) (CmpOut.m₂q O))
    m₀₁ : obV σ ≡ obV τ₁
    m₀₁ = sym (cong₂ _,_ (proj₁ (CmpOut.quiet O)) (cong₂ _,_ (proj₁ (proj₂ (CmpOut.quiet O))) (proj₂ (proj₂ (CmpOut.quiet O)))))
    seg : ArmSeg σ fs
    seg = seg3 {σ} {τ₁} {τ₂} (CmpOut.s₁ O) (CmpOut.s₂ O) (CmpOut.jumpM O A₀ A₁) m₁₂
            (ite0 (LocState.halted (Mem.loc m))) (ite0 (LocState.halted (Mem.loc m₁))) (le-h (LocState.halted (Mem.loc m₂))) S refl refl refl
    -- … after a literal's step to it (K = 3)
    segL : ∀ {σ₀} → stepS VP σ₀ ≡ σ → vctrl {FS} ldConst fr σ₀ ≡ 0 → kindC (VState.code σ₀) ≡ still → ArmSeg σ₀ fs
    segL {σ₀} s₀ z₀ k = consSeg {σ₀} {σ} s₀ z₀ seg (obs3 {σ} {τ₁} {τ₂} (CmpOut.s₁ O) (CmpOut.s₂ O) (CmpOut.jumpM O A₀ A₁) m₁₂) (obs0 {σ} {τ₁} {τ₂} (CmpOut.s₁ O) (CmpOut.s₂ O) (CmpOut.jumpM O A₀ A₁) m₁₂ m₀₁) k refl

  module _ (lc : LitC) where
    -- ★ (plan 0.165 C1) the literal and the comparison cased at once it is folded into: four VCode steps (K = 3)
    cmpLSeg : ∀ {d n s as a t a′ t′ l₀ a₀ l₁ a₁ frm bl e m st fs}
              (L : Live (vstate frm bl (vlit {b = int} d (+ n) ⨾ vop s as (a ∷ []) ⨾ vnz t a′ ⨾ brt t′ l₀ a₀ l₁ a₁) e m st) fs)
            → CFu.litOk (Live.P L) d n as ≡ true
            → ∀ {o pre r x} → CFu.cmpOk (Live.P L) a t a′ t′ ≡ true → CFu.semOf (Live.P L) s ≡ just o
            → CE.opRegs (Live.P L) (CE.atH (Live.P L) d (ro-lit n)) (CE.spillRegs (Live.P L)) as ≡ just (pre , ro-reg r ∷ x ∷ [])
            → CC.Cmp (Live.P L) (vlit {b = int} d (+ n)) (vop s as (a ∷ []) ⨾ vnz t a′ ⨾ brt t′ l₀ a₀ l₁ a₁) o pre r x l₀ a₀ l₁ a₁
            → CFz.LitEx (Live.P L) e d n (vop s as (a ∷ []) ⨾ vnz t a′ ⨾ brt t′ l₀ a₀ l₁ a₁)
            → ArmSeg (vstate frm bl (vlit {b = int} d (+ n) ⨾ vop s as (a ∷ []) ⨾ vnz t a′ ⨾ brt t′ l₀ a₀ l₁ a₁) e m st) fs
    cmpLSeg {m = m} L cd oq co oe E Z =
      CmpS.segL L (CmpSegL.pos₁ I lc L cd oq co oe E Z) (CmpSegL.out I lc L cd oq co oe E Z) (CmpSegL.s₀ I lc L cd oq co oe E Z)
        (ite0 (LocState.halted (Mem.loc m))) refl
