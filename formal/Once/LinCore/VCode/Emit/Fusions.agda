-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.Fusions — plan 0.159: ★ WHAT THE EMISSION FUSES, in the relation. An instruction whose
-- code is not its own (`Joint.Fusion.seqI` false) starts a segment of several VCode steps against one flat
-- stretch: a load, or a literal, and the register SigOp reading it (D652); a tag and the branch on it (D802);
-- a comparison and the branch on it, with or without its literal (plan 0.165 C1). `unseq` takes the emission's
-- decision apart and gives the segment; the straight pairs are here, the branches `VCode.Emit.FusedBranch`'s.
-- Apart from `VCode.Emit.Step` (one VCode step per instruction, and the simulation) for the module cap.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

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

module Once.LinCore.VCode.Emit.Fusions (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open Once.LinCore.VCode.Emit.Placed fmt using (Suffix; here; there; BlockIn; bhere; bthere; Pos)

open import Once.LinCore.VCode.Syntax fmt using (module VFun; VFun; VIns; VCode; VBlock; module VBlock; module Step; module Machine; _⨾_; jmp; brt; ret; leave;
                                          vmov; vld; vaddr; valloc; vfree; vfreec; vlit; vtag; vcode; vnz; vz; vst; vop; vcall; vcallc)
open import Once.LinCore.VCode.Layers fmt ans bw using (vctrl; vctrls; ctrlC; Obs; locOf)
open import Once.LinCore.VCode.Emit.Lit fmt using (module Rel)
open import Once.LinCore.VCode.Emit.StepSimulation fmt ans bw using (StepSim; one; Seg; module Seg)
open import Once.LinCore.Core.Syntax fmt using (Sig; module Sig)
open import Once.SigOp.Info using (module SigOpInfo)
import Once.LinCore.VCode.Emit.RegisterResidue
open import Once.LinCore.VCode.Emit.Assemble fmt using (gets-total; module Assemble; module AssembleSt; module AssembleOp)
open import Once.LinCore.VCode.Emit.AssembleCtrl fmt using (module AssembleJmp; module AssembleBrt; module AssembleRet; module AssembleCall)
open import Once.LinCore.VCode.Emit.SuspendedCallers fmt using (module Calls)
open import Once.LinCore.VCode.Emit.RegisterSigop fmt using (module RegAns)
open import Once.LinCore.VCode.Emit.AssembleLit fmt using (module AssembleLitJ)
open import Once.LinCore.VCode.Emit.LitSeg fmt using (module LitSegJ)
open import Once.LinCore.VCode.Compile.Alloc fmt using (memN)
import Once.LinCore.VCode.Check.UsedOnce
import Once.LinCore.VCode.Emit.Segment
import Once.LinCore.VCode.Emit.FusedBranch
import Once.LinCore.VCode.Emit.Names

module Fused {FS : FrameSemantics} (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (VP : List (VFun ℕ))
             (k : ℕ) (ro : RegOps) (image : AbstractTrace)
             -- (D656) the instantiation: what the emission inlines and where it reads, the arch computes and reads
             (I : Once.LinCore.VCode.Emit.RegisterResidue.Inst fmt {FS} ro) where
  open FlatMachine {FS} using (FlatState; module FlatState)
  open FlatStepsAPI {FS} using (FlatSteps; [])
  open FlatEventTrace {FS} using (chain-ctrls)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; module Mem; Env; gets; kind)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; stepsS; blockAt; Susp; module Susp)
  open Calls {FS} ldConst fr VP k ro image using (FunP; module FunP; module Top; chain-inv)
  open Rel {FS} ldConst using (module MemRel)
  open Assemble {FS} ldConst fr VP k ro image
  open AssembleOp {FS} ldConst fr VP k ro image using (step-vop; step-vopR; step-fused; regX; module CVS; module CRS; module CFz; module CL; module CRX)
  open AssembleLitJ {FS} ldConst fr VP k ro image using (module LitStep)
  private
    module LG = LitSegJ {FS} ldConst fr VP k ro image

  open Once.LinCore.VCode.Emit.Segment.Segments fmt ans bw {FS} ldConst fr VP k ro image I
  open Once.LinCore.VCode.Emit.Placed.Sizes fmt ldConst k ro using (code-buf)
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (sizeC)
  private
    ∧-l = Once.LinCore.VCode.Check.Soundness.∧-l fmt
    ∧-r = Once.LinCore.VCode.Check.Soundness.∧-r fmt
  open Once.LinCore.VCode.Emit.FusedBranch.FusedBranches fmt ans bw {FS} ldConst fr VP k ro image I using (tagSeg; cmpOf; cmpLSeg)

  module _ (lc : LitC) where
    private
      -- the fused SigOp's operands: `h` the word in memory
      ldRegs : (P : FunP) → ℕ → ℕ → ℕ → Sig → List ℕ → Maybe (AbstractTrace × List ROpnd)
      ldRegs P h p j s as = CE.opRegs P (CE.atH P h (ro-at (CE.gp P p) j)) (CE.spillFor P s (CE.litsM P (CE.atH P h (ro-at (CE.gp P p) j)) as)) as

      -- ★ (D652) the fused pair's segment: two VCode steps (K = 1) over one flat stretch; the loaded state's
      -- observation the SigOp's (the residue keeps it)
      fzSeg : ∀ {h p j s as r c′ c₀ ars frm bl e m st fs} (L : Live (vstate frm bl (vld h p j ⨾ vop s as (r ∷ []) ⨾ c′) e m st) fs)
            → CE.fuse? (Live.P L) h p s as ≡ true
            → ldRegs (Live.P L) h p j s as ≡ just (c₀ , ars)
            → CFu.fusedAt (Live.P L) h p j (vop s as (r ∷ []) ⨾ c′) ≡ true
            → CFz.FzEx (Live.P L) e m h p j (vop s as (r ∷ []) ⨾ c′)
            → ArmSeg (vstate frm bl (vld h p j ⨾ vop s as (r ∷ []) ⨾ c′) e m st) fs
      fzSeg {h} {p} {j} {s} {as} {r} {c′} {c₀} {ars} {frm} {bl} {e} {m} {st} {fs} L fq oe fa Z =
        seg2 {σ} s₁ s₂ (obsR s ws m₁ X) (ite0 (LocState.halted (Mem.loc m))) (ite0 (LocState.halted (Mem.loc m₁)))
          (proj₁ G , proj₁ (proj₂ G) , proj₁ (proj₂ (proj₂ G)) , proj₂ (proj₂ (proj₂ (proj₂ G))))
        where
          σ  = vstate frm bl (vld h p j ⨾ vop s as (r ∷ []) ⨾ c′) e m st
          P₀ = Live.P L
          -- (D653) the program's check: the loaded name dead after the SigOp
          dead = Once.LinCore.VCode.Emit.Joint.FuseCheck.fz-dead fmt {FS} ldConst k ro (FunP.owner P₀) (FunP.B P₀) (FunP.fb P₀) (FunP.col P₀) (FunP.us P₀)
                   (FunP.LI P₀) (FunP.Pm P₀) h p j s as (r ∷ []) c′
                   (Once.LinCore.VCode.Check.Soundness.allS-at fmt (Once.LinCore.VCode.Emit.Joint.FuseCheck.fzDeadI fmt {FS} ldConst k ro (FunP.owner P₀) (FunP.B P₀) (FunP.fb P₀) (FunP.col P₀) (FunP.us P₀) (FunP.LI P₀) (FunP.Pm P₀))
                      (FunP.fn P₀) (proj₂ (Live.place L)) (FunP.fzT P₀)) fa
          -- the SigOp's operands in the buffer (its `bufI`, within the code's)
          la = Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m+n (length as) 1)
                 (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m⊔n (length as + 1) (proj₂ (sizeC c′))) (codeB L))
          F  = step-fused I L fq oe dead Z la
          x  = proj₁ F
          w  = proj₁ (proj₂ F)
          ws = proj₁ (proj₂ (proj₂ F))
          F′ = proj₂ (proj₂ (proj₂ F))
          X  = proj₁ F′
          s₁ = proj₁ (proj₂ F′)
          s₂ = proj₁ (proj₂ (proj₂ F′))
          G  = proj₂ (proj₂ (proj₂ F′))
          m₁ = CL.vldM (Live.P L) x j m

      -- the emission's decision taken apart: the SigOp after the load, one answer, its operands placed
      fzRs : ∀ {h p j s as c′ frm bl e m st fs} rs (L : Live (vstate frm bl (vld h p j ⨾ vop s as rs ⨾ c′) e m st) fs)
           → CFu.fz (Live.P L) rs (CE.fuse? (Live.P L) h p s as) (ldRegs (Live.P L) h p j s as) ≡ true
           → CFz.FzEx (Live.P L) e m h p j (vop s as rs ⨾ c′)
           → ArmSeg (vstate frm bl (vld h p j ⨾ vop s as rs ⨾ c′) e m st) fs
      fzRs {h} {p} {j} {s} {as} [] L () Z
      fzRs {h} {p} {j} {s} {as} (r ∷ []) L q Z =
        let P = Live.P L
            M = ldRegs P h p j s as
            J = isJ-eq P M (Once.LinCore.VCode.Check.Soundness.∧-r fmt {CE.fuse? P h p s as} q)
        in fzSeg L (Once.LinCore.VCode.Check.Soundness.∧-l fmt {CE.fuse? P h p s as} q) (proj₂ J) q Z
      fzRs (r ∷ r′ ∷ rs) L () Z

      -- a load whose code is not its own: the SigOp after it
      ldSeg : ∀ {h p j c frm bl e m st fs} (L : Live (vstate frm bl (vld h p j ⨾ c) e m st) fs) → HypI (Live.P L) (vld h p j) c e m fs
            → CFu.seqI (Live.P L) (vld h p j) c ≡ false → ArmSeg (vstate frm bl (vld h p j ⨾ c) e m st) fs
      ldSeg {c = vop s as rs ⨾ c′} L H q = fzRs rs L (not-f q) (H (not-f q))
      ldSeg {c = vmov _ _ ⨾ _} L H ()
      ldSeg {c = vld _ _ _ ⨾ _} L H ()
      ldSeg {c = vst _ _ _ ⨾ _} L H ()
      ldSeg {c = vaddr _ _ _ ⨾ _} L H ()
      ldSeg {c = valloc _ _ ⨾ _} L H ()
      ldSeg {c = vfree _ _ ⨾ _} L H ()
      ldSeg {c = vfreec _ _ _ ⨾ _} L H ()
      ldSeg {c = vlit _ _ ⨾ _} L H ()
      ldSeg {c = vtag _ _ ⨾ _} L H ()
      ldSeg {c = vcode _ _ ⨾ _} L H ()
      ldSeg {c = vnz _ _ ⨾ _} L H ()
      ldSeg {c = vz _ _ ⨾ _} L H ()
      ldSeg {c = vcall _ _ _ ⨾ _} L H ()
      ldSeg {c = vcallc _ _ _ _ ⨾ _} L H ()
      ldSeg {c = jmp _ _} L H ()
      ldSeg {c = brt _ _ _ _ _} L H ()
      ldSeg {c = ret _} L H ()
      ldSeg {c = leave} L H ()

      -- ★ (plan 0.159) the literal and the register SigOp it is folded into: two VCode steps (K = 1)
      regSeg : ∀ {d n s as r c₀ ars c′ frm bl e m st fs} (L : Live (vstate frm bl (vlit {b = int} d (+ n) ⨾ vop s as (r ∷ []) ⨾ c′) e m st) fs)
             → let P = Live.P L ; mf = CE.atH P d (ro-lit n) in
               (CE.once P d ∧ memN d as ∧ (n <ᵇ 2147483648)) ≡ true
             → (∀ nx lb → CE.litM P (FunP.ps P) nx lb mf s as (r ∷ []) c′
                          ≡ CE.regM P (FunP.ps P) nx lb s as (r ∷ []) c′ (if CRS.E.regSigL P s (CE.litsM P mf as) then CE.opRegs P mf (CE.spillFor P s (CE.litsM P mf as)) as else nothing))
             → CRS.E.regSigL P s (CE.litsM P mf as) ≡ true → CE.opRegs P mf (CE.spillFor P s (CE.litsM P mf as)) as ≡ just (c₀ , ars)
             → CFz.LitEx P e d n (vop s as (r ∷ []) ⨾ c′)
             → ArmSeg (vstate frm bl (vlit {b = int} d (+ n) ⨾ vop s as (r ∷ []) ⨾ c′) e m st) fs
      regSeg {d} {n} {s} {as} {r} {c₀} {ars} {c′} {frm} {bl} {e} {m} {st} {fs} L cd lq rg oe Z =
        seg2 {σ} {vstate frm bl (vop s as (r ∷ []) ⨾ c′) e₁ m₁ st}
             {vstate frm bl c′ (Step.set {FS} {ℕ} Data.Nat._≟_ ldConst e₁ r (RegAns.rAns ldConst s ws)) (proj₂ (Step.opRun {FS} {ℕ} Data.Nat._≟_ ldConst s ws 1 m₁)) st}
          (proj₁ (proj₂ F)) (proj₁ (proj₂ (proj₂ F))) (obsR s ws m₁ (proj₁ F)) (ite0 (LocState.halted (Mem.loc m))) (ite0 (LocState.halted (Mem.loc m₁)))
          (proj₁ G , _ , proj₁ (proj₂ G) , proj₂ (proj₂ (proj₂ G)))
        where
          σ  = vstate frm bl (vlit {b = int} d (+ n) ⨾ vop s as (r ∷ []) ⨾ c′) e m st
          m₁ = LitStep.m₁ I lc L
          ws = LitStep.ws I lc L
          e₁ = LitStep.e₁ I lc L
          F  = LitStep.step-lit I lc L cd lq rg oe (LG.dead (Live.P L) {d} {n} {s} {as} {r ∷ []} {c′} (proj₂ (Live.place L)) cd) Z
                 (LG.buf (Live.P L) {d} {n} {s} {as} {r ∷ []} {c′} (proj₂ (Live.place L)))
          G  = proj₂ (proj₂ (proj₂ F))

      byR : ∀ {d n s as rs c′ frm bl e m st fs} (L : Live (vstate frm bl (vlit {b = int} d (+ n) ⨾ vop s as rs ⨾ c′) e m st) fs)
          → let P = Live.P L ; mf = CE.atH P d (ro-lit n) ; M = CE.opRegs P mf (CE.spillFor P s (CE.litsM P mf as)) as in
            LG.RegK P rs (CRS.E.regSigL P s (CE.litsM P mf as)) M
          → (∀ nx lb → CE.litM P (FunP.ps P) nx lb mf s as rs c′ ≡ CE.regM P (FunP.ps P) nx lb s as rs c′ (if CRS.E.regSigL P s (CE.litsM P mf as) then M else nothing))
          → (CE.once P d ∧ memN d as ∧ (n <ᵇ 2147483648)) ≡ true
          → CFz.LitEx P e d n (vop s as rs ⨾ c′) → ArmSeg (vstate frm bl (vlit {b = int} d (+ n) ⨾ vop s as rs ⨾ c′) e m st) fs
      byR L (r , c₀ , ars , refl , rg , oe) lq cd Z = regSeg L cd lq rg oe Z

      -- the folded literal by the emission's two shapes (`LitV`)
      byV : ∀ {d n s as rs c′ frm bl e m st fs} (L : Live (vstate frm bl (vlit {b = int} d (+ n) ⨾ vop s as rs ⨾ c′) e m st) fs)
          → let P = Live.P L ; mf = CE.atH P d (ro-lit n) in
            CFu.LitV P mf s as rs c′ → (CE.once P d ∧ memN d as ∧ (n <ᵇ 2147483648)) ≡ true → CFu.litK P mf s as rs c′ ≡ true
          → CFz.LitEx P e d n (vop s as rs ⨾ c′) → ArmSeg (vstate frm bl (vlit {b = int} d (+ n) ⨾ vop s as rs ⨾ c′) e m st) fs
      byV L (CFu.lv-cmp a t a′ t′ l₀ a₀ l₁ a₁) cd kq Z = cmpLSeg lc L cd kq Z
      byV {d} {n} {s} {as} {rs} L (CFu.lv-reg lq eq) cd kq Z =
        byR L (LG.regK-inv P₀ rs (CRS.E.regSigL P₀ s (CE.litsM P₀ mf₀ as)) (CE.opRegs P₀ mf₀ (CE.spillFor P₀ s (CE.litsM P₀ mf₀ as)) as) (trans (sym eq) kq)) (lq (FunP.ps P₀)) cd Z
        where
          P₀  = Live.P L
          mf₀ = CE.atH P₀ d (ro-lit n)

      litSeg : ∀ {d n c frm bl e m st fs} (L : Live (vstate frm bl (vlit {b = int} d (+ n) ⨾ c) e m st) fs)
             → HypI (Live.P L) (vlit {b = int} d (+ n)) c e m fs → CFu.seqI (Live.P L) (vlit {b = int} d (+ n)) c ≡ false
             → ArmSeg (vstate frm bl (vlit {b = int} d (+ n) ⨾ c) e m st) fs
      litSeg {d} {n} {c = vop s as rs ⨾ c′} L H q = byV L (CFu.litV (Live.P L) (CE.atH (Live.P L) d (ro-lit n)) s as rs c′) (∧-l {cnd} dq) (∧-r {cnd} dq) (H dq)
        where
          cnd = CE.once (Live.P L) d ∧ memN d as ∧ (n <ᵇ 2147483648)
          dq : CFu.litD (Live.P L) d n s as rs c′ ≡ true
          dq = not-f q
      litSeg {c = vmov _ _ ⨾ _} L H ()
      litSeg {c = vld _ _ _ ⨾ _} L H ()
      litSeg {c = vst _ _ _ ⨾ _} L H ()
      litSeg {c = vaddr _ _ _ ⨾ _} L H ()
      litSeg {c = valloc _ _ ⨾ _} L H ()
      litSeg {c = vfree _ _ ⨾ _} L H ()
      litSeg {c = vfreec _ _ _ ⨾ _} L H ()
      litSeg {c = vlit _ _ ⨾ _} L H ()
      litSeg {c = vtag _ _ ⨾ _} L H ()
      litSeg {c = vcode _ _ ⨾ _} L H ()
      litSeg {c = vnz _ _ ⨾ _} L H ()
      litSeg {c = vz _ _ ⨾ _} L H ()
      litSeg {c = vcall _ _ _ ⨾ _} L H ()
      litSeg {c = vcallc _ _ _ _ ⨾ _} L H ()
      litSeg {c = jmp _ _} L H ()
      litSeg {c = brt _ _ _ _ _} L H ()
      litSeg {c = ret _} L H ()
      litSeg {c = leave} L H ()

    -- (D652) an instruction whose code is not its own: a load fused into the SigOp after it
    unseq : ∀ i {c frm bl e m st fs} (L : Live (vstate frm bl (i ⨾ c) e m st) fs) → HypI (Live.P L) i c e m fs
          → CFu.seqI (Live.P L) i c ≡ false → ArmSeg (vstate frm bl (i ⨾ c) e m st) fs
    unseq (vld h p j) L H q = ldSeg L H q
    unseq (vmov d s) L H ()
    unseq (vst p j s) L H ()
    unseq (vaddr d p j) L H ()
    unseq (valloc d j) L H ()
    unseq (vfree p j) L H ()
    unseq (vfreec f l j) L H ()
    unseq (vlit {int} d (+ n)) L H q = litSeg L H q
    unseq (vlit {int} d (-[1+ n ])) L H ()
    unseq (vlit {float} d v) L H ()
    unseq (vtag d t) L H q = tagSeg L q
    unseq (vcode d ℓ) L H ()
    unseq (vop s as rs) L H q = cmpOf L H q
    unseq (vnz d s) L H ()
    unseq (vz d s) L H ()
    unseq (vcall g as rs) L H ()
    unseq (vcallc x w as rs) L H ()
