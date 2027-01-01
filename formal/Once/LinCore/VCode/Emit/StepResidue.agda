-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.StepResidue (was `EmitStepSimG`, T4b) — plan 0.159 R4 (D744): ★ THE RESIDUE, FROM
-- THE VCODE RUN'S TRACE, LOCALLY.
--
-- `obG`: a running related state's residue `HypR` (EmitStepSimI) of the
-- VCode residue at it (`VCode.Trace.Residue.VR.VResR`) and, at a fused pair's head, at the
-- next state — no `Reach`:
--   * vop: `AnsEx` is `AnsExV` (definitionally), `RegIn` from `RegInV` and
--     the register shape (`VCode.Emit.Op.Kinds.shape-eq`: a word SigOp, D816);
--   * a fused load: its word from `LoadOK`; the SigOp's words decode by the
--     next state's residue (the load step's state: running by
--     `VCode.Emit.FusedLoad.vld-ok`, its environment the load's word named);
--   * a folded literal: the SigOp's words decode by the next state's residue (the literal's state);
--   * vcallc: the code word and its block through the memory relation (the
--     heap public, the allocator equal), the callee by `calleeOfE`;
--   * vcall: nothing (`hypCall`).
-- `stepSimG`: the windowed step simulation (`VCode.Emit.StepSimulationWindowed.StepSimG`) over the
-- relation, its step `stepLive` with the residue converted.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

import Once.Spec.Name
open import Data.Nat using (ℕ; zero; suc; _≤_)
import Data.Nat
open import Data.Bool.Base using (Bool; true; false; if_then_else_; _∨_)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Data.Maybe.Base using (just; nothing; maybe′)
open import Data.List.Relation.Unary.All using (All)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; Lit; int; float)
open import Data.Integer using (+_; -[1+_])
open import Once.SigOp.Info using (module SigOpInfo)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Locations using (AtDynamic; AtStack)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open import Once.CCC.Label using (e-thunk; EntryId)
open import Once.Memory.HeapAddress using (offsetHL)
import Once.LinCore.VCode.Compile.Emit
import Once.LinCore.VCode.Check.Soundness
import Once.LinCore.VCode.Compile.Alloc
import Once.LinCore.VCode.Emit.Vop
import Once.LinCore.VCode.Emit.ImageFacts
import Once.LinCore.VCode.Emit.Op
import Once.LinCore.VCode.Emit.RegisterResidue
import Once.LinCore.VCode.Emit.Step
import Once.LinCore.VCode.Emit.Segment
import Once.LinCore.VCode.Emit.StepImageFacts
import Once.LinCore.VCode.Emit.RunningFunction
import Once.LinCore.VCode.Compile.High
import Once.LinCore.VCode.Trace.Residue

module Once.LinCore.VCode.Emit.StepResidue (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.VCode.Syntax fmt using (VFun; VIns; VCode; module Step; module Machine; _⨾_; jmp; brt; ret; leave; vld; vlit; vop; vcallc)
open import Once.LinCore.VCode.Emit.StepSimulation fmt ans bw using (one; Seg; module Seg; related)
open import Once.LinCore.VCode.Emit.StepSimulationWindowed fmt ans bw using (Fz; StepSimG)
open import Once.LinCore.VCode.Emit.Assemble fmt using (module Assemble)
open import Once.LinCore.VCode.Emit.AssembleWords fmt using (module AssembleOp)
open import Once.LinCore.VCode.Emit.CmpSeg fmt using (module CmpSegJ)
import Once.LinCore.VCode.Emit.FusedTag
open import Once.LinCore.Core.Syntax fmt using (module Sig)
open import Once.LinCore.VCode.Emit.SuspendedCallers fmt using (module Calls)
open import Once.LinCore.VCode.Emit.Lit fmt using (module Rel)
open import Once.LinCore.VCode.Emit.Stop fmt using (heap-same; NS; ldOut; heapOf)

module Steps {FS : FrameSemantics} (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (VP : List (VFun ℕ))
             (k : ℕ) (ro : RegOps) (H : Once.Spec.Name.CanonicalName → ℕ) (free : EntryId → Bool) (image : AbstractTrace)
             (I : Once.LinCore.VCode.Emit.RegisterResidue.Inst fmt {FS} ro) where
  open Once.LinCore.VCode.Emit.Step.Steps fmt ans bw {FS} ldConst fr VP k ro H free image I using (stepLive; stepStop; obsRel)
  open Once.LinCore.VCode.Emit.Segment.Segments fmt ans bw {FS} ldConst fr VP k ro H image I using (ArmSeg; HypI; HypV; hypV; hv-op; hv-call; hv-callt; hv-callc; hv-ld; hv-lit; hv-bare; hv-no; Bare; module Bare)
  open FlatMachine {FS} using (FlatState; module FlatState)
  open FlatStepsAPI {FS} using (FlatSteps)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; mem; module Mem; Env; gets; set; outOf; named; run; withI; faultM; stepI)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; stepsS)
  module RF = Once.LinCore.VCode.Emit.RunningFunction fmt {FS} ldConst fr VP
  open Calls {FS} ldConst fr VP k ro H image using (FunP; module FunP)
  open Rel {FS} ldConst using (module MemRel)
  open Assemble {FS} ldConst fr VP k ro H image using (Live; module Live; Rel; LitC; module CJ; module CFu; module CE)
  open AssembleOp {FS} ldConst fr VP k ro H image using (module CVS; module CFz; module CL; module CRX)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr VP using (VRes; VResR; running; ResOp; res-op; module OpEx; CallOK; LoadOK)
  open Once.LinCore.VCode.Emit.Op.Kinds fmt {FS} ldConst k ro using (shape-eq; reg-word)
  open MemOps {FS} using (readLoc)
  open Once.LinCore.VCode.Emit.FusedTag.FusedTags fmt ans bw {FS} ldConst fr VP k ro H image I using (module CT)
  private
    module CG = CmpSegJ {FS} ldConst fr VP k ro H image
    ∧-l = Once.LinCore.VCode.Check.Soundness.∧-l fmt
    ∧-r = Once.LinCore.VCode.Check.Soundness.∧-r fmt
    regS = Once.LinCore.VCode.Compile.Emit.Emit.regSig fmt ldConst k ro

  -- ★ a comparison has the register shape
  sem-shape : ∀ P s o → CFu.semOf P s ≡ just o → CG.RShape s ≡ true
  sem-shape P s o co =
    let si = Sig.info s
    in CG.CI.cmp-reg P (SigOpInfo.name si) (SigOpInfo.sem si) (SigOpInfo.baseA si) (SigOpInfo.conB si) o (CG.CI.cmp-inv P (SigOpInfo.sem si) o co)

  tag-shape : ∀ P z s a t a′ {s′} → CE.tagS P z s a t a′ ≡ just s′ → CG.RShape s ≡ true
  tag-shape P z s a t a′ q =
    let si = Sig.info s
    in CG.CI.cmp-reg P (SigOpInfo.name si) (SigOpInfo.sem si) (SigOpInfo.baseA si) (SigOpInfo.conB si) _ (proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (CT.tag-inv P z s a t a′ q))))))

  module ImageFacts (kg : k Data.Nat.≤ FrameSemantics.fs-gp FS) (lc : LitC) (mainF : VFun ℕ)
                    (img : image ≡ Once.LinCore.VCode.Compile.Emit.EmitAt.Prog.progC fmt ldConst k ro H free mainF VP)
                    (nu : Once.LinCore.VCode.Emit.ImageFacts.NamesU fmt {FS} (mainF ∷ VP))
                    (frq : ∀ f → fr f ≡ Once.LinCore.VCode.Compile.Emit.EmitAt.Prog.frOf fmt ldConst k ro H free f)
                    (pv : All (λ f → Once.LinCore.VCode.Check.Soundness.Valid.validF fmt ldConst k ro H f ≡ true
                                     × Once.LinCore.VCode.Check.Soundness.callsF fmt VP f ≡ true
                                     × Once.LinCore.VCode.Emit.Vop.PushCover.CovF fmt {FS} ldConst k ro H free f) VP)
                    (hp : Once.LinCore.VCode.Compile.High.Search.heldP fmt ldConst k ro H mainF VP image ≡ true) where
    open Once.LinCore.VCode.Emit.StepImageFacts.Steps.ImageFacts fmt ans bw {FS} ldConst fr VP k ro H free image I kg lc mainF img nu frq pv hp
      using (Left; HypR; hypOf; calleeOfE; Plain; plain-found; bareOf)

    private
      vm : ∀ {σ fs} (L : Live σ fs) → running σ
      vm L = CJ.vm-runs (Live.P L) (Live.run L)

      rd-regs : ∀ (s : LocState FS) rg l → readLoc (record s { regs = rg }) l ≡ readLoc s l
      rd-regs s rg (AtStack f j)  = refl
      rd-regs s rg (AtDynamic hl) = refl

      -- ★ a SigOp's residue
      opG : ∀ {s as rs c frm bl e m st fs} (L : Live (vstate frm bl (vop s as rs ⨾ c) e m st) fs) → ResOp s as e m
          → HypI (Live.P L) (vop s as rs) c e m fs
      opG {s} {as} {e = e} {m} L R = (λ {ws} g → OpEx.x-ans (res-op {s} {as} {e} {m} R {ws} g)) , (λ sh {ws} g → OpEx.x-dec (res-op {s} {as} {e} {m} R {ws} g) (trans (sym (shape-eq s)) sh))

      -- ★ a cell call's residue: the code word and its block through the memory relation, the callee from the program
      callG : ∀ {x w as rs c σ fs} (L : Live σ fs) → CallOK (VState.env σ) (VState.vmem σ) x w as rs
            → HypI (Live.P L) (vcallc x w as rs) c (VState.env σ) (VState.vmem σ) fs
      callG {x} {w} {as} {rs} {σ = σ} {fs} L (hl , ℓ , F , ex , w1 , cw , ib , fF , ar , rt) =
        hl , ℓ , ex , w1
        , trans (sym (MemRel.pub R (AtDynamic (offsetHL hl w)) tt)) cw
        , subst (λ a → ExecFinal.in-block? {FS} (AllocState.block-size a) (AtDynamic (offsetHL hl (w Data.Nat.∸ 1))) ≡ true) (MemRel.al-eq R) ib
        , (λ {ws} g → calleeOfE (Live.P L) (e-thunk ℓ) {as} {ws} {rs} {F} fF ar
                        (Once.LinCore.VCode.Emit.Op.OpStep.gets-len fmt {FS} ldConst k ro 0 (e-thunk ℓ) 0 (λ _ → 0) [] (VState.env σ) as g) rt)
        where
          R = CJ.Run.rel {Live.P L} (Live.run L)

      -- ★ a fused load's residue: its word, and the SigOp's (the next state's residue)
      ldV : ∀ {h p j s as rs c′ frm bl e m st fs} (L : Live (vstate frm bl (vld h p j ⨾ vop s as rs ⨾ c′) e m st) fs)
          → VResR (vstate frm bl (vld h p j ⨾ vop s as rs ⨾ c′) e m st)
          → VResR (stepS VP (vstate frm bl (vld h p j ⨾ vop s as rs ⨾ c′) e m st))
          → regS s ≡ true
          → CFz.FzEx (Live.P L) e m h p j (vop s as rs ⨾ c′)
      ldV {h} {p} {j} {s} {as} {rs} {c′} {frm} {bl} {e} {m} {st} {fs} L r w rg {x} ep =
        w₀ , lw , λ {ws} g → OpEx.x-dec (res-op {s} {as} {set e h (outOf m₁)} {m₁} (R₁ hr₁) (subst (λ z → gets (set e h z) as ≡ just ws) (sym out-eq) g)) (reg-word s rg)
        where
          P₀ = Live.P L
          Rn = Live.run L
          σ  = vstate frm bl (vld h p j ⨾ vop s as rs ⨾ c′) e m st
          h₀ = vm L
          lo = r h₀ ep
          w₀ = proj₁ lo
          lw = proj₂ lo
          -- the load's state
          m₁ = run (load-at j) (withI x m)
          lm = Mem.loc m
          rg₀ = LocState.regs lm
          ns-x : NS {FS} x
          ns-x = CJ.Run.ns {P₀} Rn p x ep
          ld-eq : ldOut {FS} j (heapOf {FS} x) (record lm { regs = writeReg rg₀ Input1 x }) ≡ just w₀
          ld-eq = trans (heap-same {FS} ns-x j _ lm (λ l pl → rd-regs lm _ l)) lw
          m₁-eq : m₁ ≡ mem (record lm { regs = writeReg (writeReg rg₀ Input1 x) Output w₀ }) (Mem.alloc m)
          m₁-eq = trans (CL.vld-eq P₀ x j m ns-x)
                        (cong (λ mv → mem (ExecFinal.exec-load-with-value {FS} Output mv (record lm { regs = writeReg rg₀ Input1 x })) (Mem.alloc m)) ld-eq)
          out-eq : outOf m₁ ≡ w₀
          out-eq = cong outOf m₁-eq
          σ₁ = vstate frm bl (vop s as rs ⨾ c′) (set e h (outOf m₁)) m₁ st
          sI₀ : stepI (vld h p j) e m ≡ (set e h (outOf m₁) , m₁)
          sI₀ = cong (maybe′ (λ y → named h e (run (load-at j) (withI y m))) (e , faultM m)) ep
          st₁ : stepS VP σ ≡ σ₁
          st₁ = trans (CJ.step-eq P₀ {σ} {vstate frm bl (vop s as rs ⨾ c′) (proj₁ (stepI (vld h p j) e m)) (proj₂ (stepI (vld h p j) e m)) st} refl h₀)
                      (cong (λ z → vstate frm bl (vop s as rs ⨾ c′) (proj₁ z) (proj₂ z) st) sI₀)
          R₁ : VResR σ₁
          R₁ = subst VResR st₁ w
          hr₁ : running σ₁
          hr₁ = proj₁ (CFz.vld-ok P₀ Rn p j ep lw)

      -- ★ (plan 0.159) a folded literal's residue: the SigOp's words decode (the next state's residue)
      liV : ∀ {d n s as rs c′ frm bl e m st fs} (L : Live (vstate frm bl (vlit {b = int} d (+ n) ⨾ vop s as rs ⨾ c′) e m st) fs)
          → VResR (stepS VP (vstate frm bl (vlit {b = int} d (+ n) ⨾ vop s as rs ⨾ c′) e m st))
          → CG.RShape s ≡ true
          → CFz.LitEx (Live.P L) e d n (vop s as rs ⨾ c′)
      liV {d} {n} {s} {as} {rs} {c′} {frm} {bl} {e} {m} {st} {fs} L w shp {ws} g =
        OpEx.x-dec (res-op {s} {as} {set e d (CFz.Known.w {P₀} K)} {CFz.Known.m₁ {P₀} K} (subst VResR (CFz.Known.k-step {P₀} K frm bl (vop s as rs ⨾ c′) st) w (CFz.Known.k-runs {P₀} K)) g) (trans (sym (shape-eq s)) shp)
        where
          P₀ = Live.P L
          K  = CFz.LitAt.K P₀ d n (vop s as rs ⨾ c′) frm bl e m st fs (Live.run L) (lc (+ n)) (Once.LinCore.VCode.Emit.RegisterResidue.Inst.immop I)

      -- ★ a fold's residue, by the emission's view: a load's word and the SigOp's words after it; a literal's SigOp
      Fold : FunP → VIns ℕ → VCode ℕ → Env → Mem → Set
      Fold P (vld h p j)          c e m = CFz.FzEx P e m h p j c
      Fold P (vlit {int} d (+ n)) c e m = CFz.LitEx P e d n c
      {-# CATCHALL #-}
      Fold P i                    c e m = ⊤

      foldG : ∀ {i c frm bl e m st fs} (L : Live (vstate frm bl (i ⨾ c) e m st) fs)
            → VResR (vstate frm bl (i ⨾ c) e m st)
            → (Fz {FS} ldConst fr (vstate frm bl (i ⨾ c) e m st) → VResR (stepS VP (vstate frm bl (i ⨾ c) e m st)))
            → (v : CFu.SegV (Live.P L) i c) → CFu.own (Live.P L) v ≡ false → Fold (Live.P L) i c e m
      foldG L r w (CFu.v-seq _) ()
      foldG L r w (CFu.v-ld {s = s} fq _ _) _ = ldV L r (w refl) (∧-l {regS s} fq)
      foldG {vlit {int} d (+ n)} L r w (CFu.v-im {s = s} {as = as} _ rg _ _) _ =
        liV L (w refl) (∧-r {RegOps.inline ro (Sig.info s) ∨ RegOps.inlineL ro (Sig.info s) (CE.litsM (Live.P L) (CE.atH (Live.P L) d (ro-lit n)) as)} rg)
      foldG L r w (CFu.v-tag CFu.l-none _ _ _ _ _) _ = tt
      foldG L r w (CFu.v-tag {s = s} {a = a} {t} {a′} {z} (CFu.l-lit _) _ tq _ _ _) _ = liV L (w refl) (tag-shape (Live.P L) z s a t a′ tq)
      foldG L r w (CFu.v-brk CFu.l-none _ _ _ _) _ = tt
      foldG L r w (CFu.v-brk {s = s} {o = o} (CFu.l-lit _) _ co _ _) _ = liV L (w refl) (sem-shape (Live.P L) s o co)
      foldG L r w (CFu.v-mem _ _) _ = tt
      foldG L r w (CFu.v-jmp _ _) _ = tt

      -- an instruction's residue, by what it assumes
      insG : ∀ {i} (v : HypV i) {c frm bl e m st fs} (L : Live (vstate frm bl (i ⨾ c) e m st) fs) → Bare (vstate frm bl (i ⨾ c) e m st)
           → VResR (vstate frm bl (i ⨾ c) e m st)
           → (Fz {FS} ldConst fr (vstate frm bl (i ⨾ c) e m st) → VResR (stepS VP (vstate frm bl (i ⨾ c) e m st)))
           → Left v (Live.P L) c e m fs
      insG hv-call   L b r w = tt
      insG hv-callt  L b r w = trans (sym (Live.frm L)) (proj₁ (Bare.top0 b refl)) , proj₂ (Bare.top0 b refl)
      insG (hv-bare v n _) {c} L b r w = trans (sym (Live.frm L)) (Bare.frame0 b refl (n c) v)
      insG (hv-no _) L b r w = tt
      insG (hv-op {s} {as} {rs}) {c} {frm} {bl} {e} {m} {st} L b r w = opG {s} {as} {rs} {c} {frm} {bl} {e} {m} {st} L (r (vm L))
      insG (hv-callc {x} {w′} {as} {rs}) {c} L b r w = callG {x} {w′} {as} {rs} {c} L (r (vm L))
      insG (hv-ld {h} {p} {j}) {c} L b r w  = λ q → foldG L r w (CFu.segV (Live.P L) (vld h p j) c) q
      insG (hv-lit {d} {n}) {c} L b r w = λ q → foldG L r w (CFu.segV (Live.P L) (vlit {b = int} d (+ n)) c) q

    -- ★★ (D744) the residue, of the VCode run's at the state (and the next, at a fused pair's head)
    obG : ∀ {σ fs} (L : Live σ fs) → Bare σ → VResR σ → (Fz {FS} ldConst fr σ → VResR (stepS VP σ)) → HypR L
    obG {vstate frm bl (i ⨾ c) e m st} L b r w = insG (hypV i) L b r w
    obG {vstate frm bl (jmp _ _) e m st} L b r w = tt
    obG {vstate frm bl (brt _ _ _ _ _) e m st} L b r w = tt
    obG {vstate frm bl (ret _) e m st} L b r w = tt
    obG {vstate frm bl leave e m st} L b r w = tt

    -- ★ a related pair's step, its residue given: a segment, a call's ending at its callee's code
    stepR : ∀ {σ fs} → Rel σ fs → (Live σ fs → Bare σ) → VResR σ → (Fz {FS} ldConst fr σ → VResR (stepS VP σ)) → ArmSeg σ fs
    stepR (inj₁ L) b r w = stepLive lc L (hypOf L (obG L (b L) r w))
    stepR (inj₂ S) b r w = one {FS} ldConst fr (stepStop S)

    -- ★★ the windowed step simulation over the program: no residue assumed
    stepSimG : ∀ {v₀ fs₀ fs₁}
             → ending (FlatState.floc fs₀) ≡ (false , false) → LocState.ev-log (FlatState.floc fs₀) ≡ []
             → FlatSteps image 1 fs₀ fs₁ → Rel v₀ fs₁ → RF.RunsAt Plain mainF v₀ → Plain mainF
             → All (λ f → Once.LinCore.VCode.Compile.Emit.EmitAt.regFramed fmt ldConst k ro H f ≡ false) VP
             → StepSimG {FS} ldConst fr VP v₀ image fs₀
    stepSimG {fs₁ = fs₁} se sl fst ini at₀ own₀ nr = record
      { R = λ σ fs → Rel σ fs × Run σ ; start-ending = se ; start-log = sl ; fs₁ = fs₁ ; first = fst ; init = ini , mainF , own₀ , at₀
      ; obs = λ r → obsRel (proj₁ r)
      ; step = λ {σ} r v w → let g = stepR (proj₁ r) (λ _ → bareRun (proj₂ r)) v w in inj₁ (related {FS} ldConst fr g (Seg.rel g , runs (suc (Seg.K g)) (proj₂ r))) }
      where
        Run : VState → Set
        Run = RF.Runs Plain Plain (plain-found nr) (λ o → o)
        bareRun : ∀ {σ} → Run σ → Bare σ
        bareRun {σ} (F , o , R) = bareOf o {σ} (RF.RunsAt.at R) (RF.RunsAt.frm R)
        runs : ∀ n {σ} → Run σ → Run (stepsS VP n σ)
        runs zero    r = r
        runs (suc n) {σ} r = runs n (RF.step Plain Plain (plain-found nr) (λ o → o) (λ o → o) {σ} r)
