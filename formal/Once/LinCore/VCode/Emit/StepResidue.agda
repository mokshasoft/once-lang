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
--     the register shape (`VCode.Trace.Residue.RS.shape→regShape`);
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

open import Data.Nat using (ℕ; _≤_)
import Data.Nat
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Base using (tt)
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
import Once.LinCore.VCode.Trace.Residue

module Once.LinCore.VCode.Emit.StepResidue (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.VCode.Syntax fmt using (VFun; module Step; module Machine; _⨾_; jmp; brt; ret; leave; vmov; vld; vaddr; valloc; vfree; vfreec; vlit; vtag; vcode; vnz; vz; vst; vop; vcall; vcallc)
open import Once.LinCore.VCode.Emit.StepSimulation fmt ans bw using (one)
open import Once.LinCore.VCode.Emit.StepSimulationWindowed fmt ans bw using (Fz; StepSimG)
open import Once.LinCore.VCode.Emit.Assemble fmt using (module Assemble; module AssembleOp)
open import Once.LinCore.VCode.Emit.CmpSeg fmt using (module CmpSegJ; ite-inv)
open import Once.LinCore.VCode.Emit.LitSeg fmt using (module LitSegJ)
open import Once.LinCore.Core.Syntax fmt using (module Sig)
open import Once.LinCore.VCode.Emit.SuspendedCallers fmt using (module Calls)
open import Once.LinCore.VCode.Emit.Lit fmt using (module Rel)
open import Once.LinCore.VCode.Emit.Stop fmt using (heap-same; NS; ldOut; heapOf)

module Steps {FS : FrameSemantics} (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (VP : List (VFun ℕ))
             (k : ℕ) (ro : RegOps) (free : EntryId → Bool) (image : AbstractTrace)
             (I : Once.LinCore.VCode.Emit.RegisterResidue.Inst fmt {FS} ro) where
  open Once.LinCore.VCode.Emit.Step.Steps fmt ans bw {FS} ldConst fr VP k ro free image I using (FzD; stepLive; stepStop; obsRel)
  open Once.LinCore.VCode.Emit.Segment.Segments fmt ans bw {FS} ldConst fr VP k ro image I using (HypI; regSigL)
  open FlatMachine {FS} using (FlatState; module FlatState)
  open FlatStepsAPI {FS} using (FlatSteps)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; mem; module Mem; Env; gets; set; outOf; named; run; withI; faultM; stepI)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS)
  open Calls {FS} ldConst fr VP k ro image using (FunP; module FunP)
  open Rel {FS} ldConst using (module MemRel)
  open Assemble {FS} ldConst fr VP k ro image using (Live; module Live; Rel; LitC; module CJ; module CFu; module CE)
  open AssembleOp {FS} ldConst fr VP k ro image using (module CVS; module CFz; module CL; module CRX)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr VP using (VRes; VResR; running; ResOp; CallOK; LoadOK; regShape)
  open Once.LinCore.VCode.Trace.Residue.RS fmt {FS} ldConst fr VP k ro using (regSig→regShape; shape→regShape)
  open MemOps {FS} using (readLoc)
  private
    module CG = CmpSegJ {FS} ldConst fr VP k ro image
    module LG = LitSegJ {FS} ldConst fr VP k ro image

  -- ★ a SigOp with a literal folded into it has the register shape: a comparison, or the register SigOp's
  cmp-shape : ∀ P mf s as a t a′ t′ → CFu.cmpD P mf s as a t a′ t′ ≡ true → CG.RShape s ≡ true
  cmp-shape P mf s as a t a′ t′ q =
    let si = Sig.info s
        c? = (a Data.Nat.≡ᵇ a′) Data.Bool.Base.∧ (t Data.Nat.≡ᵇ t′) Data.Bool.Base.∧ CE.once P a Data.Bool.Base.∧ CE.once P t
        K  = CG.cmpK-inv P (if c? then CE.cmpOfE P (SigOpInfo.sem si) else nothing) (CE.opRegs P mf (CE.spillRegs P) as) q
    in CG.CI.cmp-reg P (SigOpInfo.name si) (SigOpInfo.sem si) (SigOpInfo.baseA si) (SigOpInfo.conB si) (proj₁ K)
         (CG.CI.cmp-inv P (SigOpInfo.sem si) (proj₁ K) (proj₂ (ite-inv {FS} c? (CE.cmpOfE P (SigOpInfo.sem si)) (proj₁ (proj₂ (proj₂ (proj₂ (proj₂ K))))))))

  lit-shapeV : ∀ P mf s as {rs c} → CFu.LitV P mf s as rs c → CFu.litK P mf s as rs c ≡ true → CG.RShape s ≡ true
  lit-shapeV P mf s as (CFu.lv-cmp a t a′ t′ l₀ a₀ l₁ a₁) q = cmp-shape P mf s as a t a′ t′ q
  lit-shapeV P mf s as {rs} (CFu.lv-reg lq eq) q =
    let R = LG.regK-inv P rs (regSigL s (CE.litsM P mf as)) (CE.opRegs P mf (CE.spillFor P s (CE.litsM P mf as)) as) (trans (sym eq) q)
    in Once.LinCore.VCode.Check.Soundness.∧-r fmt
         {Once.LinCore.VCode.Compile.Emit.Emit.inlOp fmt ldConst k ro (Sig.info s) Data.Bool.Base.∨ RegOps.inlineL ro (Sig.info s) (CE.litsM P mf as)}
         (proj₁ (proj₂ (proj₂ (proj₂ (proj₂ R)))))

  module ImageFacts (kg : k Data.Nat.≤ FrameSemantics.fs-gp FS) (lc : LitC) (mainF : VFun ℕ)
                    (img : image ≡ Once.LinCore.VCode.Compile.Emit.Emit.Prog.progC fmt ldConst k ro free mainF VP)
                    (nu : Once.LinCore.VCode.Emit.ImageFacts.NamesU fmt {FS} (mainF ∷ VP))
                    (frq : ∀ f → fr f ≡ Once.LinCore.VCode.Compile.Emit.Emit.Prog.frOf fmt ldConst k ro free f)
                    (pv : All (λ f → Once.LinCore.VCode.Check.Soundness.Valid.validF fmt ldConst k ro f ≡ true
                                     × Once.LinCore.VCode.Check.Soundness.callsF fmt VP f ≡ true
                                     × Once.LinCore.VCode.Check.Soundness.allIF fmt (Once.LinCore.VCode.Emit.Vop.VopShape.vopI fmt {FS} ldConst) f ≡ true
                                     × Once.LinCore.VCode.Check.Soundness.allSF fmt (FzD f) f ≡ true) VP) where
    open Once.LinCore.VCode.Emit.StepImageFacts.Steps.ImageFacts fmt ans bw {FS} ldConst fr VP k ro free image I kg lc mainF img nu frq pv
      using (HypR; hypOf; calleeOfE)

    private
      vm : ∀ {σ fs} (L : Live σ fs) → running σ
      vm L = CJ.vm-runs (Live.P L) (Live.run L)

      rd-regs : ∀ (s : LocState FS) rg l → readLoc (record s { regs = rg }) l ≡ readLoc s l
      rd-regs s rg (AtStack f j)  = refl
      rd-regs s rg (AtDynamic hl) = refl

      fz-b : ∀ P rs b M → CFu.fz P rs b M ≡ true → b ≡ true
      fz-b P (r ∷ []) b M q = Once.LinCore.VCode.Check.Soundness.∧-l fmt {b} q
      fz-b P []       b M ()
      fz-b P (r ∷ r′ ∷ rs) b M ()

      -- ★ a SigOp's residue
      opG : ∀ {s as rs c frm bl e m st fs} (L : Live (vstate frm bl (vop s as rs ⨾ c) e m st) fs) → ResOp s as e m
          → HypI (Live.P L) (vop s as rs) c e m fs
      opG {s} L R = (λ {ws} g → proj₁ (R {ws} g)) , (λ sh {ws} g → proj₂ (R {ws} g) (shape→regShape s sh))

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
          → HypI (Live.P L) (vld h p j) (vop s as rs ⨾ c′) e m fs
      ldV {h} {p} {j} {s} {as} {rs} {c′} {frm} {bl} {e} {m} {st} {fs} L r w fa {x} ep =
        w₀ , lw , λ {ws} g → proj₂ (R₁ hr₁ (subst (λ z → gets (set e h z) as ≡ just ws) (sym out-eq) g)) (regSig→regShape s rg)
        where
          P₀ = Live.P L
          Rn = Live.run L
          σ  = vstate frm bl (vld h p j ⨾ vop s as rs ⨾ c′) e m st
          h₀ = vm L
          lo = r h₀ ep
          w₀ = proj₁ lo
          lw = proj₂ lo
          -- the emission fuses: the SigOp register-shaped
          rg : Once.LinCore.VCode.Compile.Emit.Emit.regSig fmt ldConst k ro s ≡ true
          rg = Once.LinCore.VCode.Check.Soundness.∧-l fmt {Once.LinCore.VCode.Compile.Emit.Emit.regSig fmt ldConst k ro s}
                 (fz-b P₀ rs (CE.fuse? P₀ h p s as) (CE.opRegs P₀ (CE.atH P₀ h (ro-at (CE.gp P₀ p) j)) (CE.spillFor P₀ s (CE.litsM P₀ (CE.atH P₀ h (ro-at (CE.gp P₀ p) j)) as)) as) fa)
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
          → HypI (Live.P L) (vlit {b = int} d (+ n)) (vop s as rs ⨾ c′) e m fs
      liV {d} {n} {s} {as} {rs} {c′} {frm} {bl} {e} {m} {st} {fs} L w dq {ws} g =
        proj₂ (subst VResR (CFz.Known.k-step {P₀} K frm bl (vop s as rs ⨾ c′) st) w (CFz.Known.k-runs {P₀} K) g) (shape→regShape s shp)
        where
          P₀ = Live.P L
          K  = CFz.LitAt.K P₀ d n (vop s as rs ⨾ c′) frm bl e m st fs (Live.run L) (lc (+ n)) (Once.LinCore.VCode.Emit.RegisterResidue.Inst.immop I)
          mf = CE.atH P₀ d (ro-lit n)
          shp = lit-shapeV P₀ mf s as (CFu.litV P₀ mf s as rs c′)
                  (Once.LinCore.VCode.Check.Soundness.∧-r fmt {CE.once P₀ d Data.Bool.Base.∧ Once.LinCore.VCode.Compile.Alloc.memN fmt d as Data.Bool.Base.∧ (n Data.Nat.<ᵇ 2147483648)} dq)

      liG : ∀ {d n} c {frm bl e m st fs} (L : Live (vstate frm bl (vlit {b = int} d (+ n) ⨾ c) e m st) fs)
          → (Fz {FS} ldConst fr (vstate frm bl (vlit {b = int} d (+ n) ⨾ c) e m st) → VResR (stepS VP (vstate frm bl (vlit {b = int} d (+ n) ⨾ c) e m st)))
          → HypI (Live.P L) (vlit {b = int} d (+ n)) c e m fs
      liG (vop s as rs ⨾ c′) L w = liV L (w refl)
      liG (vmov _ _ ⨾ _) L w ()
      liG (vld _ _ _ ⨾ _) L w ()
      liG (vst _ _ _ ⨾ _) L w ()
      liG (vaddr _ _ _ ⨾ _) L w ()
      liG (valloc _ _ ⨾ _) L w ()
      liG (vfree _ _ ⨾ _) L w ()
      liG (vfreec _ _ _ ⨾ _) L w ()
      liG (vlit _ _ ⨾ _) L w ()
      liG (vtag _ _ ⨾ _) L w ()
      liG (vcode _ _ ⨾ _) L w ()
      liG (vnz _ _ ⨾ _) L w ()
      liG (vz _ _ ⨾ _) L w ()
      liG (vcall _ _ _ ⨾ _) L w ()
      liG (vcallc _ _ _ _ ⨾ _) L w ()
      liG (jmp _ _) L w ()
      liG (brt _ _ _ _ _) L w ()
      liG (ret _) L w ()
      liG leave L w ()

      -- a load's residue, by the code after it (fused only before a SigOp)
      ldG : ∀ {h p j} c {frm bl e m st fs} (L : Live (vstate frm bl (vld h p j ⨾ c) e m st) fs)
          → VResR (vstate frm bl (vld h p j ⨾ c) e m st) → (Fz {FS} ldConst fr (vstate frm bl (vld h p j ⨾ c) e m st) → VResR (stepS VP (vstate frm bl (vld h p j ⨾ c) e m st)))
          → HypI (Live.P L) (vld h p j) c e m fs
      ldG (vop s as rs ⨾ c′) L r w = ldV L r (w refl)
      ldG (vmov _ _ ⨾ _) L r w = λ _ → tt
      ldG (vld _ _ _ ⨾ _) L r w = λ _ → tt
      ldG (vst _ _ _ ⨾ _) L r w = λ _ → tt
      ldG (vaddr _ _ _ ⨾ _) L r w = λ _ → tt
      ldG (valloc _ _ ⨾ _) L r w = λ _ → tt
      ldG (vfree _ _ ⨾ _) L r w = λ _ → tt
      ldG (vfreec _ _ _ ⨾ _) L r w = λ _ → tt
      ldG (vlit _ _ ⨾ _) L r w = λ _ → tt
      ldG (vtag _ _ ⨾ _) L r w = λ _ → tt
      ldG (vcode _ _ ⨾ _) L r w = λ _ → tt
      ldG (vnz _ _ ⨾ _) L r w = λ _ → tt
      ldG (vz _ _ ⨾ _) L r w = λ _ → tt
      ldG (vcall _ _ _ ⨾ _) L r w = λ _ → tt
      ldG (vcallc _ _ _ _ ⨾ _) L r w = λ _ → tt
      ldG (jmp _ _) L r w = λ _ → tt
      ldG (brt _ _ _ _ _) L r w = λ _ → tt
      ldG (ret _) L r w = λ _ → tt
      ldG leave L r w = λ _ → tt

    -- ★★ (D744) the residue, of the VCode run's at the state (and the next, at a fused pair's head)
    obG : ∀ {σ fs} (L : Live σ fs) → VResR σ → (Fz {FS} ldConst fr σ → VResR (stepS VP σ)) → HypR L
    obG {vstate frm bl (vop s as rs ⨾ c) e m st} L r w = opG {s} {as} {rs} {c} {frm} {bl} {e} {m} {st} L (r (vm L))
    obG {vstate frm bl (vcallc x w′ as rs ⨾ c) e m st} L r w = callG {x} {w′} {as} {rs} {c} L (r (vm L))
    obG {vstate frm bl (vld h p j ⨾ c) e m st} L r w = ldG c L r w
    obG {vstate frm bl (vcall g as rs ⨾ c) e m st} L r w = tt
    obG {vstate frm bl (vmov _ _ ⨾ c) e m st} L r w = tt
    obG {vstate frm bl (vst _ _ _ ⨾ c) e m st} L r w = tt
    obG {vstate frm bl (vaddr _ _ _ ⨾ c) e m st} L r w = tt
    obG {vstate frm bl (valloc _ _ ⨾ c) e m st} L r w = tt
    obG {vstate frm bl (vfree _ _ ⨾ c) e m st} L r w = tt
    obG {vstate frm bl (vfreec _ _ _ ⨾ c) e m st} L r w = tt
    obG {vstate frm bl (vlit {int} _ (+ _) ⨾ c) e m st} L r w = liG c L w
    obG {vstate frm bl (vlit {int} _ (-[1+ _ ]) ⨾ c) e m st} L r w = tt
    obG {vstate frm bl (vlit {float} _ _ ⨾ c) e m st} L r w = tt
    obG {vstate frm bl (vtag _ _ ⨾ c) e m st} L r w = tt
    obG {vstate frm bl (vcode _ _ ⨾ c) e m st} L r w = tt
    obG {vstate frm bl (vnz _ _ ⨾ c) e m st} L r w = tt
    obG {vstate frm bl (vz _ _ ⨾ c) e m st} L r w = tt
    obG {vstate frm bl (jmp _ _) e m st} L r w = tt
    obG {vstate frm bl (brt _ _ _ _ _) e m st} L r w = tt
    obG {vstate frm bl (ret _) e m st} L r w = tt
    obG {vstate frm bl leave e m st} L r w = tt

    -- ★★ the windowed step simulation over the program: no residue assumed
    stepSimG : ∀ {v₀ fs₀ fs₁}
             → ending (FlatState.floc fs₀) ≡ (false , false) → LocState.ev-log (FlatState.floc fs₀) ≡ []
             → FlatSteps image 1 fs₀ fs₁ → Rel v₀ fs₁
             → StepSimG {FS} ldConst fr VP v₀ image fs₀
    stepSimG {fs₁ = fs₁} se sl fst ini = record
      { R = Rel ; start-ending = se ; start-log = sl ; fs₁ = fs₁ ; first = fst ; init = ini
      ; obs = obsRel ; step = st }
      where
        st : ∀ {σ fs} → Rel σ fs → VResR σ → (Fz {FS} ldConst fr σ → VResR (stepS VP σ)) → _
        st (inj₁ L) r w = stepLive lc L (hypOf L (obG L r w))
        st (inj₂ S) r w = one {FS} ldConst fr (stepStop S)
