-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.Segment — plan 0.159: what every step of the emission shares (`VCode.Emit.Step`,
-- `Fusions`, `FusedBranch`): what each form assumes of the running state (`HypI`, `Hyp`), a branch's arms and the
-- buffer's needs from the function's checks, and the segments of two and three VCode steps.
-- Build time: the counts and the observations of a segment are stated over abstract states (`seg2`, `seg3`,
-- `consSeg`): at the concrete ones the conversion unfolds the machine (D700, D744).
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

module Once.LinCore.VCode.Emit.Segment (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open Once.LinCore.VCode.Emit.Placed fmt using (Suffix; here; there; BlockIn; bhere; bthere; Pos)

open import Once.LinCore.VCode.Syntax fmt using (module VFun; VFun; VIns; VCode; VBlock; module VBlock; module Step; module Machine; _⨾_; jmp; brt; ret; leave;
                                          vmov; vld; vaddr; valloc; vfree; vfreec; vlit; vtag; vcode; vnz; vz; vst; vop; vcall; vcallt; vcallc;
                                          vpush; vpop; vpushz; vkeep; vtake; vgive; vbump; vbumpt; vfits; vroom)
open import Once.LinCore.VCode.Layers fmt ans bw using (vctrl; vctrls; ctrlC; Obs; locOf)
open import Once.LinCore.VCode.Emit.Lit fmt using (module Rel)
open import Once.LinCore.VCode.Emit.StepKind using (still; words)
open import Once.LinCore.VCode.Emit.StepSimulation fmt ans bw using (StepSim; one; Seg; module Seg; kindC)
open import Once.LinCore.Core.Syntax fmt using (Sig; module Sig)
open import Once.SigOp.Info using (module SigOpInfo)
import Once.LinCore.VCode.Emit.RegisterResidue
open import Once.LinCore.VCode.Emit.Assemble fmt using (gets-total; module Assemble)
open import Once.LinCore.VCode.Emit.AssembleWords fmt using (module AssembleSt; module AssembleOp)
open import Once.LinCore.VCode.Emit.AssembleCtrl fmt using (module AssembleJmp; module AssembleBrt; module AssembleRet; module AssembleCall)
open import Once.LinCore.VCode.Emit.SuspendedCallers fmt using (module Calls)
open import Once.LinCore.VCode.Emit.RegisterSigop fmt using (module RegAns)
open import Once.LinCore.VCode.Emit.CmpSeg fmt using (module CmpSegJ)
open import Once.LinCore.VCode.Compile.Alloc fmt using (memN)
import Once.LinCore.VCode.Check.UsedOnce
import Once.LinCore.VCode.Emit.Names

module Segments {FS : FrameSemantics} (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (VP : List (VFun ℕ))
             (k : ℕ) (ro : RegOps) (H : Once.Spec.Name.CanonicalName → ℕ) (image : AbstractTrace)
             -- (D656) the instantiation: what the emission inlines and where it reads, the arch computes and reads
             (I : Once.LinCore.VCode.Emit.RegisterResidue.Inst fmt {FS} ro) where
  open FlatMachine {FS} using (FlatState; module FlatState)
  open FlatStepsAPI {FS} using (FlatSteps; [])
  open FlatEventTrace {FS} using (chain-ctrls)
  open import Once.LinCore.VCode.Emit.Steady {FS} using (Turn; straight-steady; Mv; steady-mv; not-into)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; module Mem; Env; gets; kind)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; stepsS; blockAt; Susp; module Susp; findFn)
  open Once.LinCore.VCode.Emit.Vop.VopShape fmt {FS} ldConst using (vopI)
  open Calls {FS} ldConst fr VP k ro H image using (FunP; module FunP; module Top; chain-inv)
  open Rel {FS} ldConst using (module MemRel)
  open Assemble {FS} ldConst fr VP k ro H image
  open AssembleOp {FS} ldConst fr VP k ro H image using (step-vop; step-vopR; step-fused; module CVS; module CRS; module CFz; module CL; module CRX)
  open AssembleBrt {FS} ldConst fr VP k ro H image using (step-brt; step-leave; module CBK)
  open CmpSegJ {FS} ldConst fr VP k ro H image using (module CmpSeg; RShape)
  open AssembleCall {FS} ldConst fr VP k ro H image using (step-vcall; step-vcallc; Cross; module CC)

  ----------------------------------------------------------------------
  -- ★ what each case assumes, over the running state
  ----------------------------------------------------------------------

  private
    ∧-l = Once.LinCore.VCode.Check.Soundness.∧-l fmt
    ∧-r = Once.LinCore.VCode.Check.Soundness.∧-r fmt

  regSigL : Sig → (ℕ → Maybe ℕ) → Bool
  regSigL = Once.LinCore.VCode.Compile.Emit.Emit.regSigL fmt ldConst k ro

  HypI : FunP → VIns ℕ → VCode ℕ → Env → Mem → FlatState → Set
  HypI P (vop s as rs)      c e m fs = (∀ {ws} → gets e as ≡ just ws → CVS.AnsEx P s ws m)
                                       -- the words decode at the register shape (no arch part: the register SigOp's, the compare's)
                                       × (RShape s ≡ true → ∀ {ws} → gets e as ≡ just ws → CRX.RegIn P s ws)
  HypI P (vcall fn as rs)   c e m fs = ∀ {ws} → gets e as ≡ just ws → CC.Callee P (e-fn fn) ws rs
  -- a top call, a push, a pop: the function bare, no frame; the one called too (`Bare`)
  HypI P (vcallt fn as rs)  c e m fs = FunP.FR P ≡ 0 × (∀ {F} → findFn VP (e-fn fn) ≡ just F → fr F ≡ 0) × (∀ {ws} → gets e as ≡ just ws → CC.Callee P (e-fn fn) ws rs)
  HypI P (vpush s)          c e m fs = FunP.FR P ≡ 0
  HypI P (vpop d)           c e m fs = FunP.FR P ≡ 0
  HypI P (vpushz p j)       c e m fs = FunP.FR P ≡ 0
  HypI P (vkeep s)          c e m fs = FunP.FR P ≡ 0
  -- (D652) a load the emission fuses into the register SigOp after it: the pair's residue (none before a branch)
  HypI P (vld h p j)        c e m fs = CFu.seqI P (vld h p j) c ≡ false → CFz.FzEx P e m h p j c
  -- (plan 0.159) a literal the emission folds into the SigOp after it, as its immediate: the SigOp's words decode
  HypI P (vlit {int} d (+ n)) c e m fs = CFu.seqI P (vlit {b = int} d (+ n)) c ≡ false → CFz.LitEx P e d n c
  HypI P (vcallc x w as rs) c e m fs =
    Σ _ λ hl → Σ _ λ ℓ → e x ≡ just (SV-Ptr (AtDynamic hl)) × 1 ≤ w
    × LocState.heapMem (FlatState.floc fs) (offsetHL hl w) ≡ just (SV-Code ℓ)
    × ExecFinal.in-block? {FS} (AllocState.block-size (FlatState.falloc fs)) (AtDynamic (offsetHL hl (w Data.Nat.∸ 1))) ≡ true
    × (∀ {ws} → gets e as ≡ just ws → CC.Callee P (e-thunk ℓ) ws rs)
  {-# CATCHALL #-}
  HypI P i                  c e m fs = ⊤

  -- ★ … of which a push instruction's are the VCode state's own: its function has no frame, nor has the one a top call calls
  record Bare (σ : VState) : Set where
    field
      frame0 : ∀ {i c} → VState.code σ ≡ i ⨾ c → kindC (i ⨾ c) ≡ words → vopI i ≡ false → VState.frame σ ≡ 0
      top0   : ∀ {g as rs c} → VState.code σ ≡ vcallt g as rs ⨾ c → VState.frame σ ≡ 0 × (∀ {F} → findFn VP (e-fn g) ≡ just F → fr F ≡ 0)

  -- ★ … which instructions assume something (the one enumeration: `HypI` by this view)
  data HypV : VIns ℕ → Set where
    hv-op    : ∀ {s as rs} → HypV (vop s as rs)
    hv-call  : ∀ {g as rs} → HypV (vcall g as rs)
    hv-callt : ∀ {g as rs} → HypV (vcallt g as rs)
    hv-callc : ∀ {x w as rs} → HypV (vcallc x w as rs)
    hv-ld    : ∀ {h p j} → HypV (vld h p j)
    hv-lit   : ∀ {d n} → HypV (vlit {b = int} d (+ n))
    hv-bare  : ∀ {i} → vopI i ≡ false → (∀ c → kindC (i ⨾ c) ≡ words) → (∀ {P c e m fs} → FunP.FR P ≡ 0 → HypI P i c e m fs) → HypV i
    hv-no    : ∀ {i} → (∀ {P c e m fs} → HypI P i c e m fs) → HypV i

  hypV : ∀ i → HypV i
  hypV (vop s as rs)           = hv-op
  hypV (vcall g as rs)         = hv-call
  hypV (vcallc x w as rs)      = hv-callc
  hypV (vld h p j)             = hv-ld
  hypV (vlit {int} d (+ n))    = hv-lit
  hypV (vlit {int} d -[1+ n ]) = hv-no tt
  hypV (vlit {float} d v)      = hv-no tt
  hypV (vmov d s)              = hv-no tt
  hypV (vst p j s)             = hv-no tt
  hypV (vaddr d p j)           = hv-no tt
  hypV (valloc d j)            = hv-no tt
  hypV (vfree p j)             = hv-no tt
  hypV (vfreec f l j)          = hv-no tt
  hypV (vtag d t)              = hv-no tt
  hypV (vcode d ℓ)             = hv-no tt
  hypV (vnz d s)               = hv-no tt
  hypV (vz d s)                = hv-no tt
  hypV (vpush s)               = hv-bare refl (λ _ → refl) (λ z → z)
  hypV (vpop d)                = hv-bare refl (λ _ → refl) (λ z → z)
  hypV (vpushz p j)            = hv-bare refl (λ _ → refl) (λ z → z)
  hypV (vkeep s)               = hv-bare refl (λ _ → refl) (λ z → z)
  hypV (vcallt f as rs)        = hv-callt
  hypV (vtake d j)             = hv-no tt
  hypV (vgive s j)             = hv-no tt
  hypV (vbump d j)             = hv-no tt
  hypV (vbumpt d j)            = hv-no tt
  hypV vfits                   = hv-no tt
  hypV (vroom n)               = hv-no tt

  -- ★ (D649) a segment: from a state to a related state
  open import Once.LinCore.VCode.Emit.Landing fmt {FS} ldConst fr k ro H using (Landed)
  ArmSeg : VState → FlatState → Set
  ArmSeg σ fs = Seg {FS} ldConst fr VP image Rel (Landed VP image) σ fs

  Hyp : ∀ {σ fs} → Live σ fs → Set
  Hyp {vstate frm bl (i ⨾ c) e m st} {fs} L = HypI (Live.P L) i c e m fs
  Hyp {vstate frm bl (jmp l as) e m st} L = ⊤
  Hyp {vstate frm bl (brt t l₀ a₀ l₁ a₁) e m st} L = ⊤

  Hyp {vstate frm bl (ret xs) e m []} L = ⊤
  Hyp {vstate frm bl (ret xs) e m (sp ∷ st)} L = ⊤
  Hyp {vstate frm bl leave e m st} L = ⊤

  -- (D587) the buffer's needs, from the placed code (its function's buffer within the reserved one)
  open Once.LinCore.VCode.Emit.Placed.Sizes fmt ldConst k ro using (buf-suffix; buf-head; entry-buf; block-buf; buf-pos; code-buf; ins-buf)
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (sizeC; bufI)

  codeB : ∀ {σ fs} (L : Live σ fs) → proj₂ (sizeC (VState.code σ)) Data.Nat.≤ FunP.B (Live.P L)
  codeB L = Data.Nat.Properties.≤-trans (code-buf (FunP.fn (Live.P L)) (proj₂ (Live.place L))) (FunP.fnbuf (Live.P L))

  -- (D600) a branch's arm, from the function's checks: its block found and placed (FunP.tgts, FunP.blk), its arguments
  -- defined (the run's definedness), within the buffer
  -- a jump's target block, from the function's checks
  tgtB : ∀ {σ fs} (L : Live σ fs) l as → Once.LinCore.VCode.Check.Soundness.tgtOK fmt (VFun.blocks (FunP.fn (Live.P L))) l as ≡ true → VBlock ℕ
  tgtB L l as tq = proj₁ (Once.LinCore.VCode.Check.Soundness.tgt-at fmt (VFun.blocks (FunP.fn (Live.P L))) l as tq)

  tgtQ : ∀ {frm bl c e m st fs} (L : Live (vstate frm bl c e m st) fs) l as tq → blockAt bl l ≡ just (tgtB L l as tq)
  tgtQ L l as tq =
    trans (cong (λ bs → blockAt bs l) (proj₁ (Live.place L)))
      (trans (Once.LinCore.VCode.Check.Soundness.blockAt-eq fmt {FS} Data.Nat._≟_ ldConst fr (VFun.blocks (FunP.fn (Live.P L))) l)
        (proj₁ (proj₂ (Once.LinCore.VCode.Check.Soundness.tgt-at fmt (VFun.blocks (FunP.fn (Live.P L))) l as tq))))

  -- (plan 0.159) an arm under any environment whose names `D` are defined (the branch's own; past a tag, D802)
  armEnv : ∀ {frm bl c e m st fs} (L : Live (vstate frm bl c e m st) fs) (e′ : Env) (D : List ℕ) → CJ.Defined (Live.P L) e′ D → ∀ l as
         → (tq : Once.LinCore.VCode.Check.Soundness.tgtOK fmt (VFun.blocks (FunP.fn (Live.P L))) l as ≡ true)
         → Once.LinCore.VCode.Compile.Check.Defd.jumpD fmt (FunP.LI (Live.P L)) (FunP.Pm (Live.P L)) D l as ≡ true
         → length as Data.Nat.≤ FunP.B (Live.P L) → CBK.Arm (Live.P L) bl e′ l as
  armEnv {bl = bl} L e′ D dfn l as tq jq lb =
    let P  = Live.P L
        bF = proj₁ (Live.place L)
        t  = Once.LinCore.VCode.Check.Soundness.tgt-at fmt (VFun.blocks (FunP.fn P)) l as tq
        b  = proj₁ t
        bq : blockAt bl l ≡ just b
        bq = tgtQ L l as tq
        G  = gets-total e′ as (λ n mn → dfn n
               (Once.LinCore.VCode.Emit.Jump.subN-mem fmt {FS} n as D
                 (Once.LinCore.VCode.Check.Soundness.∧-l fmt {Once.LinCore.VCode.Compile.Check.subN fmt as D} jq) mn))
    in record { blk = b ; wds = proj₁ G ; bq = bq ; g = proj₂ G
              ; BA = FunP.blk P l (subst (λ bs → blockAt bs l ≡ just b) bF bq) ; lp = proj₂ (proj₂ t) ; lb = lb }

  armOf : ∀ {t l₀ a₀ l₁ a₁ frm bl e m st fs} (L : Live (vstate frm bl (brt t l₀ a₀ l₁ a₁) e m st) fs) l as
        → (tq : Once.LinCore.VCode.Check.Soundness.tgtOK fmt (VFun.blocks (FunP.fn (Live.P L))) l as ≡ true)
        → Once.LinCore.VCode.Compile.Check.Defd.jumpD fmt (FunP.LI (Live.P L)) (FunP.Pm (Live.P L)) (CJ.Run.D {Live.P L} (Live.run L)) l as ≡ true
        → length as Data.Nat.≤ FunP.B (Live.P L) → CBK.Arm (Live.P L) bl e l as
  armOf {e = e} L l as tq jq lb = armEnv L e (CJ.Run.D {Live.P L} (Live.run L)) (CJ.Run.dfn {Live.P L} (Live.run L)) l as tq jq lb

  private
    fetch-++ : ∀ (xs ys : AbstractTrace) j → FlatMachine.fetch {FS} (xs ++ ys) (length xs + j) ≡ FlatMachine.fetch {FS} ys j
    fetch-++ []       ys j = refl
    fetch-++ (x ∷ xs) ys j = fetch-++ xs ys j

  -- (D602) the branch's own stub: the scan for its label lands where the label stands (the label once in the image: FunP.labU)
  brtLab : ∀ {σ fs} (L : Live σ fs) → ∀ p
         → FlatMachine.fetch {FS} image p ≡ just (instr-ctrl (c-label (CE.lab (Live.P L) (CJ.Run.lab {Live.P L} (Live.run L)))))
         → FlatMachine.find-label {FS} image (CE.lab (Live.P L) (CJ.Run.lab {Live.P L} (Live.run L))) ≡ just p
  brtLab L p fq =
    Once.LinCore.Machine.LabelCount.cnt-find {FS} (CE.lab (Live.P L) (CJ.Run.lab {Live.P L} (Live.run L))) image 0 p
      (FunP.labU (Live.P L) (CJ.Run.lab {Live.P L} (Live.run L))) fq

  insB : ∀ {i c frm bl e m st fs} (L : Live (vstate frm bl (i ⨾ c) e m st) fs) → bufI i Data.Nat.≤ FunP.B (Live.P L)
  insB {i} {c} L = Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m⊔n (bufI i) (proj₂ (sizeC c))) (codeB L)

  posB : ∀ {σ fs} (L : Live σ fs) → 0 < FunP.B (Live.P L)
  posB L = Data.Nat.Properties.≤-trans (buf-pos (FunP.fn (Live.P L))) (FunP.fnbuf (Live.P L))

  callB : ∀ {i c frm bl e m st fs} (L : Live (vstate frm bl (i ⨾ c) e m st) fs) → ∀ (as rs : List ℕ) → bufI i ≡ length as ⊔ length rs
        → length as Data.Nat.≤ FunP.B (Live.P L)
  callB L as rs q = Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m⊔n (length as) (length rs)) (subst (Data.Nat._≤ _) q (insB L))

  ite0 : ∀ b → (if b then 0 else 0) ≡ 0
  ite0 true  = refl
  ite0 false = refl

  -- a two-step segment's quiet inner state, over abstract states (as a where-fact at the concrete
  -- `vld ⨾ vop` state it unfolded the machine: 73 s)
  qt2 : ∀ {σ τ₁ τ₂ : VState} → stepS VP σ ≡ τ₁ → stepS VP τ₁ ≡ τ₂
      → Obs {FS} ldConst fr (locOf {FS} ldConst fr τ₁) ≡ Obs {FS} ldConst fr (locOf {FS} ldConst fr τ₂)
      → ∀ i → i < 1 → Obs {FS} ldConst fr (locOf {FS} ldConst fr (stepsS VP (suc i) σ))
                      ≡ Obs {FS} ldConst fr (locOf {FS} ldConst fr (stepsS VP 2 σ))
  qt2 {σ} s₁ s₂ ob zero _ = trans (cong (λ z → Obs {FS} ldConst fr (locOf {FS} ldConst fr z)) s₁)
                              (trans ob (cong (λ z → Obs {FS} ldConst fr (locOf {FS} ldConst fr z)) (sym (trans (cong (stepS VP) s₁) s₂))))
  qt2 s₁ s₂ ob (suc i) (s≤s ())

  -- the register SigOp keeps what is observed (over an abstract memory: at a segment's own state 14 s)
  -- ★ two straight VCode steps, the second one's end observed as its start: a segment
  seg2 : ∀ {σ τ₁ τ₂ : VState} {fs} → stepS VP σ ≡ τ₁ → stepS VP τ₁ ≡ τ₂
       → Obs {FS} ldConst fr (locOf {FS} ldConst fr τ₁) ≡ Obs {FS} ldConst fr (locOf {FS} ldConst fr τ₂)
       → vctrl {FS} ldConst fr σ ≡ 0 → vctrl {FS} ldConst fr τ₁ ≡ 0
       → (Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps image M fs fs′) λ ch → chain-ctrls ch ≡ 0 × Rel τ₂ fs′) → kindC (VState.code σ) ≡ still → kindC (VState.code τ₁) ≡ still → ArmSeg σ fs
  seg2 {σ} refl refl ob v0 v1 (M , fs′ , ch , z , r) k k₁ = record
    { K = 1 ; M = M ; fs′ = fs′ ; ch = ch ; rel = r
    ; ctl = subst (_≤ chain-ctrls ch) (sym (cong₂ (λ u w → u + (w + 0)) v0 v1)) z≤n ; qt = λ j lt → inj₁ (qt2 {σ} refl refl ob j lt)
    ; mv = steady-mv ch (kindC (VState.code σ)) (straight-steady ch z) ; lnd = not-into k ; al = al1 }
    where
      al1 : ∀ j → j < 1 → kindC (VState.code (stepsS VP (suc j) σ)) ≡ still
      al1 zero _ = k₁
      al1 (suc j) (s≤s ())

  -- what is observed of a state
  obV : VState → Data.Bool.Bool × (Data.Bool.Bool × Data.Bool.Bool) × List SigOpEvent
  obV z = Obs {FS} ldConst fr (locOf {FS} ldConst fr z)

  -- ★ three VCode steps, the last one a control step that keeps the memory, the inner states quiet: a segment
  -- (over abstract states, as `qt2`: at the concrete ones the conversion unfolds the machine, D700)
  obs3 : ∀ {σ τ₁ τ₂ : VState} → stepS VP σ ≡ τ₁ → stepS VP (stepS VP σ) ≡ τ₂ → VState.vmem (stepS VP τ₂) ≡ VState.vmem τ₂ → obV τ₁ ≡ obV τ₂
       → ∀ j → j < 2 → obV (stepsS VP (suc j) σ) ≡ obV (stepsS VP 3 σ)
  obs3 {σ} refl refl k o zero          _ = trans o (sym (cong (λ q → Obs {FS} ldConst fr (Mem.loc q)) k))
  obs3 {σ} refl refl k o (suc zero)    _ = sym (cong (λ q → Obs {FS} ldConst fr (Mem.loc q)) k)
  obs3 {σ} refl refl k o (suc (suc j)) (s≤s (s≤s ()))

  -- … its first state observed as its last
  obs0 : ∀ {σ τ₁ τ₂ : VState} → stepS VP σ ≡ τ₁ → stepS VP (stepS VP σ) ≡ τ₂ → VState.vmem (stepS VP τ₂) ≡ VState.vmem τ₂ → obV τ₁ ≡ obV τ₂
       → obV σ ≡ obV τ₁ → obV σ ≡ obV (stepsS VP 3 σ)
  obs0 {σ} {τ₁} s₁ s₂ k o o₀ = trans o₀ (trans (sym (cong obV s₁)) (obs3 {σ} s₁ s₂ k o 0 (s≤s z≤n)))

  ctl3 : ∀ {σ τ₁ τ₂ : VState} → stepS VP σ ≡ τ₁ → stepS VP (stepS VP σ) ≡ τ₂
       → vctrl {FS} ldConst fr σ ≡ 0 → vctrl {FS} ldConst fr τ₁ ≡ 0 → vctrl {FS} ldConst fr τ₂ ≤ 1 → vctrls {FS} ldConst fr VP 3 σ ≤ 1
  ctl3 {σ} refl refl v0 v1 v2 =
    subst (_≤ 1) (sym (cong₂ (λ u w → u + (w + (vctrl {FS} ldConst fr (stepS VP (stepS VP σ)) + 0))) v0 v1))
      (subst (_≤ 1) (sym (Data.Nat.Properties.+-identityʳ (vctrl {FS} ldConst fr (stepS VP (stepS VP σ))))) v2)

  seg3 : ∀ {σ τ₁ τ₂ : VState} {fs} → stepS VP σ ≡ τ₁ → stepS VP (stepS VP σ) ≡ τ₂ → VState.vmem (stepS VP τ₂) ≡ VState.vmem τ₂ → obV τ₁ ≡ obV τ₂
       → vctrl {FS} ldConst fr σ ≡ 0 → vctrl {FS} ldConst fr τ₁ ≡ 0 → vctrl {FS} ldConst fr τ₂ ≤ 1
       → (Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps image M fs fs′) λ ch → Rel (stepS VP (stepS VP (stepS VP σ))) fs′ × Turn ch)
       → kindC (VState.code σ) ≡ still → kindC (VState.code τ₁) ≡ still → kindC (VState.code τ₂) ≡ still → ArmSeg σ fs
  seg3 {σ} s₁ s₂ k o v0 v1 v2 (M , fs′ , ch , r , c) kd k₁ k₂ = record
    { K = 2 ; M = M ; fs′ = fs′ ; ch = ch ; rel = r
    ; ctl = Data.Nat.Properties.≤-trans (ctl3 {σ} s₁ s₂ v0 v1 v2) (proj₁ c) ; qt = λ j lt → inj₁ (obs3 {σ} s₁ s₂ k o j lt)
    ; mv = steady-mv ch (kindC (VState.code σ)) (proj₂ c) ; lnd = not-into kd ; al = al2 }
    where
      al2 : ∀ j → j < 2 → kindC (VState.code (stepsS VP (suc j) σ)) ≡ still
      al2 zero          _ = subst (λ τ → kindC (VState.code τ) ≡ still) (sym s₁) k₁
      al2 (suc zero)    _ = subst (λ τ → kindC (VState.code τ) ≡ still) (sym s₂) k₂
      al2 (suc (suc j)) (s≤s (s≤s ()))

  -- ★ a straight step before a segment whose states all show its end, observed as that end too
  consSeg : ∀ {σ₀ σ : VState} {fs} → stepS VP σ₀ ≡ σ → vctrl {FS} ldConst fr σ₀ ≡ 0 → (g : ArmSeg σ fs)
          → (∀ j → j < Seg.K g → obV (stepsS VP (suc j) σ) ≡ obV (stepsS VP (suc (Seg.K g)) σ))
          → obV σ ≡ obV (stepsS VP (suc (Seg.K g)) σ) → kindC (VState.code σ₀) ≡ still → kindC (VState.code σ) ≡ still → ArmSeg σ₀ fs
  consSeg {σ₀} refl z₀ g qi o sy₀ sy = record
    { K = suc (Seg.K g) ; M = Seg.M g ; fs′ = Seg.fs′ g ; ch = Seg.ch g ; rel = Seg.rel g
    ; ctl = subst (λ u → u + vctrls {FS} ldConst fr VP (suc (Seg.K g)) (stepS VP σ₀) ≤ chain-ctrls (Seg.ch g)) (sym z₀) (Seg.ctl g)
    ; qt = λ j lt → inj₁ (q j lt) ; mv = steady-mv (Seg.ch g) (kindC (VState.code σ₀)) (subst (λ u → Mv u (Seg.ch g)) sy (Seg.mv g)) ; lnd = not-into sy₀ ; al = al′ }
    where
      al′ : ∀ j → j < suc (Seg.K g) → kindC (VState.code (stepsS VP (suc j) σ₀)) ≡ still
      al′ zero    _        = sy
      al′ (suc j) (s≤s lt) = Seg.al g j lt
      q : ∀ j → j < suc (Seg.K g) → obV (stepsS VP (suc j) σ₀) ≡ obV (stepsS VP (suc (suc (Seg.K g))) σ₀)
      q zero    _        = o
      q (suc j) (s≤s lt) = qi j lt
