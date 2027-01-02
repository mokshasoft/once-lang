-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

{-# OPTIONS --guardedness #-}

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.FusedTag — plan 0.159: the comparison kept as a tag (`VCode.Emit.View`'s `v-tag`), a
-- segment of the relation: `VCode.Emit.CompareTag`'s two VCode steps at a related state, with the facts only the
-- program gives (the residues of both comparisons, the 0/1 word and the literal dead past their one use) and the
-- frames and the placement kept. `VCode.Emit.Fusions` picks it.
------------------------------------------------------------------------

import Once.Spec.Name
open import Data.Nat using (ℕ; suc; _≤_; _<_; z≤n; s≤s; _≡ᵇ_)
open import Data.Bool using (Bool; true; false; _∧_; _∨_; if_then_else_)
open import Data.List using (List; []; _∷_; _++_; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.All.Properties using (++⁺; ++⁻ˡ)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁)
open import Data.Unit.Base using (tt)
open import Data.Integer using (+_)
import Data.Nat
import Once.LinCore.VCode.Emit.Op
import Data.Nat.Properties
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine; litsOf)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open import Once.Adequacy.FlatEvents using (module FlatEventTrace)
open import Once.SigOp.Info using (SigOpInfo; module SigOpInfo)
open import Once.LinCore.Core.FlatTypes using (Base; Lit; int)

module Once.LinCore.VCode.Emit.FusedTag (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

import Once.LinCore.VCode.Emit.Placed
open import Once.LinCore.VCode.Emit.StepKind using (still)
open import Once.LinCore.VCode.Emit.StepSimulation fmt ans bw using (kindC)
import Once.LinCore.VCode.Check.Soundness
import Once.LinCore.VCode.Emit.Segment
import Once.LinCore.VCode.Compile.Emit
open import Once.LinCore.Core.Syntax fmt using (Sig; module Sig)
open import Once.LinCore.VCode.Syntax fmt using (module Step; module Machine; VFun; module VFun; VIns; VCode; vlit; vop; vnz; vz; _⨾_)
open import Once.LinCore.VCode.Layers fmt ans bw using (vctrl)
open import Once.LinCore.VCode.Compile.Alloc fmt using (memN; useI; none; module Walk)
open import Once.LinCore.VCode.Emit.SuspendedCallers fmt using (module Calls)
open import Once.LinCore.VCode.Emit.Assemble fmt using (module Assemble; module RunFrames; gets-total)
open import Once.LinCore.VCode.Emit.AssembleWords fmt using (module AssembleOp)
open import Once.LinCore.VCode.Emit.AssembleLit fmt using (module AssembleLitJ)
open import Once.LinCore.VCode.Compile.Check fmt using (subN)
open import Once.LinCore.VCode.Emit.Jump fmt using (subN-mem)
open import Once.LinCore.VCode.Emit.CmpSeg fmt using (module CmpSegJ)
open import Once.LinCore.VCode.Emit.CompareTag fmt using (module JointTagOp)
open import Once.LinCore.VCode.Emit.OnceDead fmt using (self; module OnceDeadJ)
open import Once.LinCore.VCode.Emit.RegisterResidue fmt using (Inst; module Inst)
open import Once.LinCore.VCode.Emit.RegisterSigop fmt using (module RegAns)
open import Once.LinCore.VCode.Emit.Frames using (Free; FreeB; free-run; freeB-run; NoPtrStore)
open import Once.LinCore.VCode.Emit.PushedStack fmt using (module VStack)
open import Once.LinCore.VCode.Emit.Straight using (runS)

private
  ∧-l = Once.LinCore.VCode.Check.Soundness.∧-l fmt
  ∧-r = Once.LinCore.VCode.Check.Soundness.∧-r fmt

module FusedTags {FS : FrameSemantics} (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (VP : List (VFun ℕ))
                 (k : ℕ) (ro : RegOps) (H : Once.Spec.Name.CanonicalName → ℕ) (image : AbstractTrace) (I : Inst {FS} ro) where
  open FlatMachine {FS} using (FlatState; present)
  open FlatStepsAPI {FS} using (FlatSteps)
  open FlatEventTrace {FS} using (chain-ctrls)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; module Mem; Env; gets; set)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; stepsS)
  open Calls {FS} ldConst fr VP k ro H image using (FunP; module FunP; OwnP)
  open Assemble {FS} ldConst fr VP k ro H image using (Live; module Live; Rel; lift; past₂; after; LitC; module CE; module CFu; module CJ; kept0-run)
  open VStack {FS} ldConst using (Keep0)
  open AssembleOp {FS} ldConst fr VP k ro H image using (rk-by; module CRS; module CRX; module CFz)
  open RunFrames {FS} ldConst fr VP k ro H image using (frames-run)
  open AssembleLitJ {FS} ldConst fr VP k ro H image using (inlL-ops; ne-B; module LitStep)
  open CmpSegJ {FS} ldConst fr VP k ro H image using (RShape; module CI)
  open Once.LinCore.VCode.Emit.Segment.Segments fmt ans bw {FS} ldConst fr VP k ro H image I using (ArmSeg; seg2; consSeg; qt2; obV; ite0)
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (sizeC; bufI)
  private
    module OD = OnceDeadJ {FS} ldConst fr VP k ro H image using (dead-past)
  module CT (P : FunP) = JointTagOp {FS} ldConst fr VP k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P) (FunP.LI P) (FunP.Pm P) (FunP.ps P) (FunP.nb P) image (FunP.FR P) (FunP.Bl P) (FunP.gpfit P) (FunP.slfit P)

  -- a straight step, then two more: a segment, over abstract states (as `Segment.seg2`)
  segL2 : ∀ {σ₀ σ τ₁ τ₂ : VState} {fs} → stepS VP σ₀ ≡ σ → stepS VP σ ≡ τ₁ → stepS VP τ₁ ≡ τ₂ → obV σ ≡ obV τ₁ → obV τ₁ ≡ obV τ₂
        → vctrl {FS} ldConst fr σ₀ ≡ 0 → vctrl {FS} ldConst fr σ ≡ 0 → vctrl {FS} ldConst fr τ₁ ≡ 0
        → (Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps image M fs fs′) λ ch → chain-ctrls ch ≡ 0 × Rel τ₂ fs′)
        → kindC (VState.code σ₀) ≡ still → kindC (VState.code σ) ≡ still → kindC (VState.code τ₁) ≡ still → ArmSeg σ₀ fs
  segL2 {σ = σ} s₀ refl refl o₀ ob zl v0 v1 r sy₀ sy sy₁ = consSeg s₀ zl (seg2 {σ} refl refl ob v0 v1 r sy sy₁) (qt2 {σ} refl refl ob) (trans o₀ ob) sy₀ sy

  -- ★ the segment from the SigOp, its operands found by `mf`, at any running state `L` of the frame
  module TagS {frm bl c₀ e₀ m₀ st fs} (L : Live (vstate frm bl c₀ e₀ m₀ st) fs)
              {mf : ℕ → CE.Mem′ (Live.P L)} {s as a t a′ z T c s′ cc ars e m} {ws : List (StoredValue FS)}
              (posS : Once.LinCore.VCode.Emit.Placed.Pos fmt (FunP.fn (Live.P L)) (vop s as (a ∷ []) ⨾ T ⨾ c))
              (In : CT.OpIn (Live.P L) mf s as a (T ⨾ c) c e m fs ws (CFu.tagT (Live.P L) s′ as t cc ars))
              (TI : CFu.TagI (Live.P L) t a′ z T) (tq : CE.tagS (Live.P L) z s a t a′ ≡ just s′)
              (rg : CRS.E.regSigL (Live.P L) s′ (CE.litsM (Live.P L) mf as) ≡ true)
              (oe : CE.opRegs (Live.P L) mf (CE.spillFor (Live.P L) s′ (CE.litsM (Live.P L) mf as)) as ≡ just (cc , ars))
              (g : gets e as ≡ just ws) (am : Mem.alloc m ≡ Mem.alloc m₀)
              (RI : RShape s ≡ true → CRX.RegIn (Live.P L) s ws)
              -- (plan 0.159 arm 2) the relation's memory to the segment's: the stack kept
              (k₀ : Keep0 m₀ m) where
    P   = Live.P L
    si  = Sig.info s
    si′ = Sig.info s′
    TV  = CT.tag-inv P z s a t a′ tq
    vr  = CT.OpIn.vruns {P} In

    shp : RShape s ≡ true
    shp = CI.cmp-reg P (SigOpInfo.name si) (SigOpInfo.sem si) (SigOpInfo.baseA si) (SigOpInfo.conB si) _ (proj₁ (proj₂ (proj₂ (proj₂ (proj₂ TV)))))
    la : length as ≤ FunP.B P
    la = Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m+n (length as) 1)
           (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m⊔n (bufI (vop s as (a ∷ []))) (proj₂ (sizeC (T ⨾ c))))
             (Data.Nat.Properties.≤-trans (Once.LinCore.VCode.Emit.Placed.Sizes.code-buf fmt ldConst k ro (FunP.fn P) posS) (FunP.fnbuf P)))
    X : RegAns.RegD ldConst s ws
    X = RI shp
    pw : Step.pureW {FS} {ℕ} Data.Nat._≟_ ldConst s ≡ true
    pw = trans (sym (Once.LinCore.VCode.Emit.Op.Kinds.shape-eq fmt {FS} ldConst k ro s)) shp
    rs : FrameSemantics.fs-rsig FS si′ (litsOf ars) ≡ true
    rs = Inst.inl I si′ (litsOf ars) (trans (cong (RegOps.inline ro si′ ∨_) (inlL-ops I si′ P mf _ as oe))
                                            (∧-l {CRS.E.inlOp P si′ ∨ RegOps.inlineL ro si′ (CE.litsM P mf as)} rg))

    -- the flag moves no frame
    T-still : ∀ {z′ T′} → CFu.TagI P t a′ z′ T′ → kindC (T′ ⨾ c) ≡ still
    T-still CFu.t-nz = refl
    T-still CFu.t-z  = refl

    -- the 0/1 word read by the flag alone
    usT : ∀ {z′ T′} → CFu.TagI P t a′ z′ T′ → memN a (useI T′) ≡ true
    usT CFu.t-nz = subst (λ y → memN a (y ∷ []) ≡ true) (proj₁ TV) (self {FS} a)
    usT CFu.t-z  = subst (λ y → memN a (y ∷ []) ≡ true) (proj₁ TV) (self {FS} a)
    dead : memN a (proj₁ (Walk.walk none (FunP.LI P) (FunP.Pm P) c)) ≡ false
    dead = OD.dead-past P (proj₁ (proj₂ TV)) posS (self {FS} a) (usT TI)

    module TA = CT.TagAt P frm bl st In TI tq oe g pw X rs (rk-by I si′ P mf _ as oe) dead using (Kp; chR; e₁; m₁; run₂; s₁; s₂; t₀; σ₀; σ₁; σ₂)

    -- the frames kept
    Fr : All (Free {FS}) TA.t₀
    Fr = ++⁺ (CRS.vopR-allM P {Free {FS}} (λ _ _ _ _ → tt) (λ _ _ _ _ _ → tt) mf s′ as t cc ars (λ _ _ → tt) oe) ((λ _ _ → tt) ∷ [])
    FB : All (FreeB {FS} (FunP.B P)) TA.t₀
    FB = ++⁺ (CRS.vopR-allM P {FreeB {FS} (FunP.B P)} (λ _ _ _ _ → tt) (λ _ _ _ _ _ → tt) mf s′ as t cc ars (λ _ _ → ne-B (FunP.B P) (FunP.col P t)) oe) ((λ _ _ → tt) ∷ [])
    frames′ = frames-run TA.t₀ TA.Kp (++⁻ˡ TA.t₀ (CT.OpIn.bel {P} In)) (free-run TA.t₀ Fr fs) (freeB-run (FunP.B P) TA.t₀ FB fs) (Live.frames L)
    tagAfter : ∀ {z T} → CFu.TagI P t a′ z T → OwnP P (just T) c
    tagAfter CFu.t-nz = after P (just (vnz t a′)) (λ _ _ _ → refl) c
    tagAfter CFu.t-z  = after P (just (vz t a′)) (λ _ _ _ → refl) c
    R : Rel TA.σ₂ (runS {FS} TA.t₀ fs)
    R = lift L (inj₁ TA.run₂) frames′ refl (past₂ P {bl} {vop s as (a ∷ [])} {T} {frm = frm} {e} {m} (proj₁ (Live.place L)) posS (tagAfter TI))
          (kept0-run {σ′ = TA.σ₂} L TA.t₀ TA.Kp
             (++⁺ (CRS.vopR-allM P {NoPtrStore {FS}} (λ _ _ → tt) (λ _ _ _ → tt) mf s′ as t cc ars tt oe) (tt ∷ []))
             (++⁻ˡ TA.t₀ (CT.OpIn.bel {P} In)) k₀)

    z₀ : vctrl {FS} ldConst fr TA.σ₀ ≡ 0
    z₀ = ite0 (LocState.halted (Mem.loc m))
    z₁ : ∀ {z′ T′} → CFu.TagI P t a′ z′ T′ → vctrl {FS} ldConst fr (vstate frm bl (T′ ⨾ c) TA.e₁ TA.m₁ st) ≡ 0
    z₁ CFu.t-nz = ite0 (LocState.halted (Mem.loc TA.m₁))
    z₁ CFu.t-z  = ite0 (LocState.halted (Mem.loc TA.m₁))
    -- the flag writes registers alone; the SigOp nothing observed
    ob₁ : obV TA.σ₁ ≡ obV TA.σ₂
    ob₁ = refl
    ob₀ : obV TA.σ₀ ≡ obV TA.σ₁
    ob₀ = refl

    seg : ArmSeg TA.σ₀ fs
    seg = seg2 {TA.σ₀} {TA.σ₁} {TA.σ₂} TA.s₁ TA.s₂ ob₁ z₀ (z₁ TI) (proj₁ TA.chR , _ , proj₁ (proj₂ TA.chR) , proj₂ (proj₂ TA.chR) , R) refl (T-still TI)

    -- … after a literal's step to it
    segL : ∀ {σ} → stepS VP σ ≡ TA.σ₀ → vctrl {FS} ldConst fr σ ≡ 0 → kindC (VState.code σ) ≡ still → ArmSeg σ fs
    segL {σ} s₀ zl k = segL2 {σ} {TA.σ₀} {TA.σ₁} {TA.σ₂} s₀ TA.s₁ TA.s₂ ob₀ ob₁ zl z₀ (z₁ TI) (proj₁ TA.chR , _ , proj₁ (proj₂ TA.chR) , proj₂ (proj₂ TA.chR) , R) k refl (T-still TI)

  -- ★ the comparison's segment at its own state
  tagRSeg : ∀ {s as a t a′ z T c s′ cc ars frm bl e m st fs} (L : Live (vstate frm bl (vop s as (a ∷ []) ⨾ T ⨾ c) e m st) fs)
          → CFu.TagI (Live.P L) t a′ z T → CE.tagS (Live.P L) z s a t a′ ≡ just s′
          → CRS.E.regSigL (Live.P L) s′ (CE.litsM (Live.P L) (CE.noMem (Live.P L)) as) ≡ true
          → CE.opRegs (Live.P L) (CE.noMem (Live.P L)) (CE.spillFor (Live.P L) s′ (CE.litsM (Live.P L) (CE.noMem (Live.P L)) as)) as ≡ just (cc , ars)
          → CT.FoldT (Live.P L) (vop s as (a ∷ [])) (T ⨾ c) (CFu.tagT (Live.P L) s′ as t cc ars) c
          → (RShape s ≡ true → ∀ {ws} → gets e as ≡ just ws → CRX.RegIn (Live.P L) s ws)
          → ArmSeg (vstate frm bl (vop s as (a ∷ []) ⨾ T ⨾ c) e m st) fs
  tagRSeg {as = as} {e = e} L TI tq rg oe E RI =
    TagS.seg L (proj₂ (Live.place L)) (CT.ofRun P Rn E (proj₂ G)) TI tq rg oe (proj₂ G) refl (λ q → RI q (proj₂ G)) (λ g′ → refl)
    where
      P  = Live.P L
      Rn = Live.run L
      G  = gets-total {ldConst = ldConst} e as (λ n mn → CJ.Run.dfn {P} Rn n
             (subN-mem {FS} n as (CJ.Run.D {P} Rn) (∧-l {subN as (CJ.Run.D {P} Rn)} (CJ.Run.defd {P} Rn)) mn))

  module _ (lc : LitC) where
    -- ★ … after the literal folded into it: three VCode steps (K = 2)
    tagLSeg : ∀ {d n s as a t a′ z T c s′ cc ars frm bl e m st fs}
              (L : Live (vstate frm bl (vlit {b = int} d (+ n) ⨾ vop s as (a ∷ []) ⨾ T ⨾ c) e m st) fs)
            → CFu.litOk (Live.P L) d n as ≡ true
            → CFu.TagI (Live.P L) t a′ z T → CE.tagS (Live.P L) z s a t a′ ≡ just s′
            → CRS.E.regSigL (Live.P L) s′ (CE.litsM (Live.P L) (CE.atH (Live.P L) d (ro-lit n)) as) ≡ true
            → CE.opRegs (Live.P L) (CE.atH (Live.P L) d (ro-lit n)) (CE.spillFor (Live.P L) s′ (CE.litsM (Live.P L) (CE.atH (Live.P L) d (ro-lit n)) as)) as ≡ just (cc , ars)
            → CT.FoldT (Live.P L) (vlit {b = int} d (+ n)) (vop s as (a ∷ []) ⨾ T ⨾ c) (CFu.tagT (Live.P L) s′ as t cc ars) c
            → CFz.LitEx (Live.P L) e d n (vop s as (a ∷ []) ⨾ T ⨾ c)
            → ArmSeg (vstate frm bl (vlit {b = int} d (+ n) ⨾ vop s as (a ∷ []) ⨾ T ⨾ c) e m st) fs
    tagLSeg {d} {n} {s} {as} {a} {T = T} {c} {frm = frm} {bl} {e} {m} {st} {fs} L cd TI tq rg oe E Z =
      TagS.segL L pos₁ (CT.ofLit P Rn LS.K refl E (proj₂ LS.G) dead) TI tq rg oe (proj₂ LS.G)
        (cong Mem.alloc (CFz.LitAt.mq P d n _ frm bl e m st fs Rn (lc (+ n)) (Inst.immop I))) (λ _ → Z (proj₂ LS.G)) LS.k0
        (CFz.Known.k-step {P} LS.K frm bl (vop s as (a ∷ []) ⨾ T ⨾ c) st) (ite0 (LocState.halted (Mem.loc m))) refl
      where
        P  = Live.P L
        Rn = Live.run L
        module LS = LitStep I lc L using (G; K; k0)
        pos  = proj₂ (Live.place L)
        pos₁ = Once.LinCore.VCode.Emit.Placed.pos-tail fmt {ℕ} {FunP.fn P} {vlit {b = int} d (+ n)} {vop s as (a ∷ []) ⨾ T ⨾ c} pos
        dead : memN d (proj₁ (Walk.walk none (FunP.LI P) (FunP.Pm P) (T ⨾ c))) ≡ false
        dead = OD.dead-past P (∧-l {CE.once P d} cd) pos (self {FS} d) (∧-l {memN d as} (∧-r {CE.once P d} cd))
