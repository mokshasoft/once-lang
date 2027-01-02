-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

{-# OPTIONS --guardedness #-}

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.AssembleCmp — plan 0.159 (plan 0.165 C1): the compare-and-branch segment
-- (`VCode.Emit.CmpBranch`) at the relation: its three VCode steps against the flat stretch, the frames
-- below kept (the loads' straight run, the arm's moves, the pc's move), the running function's frame,
-- stack and placement kept (the SigOp's and the flag's steps, then the branch's jump).
-- The state crosses from CmpAt.σ to the literal once, by refl at the VState level (σq): comparing the two
-- spellings under three stepS forces their reduction (D700).
-- The running state `L` is any of the same frame and stack: the SigOp's own, or the state at a literal folded
-- into the comparison (`VCode.Emit.CmpLit`), the flat machine there not yet moved.
------------------------------------------------------------------------

import Once.Spec.Name
open import Data.Nat using (ℕ; suc; _<ᵇ_; _≤_; _<_; _≡ᵇ_)
open import Data.Bool using (Bool; true; false; _∧_; not; if_then_else_)
open import Data.List using (List; []; _∷_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
import Data.Nat
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; subst; cong; cong₂)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.Arith.CmpOp using (CmpOp)
open import Once.SigOp.Info using (SigOpInfo; module SigOpInfo)
open import Once.LinCore.Core.FlatTypes using (Lit)

module Once.LinCore.VCode.Emit.AssembleCmp (fmt : TargetNum) {FS : FrameSemantics} where

import Once.LinCore.VCode.Emit.Placed
import Once.LinCore.VCode.Compile.Check
open import Once.LinCore.Core.Syntax fmt using (Sig; module Sig)
open import Once.LinCore.VCode.Syntax fmt using (module Step; module Machine; VFun; VBlock; vop; vnz; brt; _⨾_)
open import Once.LinCore.VCode.Compile.Alloc fmt using (memN; none; module Walk)
open import Once.LinCore.VCode.Emit.SuspendedCallers fmt {FS} using (module Calls)
open import Once.LinCore.VCode.Emit.Assemble fmt {FS} using (module Assemble)
open import Once.LinCore.VCode.Emit.AssembleCtrl fmt {FS} using (module AssembleJmp; module AssembleBrt)
open import Once.LinCore.VCode.Emit.PushedStack fmt {FS} using (module VStack)
open import Once.LinCore.VCode.Emit.CmpBranch fmt {FS} using (module JointCmpJ)
open import Once.LinCore.VCode.Emit.BranchAny fmt {FS} using (module JointBrK)
open import Once.LinCore.VCode.Emit.RegisterSigop fmt {FS} using (module RegAns)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open FlatStepsAPI {FS} using (FlatSteps)
open import Once.LinCore.VCode.Emit.Steady {FS} using (Turn)
open FlatMachine {FS} using (FlatState)

module AssembleCmpJ (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (VP : List (VFun ℕ)) (k : ℕ) (ro : RegOps) (H : Once.Spec.Name.CanonicalName → ℕ) (image : AbstractTrace) where
  open Assemble ldConst fr VP k ro H image using (Live; module Live; Rel; lift; AtO; stayO; module CE; module CFu; module CJ)
  open AssembleJmp ldConst fr VP k ro H image using (frames-kept; FKc; fkc-kept; fkc-refl; kept-×; kept-of)
  open VStack ldConst using (Keep0; keep0-trans; nz-k0)
  open AssembleBrt ldConst fr VP k ro H image using (SF; jump-SF)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; module Mem; Env; gets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; Susp)
  open Calls ldConst fr VP k ro H image using (FunP; module FunP; Frames; keepsA)
  open RegAns ldConst using (RegD)
  open Once.LinCore.VCode.Emit.Placed.Placed fmt {FS} {ℕ} Data.Nat._≟_ ldConst fr VP using (At; AtS; stayS)
  module CC (P : FunP) = JointCmpJ ldConst fr VP k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P) (FunP.LI P) (FunP.Pm P) (FunP.ps P) (FunP.nb P) image (FunP.FR P) (FunP.Bl P) (FunP.gpfit P) (FunP.slfit P) (FunP.bufit P)
  module CBK (P : FunP) = JointBrK ldConst fr VP k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P) (FunP.LI P) (FunP.Pm P) (FunP.ps P) (FunP.nb P) image (FunP.FR P) (FunP.Bl P) (FunP.gpfit P) (FunP.slfit P) (FunP.bufit P)
  module CW (P : FunP) = Walk none (FunP.LI P) (FunP.Pm P)

  -- ★ what the step reads of the segment: the VCode machine's three states (the comparison's word and the flag
  -- in names the arms do not read, the memory's registers alone changed), the arms' definedness, the flat
  -- stretch against them. A record: the step applies no module at its concrete state (`CmpSeg` then exceeded the heap cap).
  record CmpOut (P : FunP) (σ : VState) (frm : ℕ) (bl : List (VBlock ℕ)) (st : List Susp) (fs : FlatState)
                (t a′ t′ l₀ : ℕ) (a₀ : List ℕ) (l₁ : ℕ) (a₁ : List ℕ) (mL : ℕ) : Set where
    field
      e₁ e₂ : Env
      m₁ m₂ : Mem
      ρ     : Registers FS
      D₂    : List ℕ
      s₁    : stepS VP σ ≡ vstate frm bl (vnz t a′ ⨾ brt t′ l₀ a₀ l₁ a₁) e₁ m₁ st
      s₂    : stepS VP (stepS VP σ) ≡ vstate frm bl (brt t′ l₀ a₀ l₁ a₁) e₂ m₂ st
      m₂q   : Mem.loc m₂ ≡ record (Mem.loc m₁) { regs = ρ }
      -- the SigOp's step keeps what is observed
      quiet : LocState.halted (Mem.loc m₁) ≡ LocState.halted (Mem.loc (VState.vmem σ)) × ending (Mem.loc m₁) ≡ ending (Mem.loc (VState.vmem σ))
              × LocState.ev-log (Mem.loc m₁) ≡ LocState.ev-log (Mem.loc (VState.vmem σ))
      dfn   : CJ.Defined P e₂ D₂
      jd₀   : Once.LinCore.VCode.Compile.Check.Defd.jumpD fmt (FunP.LI P) (FunP.Pm P) D₂ l₀ a₀ ≡ true
      jd₁   : Once.LinCore.VCode.Compile.Check.Defd.jumpD fmt (FunP.LI P) (FunP.Pm P) D₂ l₁ a₁ ≡ true
      -- the jump keeps the memory
      jumpM : CBK.Arm P bl e₂ l₀ a₀ → CBK.Arm P bl e₂ l₁ a₁ → VState.vmem (stepS VP (vstate frm bl (brt t′ l₀ a₀ l₁ a₁) e₂ m₂ st)) ≡ m₂
      result : (∀ p → FlatMachine.fetch {FS} image p ≡ just (instr-ctrl (c-label (CE.lab P mL)))
                → FlatMachine.find-label {FS} image (CE.lab P mL) ≡ just p)
             → CBK.Arm P bl e₂ l₀ a₀ → CBK.Arm P bl e₂ l₁ a₁ → 0 < FunP.B P
             → Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps image M fs fs′) λ ch
               → Rel (stepS VP (stepS VP (stepS VP σ))) fs′ × Turn ch

  -- ★ the comparison cased at once, as one compare-and-branch: three VCode steps, the frames and the placement kept
  module StepCmp {s as a t a′ t′ l₀ a₀ l₁ a₁ frm bl c₀ e₀ m₀ e m st fs}
                 (L : Live (vstate frm bl c₀ e₀ m₀ st) fs)
                 (pl : At (FunP.fn (Live.P L)) (vstate frm bl (vop s as (a ∷ []) ⨾ vnz t a′ ⨾ brt t′ l₀ a₀ l₁ a₁) e m st))
                 (mf : ℕ → CE.Mem′ (Live.P L)) {ws : List (StoredValue FS)} (o : CmpOp) (pre : AbstractTrace) (r : AbstractReg) (x : ROpnd)
                 (Rn : CC.CmpIn (Live.P L) mf s as a t a′ t′ l₀ a₀ l₁ a₁ e m fs ws o pre r x)
                 (oq : CFu.cmpOk (Live.P L) a t a′ t′ ≡ true)
                 (co : CFu.semOf (Live.P L) s ≡ just o)
                 (oe : CE.opRegs (Live.P L) mf (CE.spillRegs (Live.P L)) as ≡ just (pre , ro-reg r ∷ x ∷ []))
                 (g : gets e as ≡ just ws) (pw : Step.pureW {FS} {ℕ} Data.Nat._≟_ ldConst s ≡ true) (X : RegD s ws)
                 (deadA : ∀ b → memN a (CW.jlive (Live.P L) (if b then l₀ else l₁) (if b then a₀ else a₁)) ≡ false)
                 (deadT : ∀ b → memN t (CW.jlive (Live.P L) (if b then l₀ else l₁) (if b then a₀ else a₁)) ≡ false)
                 -- (plan 0.159 arm 2) the relation's memory to the segment's: the stack kept
                 (k₀ : Keep0 m₀ m) where
    P  = Live.P L
    private
      module C = CC.CmpAt P s as a t a′ t′ l₀ a₀ l₁ a₁ frm bl e m st fs mf o pre r x Rn oq co oe g pw X deadA deadT using (D₂; K₂; M₂; cw; dfn; e₁; e₂; jd₀; jd₁; mL; m₁; m₂; m₂q; s₁; s₂; s₃; v; σ; σ₁; σ₂; module Arms)
    σ = vstate frm bl (vop s as (a ∷ []) ⨾ vnz t a′ ⨾ brt t′ l₀ a₀ l₁ a₁) e m st

    fn = FunP.fn P

    -- the placement: two straight steps, then the jump
    a₁′ : AtS fn st C.σ₁
    a₁′ = subst (AtS fn st) C.s₁ (stayS fn σ pl tt)
    a₂′ : AtS fn st C.σ₂
    a₂′ = subst (λ z → AtS fn z C.σ₂) (proj₂ a₁′) (subst (AtS fn (VState.stack C.σ₁)) C.s₂ (stayS fn C.σ₁ (proj₁ a₁′) tt))
    a₃′ : AtO P st (stepS VP C.σ₂)
    a₃′ = subst (λ z → AtO P z (stepS VP C.σ₂)) (proj₂ a₂′) (stayO P C.σ₂ (proj₁ a₂′) tt refl tt)
    sfK : ∀ b → SF C.σ₂ (C.K₂ b)
    sfK true  = jump-SF C.σ₂ l₀ a₀
    sfK false = jump-SF C.σ₂ l₁ a₁
    sf : SF C.σ₂ (stepS VP C.σ₂)
    sf = subst (SF C.σ₂) (sym C.s₃) (sfK (not C.cw))

    -- the steps over the literal state (crossed once, by refl at the VState level: D700)
    σL = vstate frm bl (vop s as (a ∷ []) ⨾ vnz t a′ ⨾ brt t′ l₀ a₀ l₁ a₁) e m st
    σqL : C.σ ≡ σL
    σqL = refl
    s₁L : stepS VP σL ≡ C.σ₁
    s₁L = subst (λ σ′ → stepS VP σ′ ≡ C.σ₁) σqL C.s₁
    s₁₂ : stepS VP (stepS VP σL) ≡ C.σ₂
    s₁₂ = trans (cong (stepS VP) s₁L) C.s₂
    -- the jump keeps the memory
    jumpM : (A₀ : CBK.Arm P bl C.e₂ l₀ a₀) (A₁ : CBK.Arm P bl C.e₂ l₁ a₁) → VState.vmem (stepS VP C.σ₂) ≡ C.m₂
    jumpM A₀ A₁ = cong VState.vmem (C.Arms.vJ A₀ A₁ (not C.cw) refl)

    FrQ : FlatState → Set
    FrQ = Frames (FunP.B P) (keepsA P) (FunP.h P) st

    module Res (flU : ∀ p → FlatMachine.fetch {FS} image p ≡ just (instr-ctrl (c-label (CE.lab P C.mL)))
                      → FlatMachine.find-label {FS} image (CE.lab P C.mL) ≡ just p)
               (A₀ : CBK.Arm P bl C.e₂ l₀ a₀) (A₁ : CBK.Arm P bl C.e₂ l₁ a₁) (bp : 0 < FunP.B P) where
      J : C.Arms.Goal A₀ A₁ (λ x → FrQ x × FKc P fs x)
      J = C.Arms.seg A₀ A₁ flU (kept-× P (frames-kept P st) (fkc-kept P fs)) (Live.frames L , fkc-refl P fs) bp
      M : ℕ
      M = proj₁ J
      fs′ : FlatState
      fs′ = proj₁ (proj₂ J)
      ch : FlatSteps image M fs fs′
      ch = proj₁ (proj₂ (proj₂ J))
      E : CJ.Ends P (stepS VP C.σ₂) fs′
      E = proj₁ (proj₂ (proj₂ (proj₂ J)))
      cc : Turn ch
      cc = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ J))))
      FQ : FrQ fs′
      FQ = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ J)))))
      FQ′ : Frames (FunP.B P) (keepsA P) (FunP.h P) (VState.stack (stepS VP C.σ₂)) fs′
      FQ′ = subst (λ st₀ → Frames (FunP.B P) (keepsA P) (FunP.h P) st₀ fs′) (sym (proj₂ sf)) FQ
      R : Rel (stepS VP C.σ₂) fs′
      R = lift {vstate frm bl c₀ e₀ m₀ st} {stepS VP C.σ₂} {fs} {fs′} L E FQ′ (proj₁ sf) a₃′
            (kept-of L (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ J)))))) 
               (keep0-trans {m₀} {m} {VState.vmem (stepS VP C.σ₂)} k₀ (λ g → trans (cong (λ z → LocState.stackMem (Step.Mem.loc z) g 0) (jumpM A₀ A₁)) (nz-k0 C.v m g))))
      R₂ : Rel (stepS VP (stepS VP C.σ₁)) fs′
      R₂ = subst (λ σ′ → Rel (stepS VP σ′) fs′) (sym C.s₂) R
      R₃ : Rel (stepS VP (stepS VP (stepS VP C.σ))) fs′
      R₃ = subst (λ σ′ → Rel (stepS VP (stepS VP σ′)) fs′) (sym C.s₁) R₂
      σq : C.σ ≡ vstate frm bl (vop s as (a ∷ []) ⨾ vnz t a′ ⨾ brt t′ l₀ a₀ l₁ a₁) e m st
      σq = refl
      R₄ : Rel (stepS VP (stepS VP (stepS VP (vstate frm bl (vop s as (a ∷ []) ⨾ vnz t a′ ⨾ brt t′ l₀ a₀ l₁ a₁) e m st)))) fs′
      R₄ = subst (λ σ′ → Rel (stepS VP (stepS VP (stepS VP σ′))) fs′) σq R₃

    result : (∀ p → FlatMachine.fetch {FS} image p ≡ just (instr-ctrl (c-label (CE.lab P C.mL)))
              → FlatMachine.find-label {FS} image (CE.lab P C.mL) ≡ just p)
           → (A₀ : CBK.Arm P bl C.e₂ l₀ a₀) (A₁ : CBK.Arm P bl C.e₂ l₁ a₁) → 0 < FunP.B P
           → Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps image M fs fs′) λ ch
             → Rel (stepS VP (stepS VP (stepS VP (vstate frm bl (vop s as (a ∷ []) ⨾ vnz t a′ ⨾ brt t′ l₀ a₀ l₁ a₁) e m st)))) fs′ × Turn ch
    result flU A₀ A₁ bp = Res.M flU A₀ A₁ bp , Res.fs′ flU A₀ A₁ bp , Res.ch flU A₀ A₁ bp , Res.R₄ flU A₀ A₁ bp , Res.cc flU A₀ A₁ bp

    out : CmpOut P (vstate frm bl (vop s as (a ∷ []) ⨾ vnz t a′ ⨾ brt t′ l₀ a₀ l₁ a₁) e m st) frm bl st fs t a′ t′ l₀ a₀ l₁ a₁ C.mL
    out = record
      { e₁ = C.e₁ ; e₂ = C.e₂ ; m₁ = C.m₁ ; m₂ = C.m₂ ; ρ = LocState.regs (Mem.loc C.M₂) ; D₂ = C.D₂ ; s₁ = s₁L ; s₂ = s₁₂
      ; m₂q = cong Mem.loc C.m₂q
      ; quiet = refl , refl , refl ; dfn = C.dfn ; jd₀ = C.jd₀ ; jd₁ = C.jd₁ ; jumpM = jumpM ; result = result }
