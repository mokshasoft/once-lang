-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

{-# OPTIONS --guardedness #-}

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.AssembleCtrl — plan 0.159 R4 (g): ★ THE JOINTS ASSEMBLED, the control
-- transfers: a jump (`AssembleJmp`), a tag branch (`AssembleBrt`), a return (`AssembleRet`), a call
-- (`AssembleCall`), each lifted from its joint (`Run`) to the frames below (`Rel`). Split from
-- `VCode.Emit.Assemble` (the straight steps, the frames' facts) for the module time cap.
------------------------------------------------------------------------


import Once.Spec.Name
open import Data.Nat using (ℕ; suc; _+_; _<ᵇ_; _≤_; _<_)
open import Data.Bool using (Bool; true; false; if_then_else_; _∧_)
open import Data.List using (List; []; _∷_; _++_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
open import Data.List.Relation.Unary.All.Properties using (++⁺)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
import Once.LinCore.VCode.Emit.Placed
import Once.LinCore.VCode.Compile.Check
import Once.LinCore.VCode.Check.Soundness
import Once.LinCore.VCode.Emit.Vop
open import Relation.Nullary.Negation.Core using (¬_)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
open import Data.Empty using (⊥; ⊥-elim)
open import Once.Type using (FitsInReg; fits-int; fits-float)
open import Once.Semantics.Machine using (LitPayload)
import Data.Nat
import Data.Nat.Properties
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.Label using (EntryId)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.LinCore.Core.FlatTypes using (Lit; int; float)
open import Once.LinCore.VCode.Compile.Slot using (slot; slot-past)

module Once.LinCore.VCode.Emit.AssembleCtrl (fmt : TargetNum) {FS : FrameSemantics} where

import Once.LinCore.VCode.Compile.Emit
import Once.LinCore.VCode.Emit.Jump
open import Once.LinCore.VCode.Syntax fmt using (VFun; VIns; vmov; vld; vaddr; valloc; vfree; vfreec; vlit; vtag; vcode; vnz)
open import Once.LinCore.VCode.Emit.Straight {FS} using (runS)
open import Once.LinCore.VCode.Emit.Joint fmt {FS} using (Keeps; runS-keeps; pushedB; anyB)
open import Once.LinCore.VCode.Emit.Frames {FS} using (OkRun; OkBRun; Free; FreeB; runS-other; runS-slot; runS-saved; runS-fret)
open import Once.CCC.Machine.SavedFrames {FS} using (savedOf)
open import Once.LinCore.VCode.Emit.PushedStack fmt {FS} using (module VStack)
open import Once.LinCore.VCode.Emit.Return fmt {FS} using (keeps-cur)
open import Once.LinCore.VCode.Emit.SuspendedCallers fmt {FS} using (module Calls)
open import Once.LinCore.VCode.Emit.RegsKept {FS} using (kept-refl)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Maybe.Base using (just; nothing; maybe′)
open import Data.Product.Base using (Σ)
open import Relation.Binary.PropositionalEquality.Core using (trans; cong; subst)
open import Once.LinCore.VCode.Syntax fmt using (module Step; module Machine; VCode; _⨾_)
open import Once.LinCore.VCode.Compile.Alloc fmt using (memN; useI; defI; unionN)
open import Once.LinCore.VCode.Compile.Check fmt using (module Defd)
open import Once.LinCore.VCode.Emit.Jump fmt {FS} using (subN-mem)
open import Once.LinCore.VCode.Emit.Names fmt using (∧-l; ∧-r)
open import Once.LinCore.VCode.Emit.Stop fmt {FS} using (module Stopped)
open import Once.LinCore.VCode.Emit.Frames {FS} using (free-run; freeB-run; other-refl)
import Once.LinCore.VCode.Emit.Nz
open import Once.LinCore.VCode.Emit.Straight {FS} using (Straight; st-load; st-store)
open import Once.LinCore.VCode.Emit.Joint fmt {FS} using (module Joint; kp-load; kp-store; keeps-of; kp-chain)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open import Once.Adequacy.FlatEvents using (module FlatEventTrace)
import Data.Bool
import Data.Bool.Properties
import Once.LinCore.VCode.Emit.Names
open import Once.LinCore.VCode.Emit.Stop fmt {FS} using (NS; ns-lit; ns-tag; ns-code; ns-heap)
open import Once.LinCore.VCode.Emit.Frames {FS} using (InF; Away)
open import Once.LinCore.VCode.Emit.StraightPost fmt {FS} using (okval; module P)
open import Once.LinCore.VCode.Emit.Lit fmt {FS} using (module Rel)
open import Once.CCC.Machine.Locations using (AtStack; AtDynamic)
open import Once.LinCore.VCode.Syntax fmt using (vst)
import Once.LinCore.VCode.Compile.Alloc
open import Once.LinCore.VCode.Emit.Names fmt using (mem-unionˡ)
import Once.Spec.Type
open import Once.SigOp.Info using (SigOpInfo; module SigOpInfo; effect)
open import Once.LinCore.VCode.Emit.Joint fmt {FS} using (module Keeps)
open import Once.LinCore.VCode.Emit.ParamsIn fmt {FS} using (module ToBufFrames)
open import Once.LinCore.VCode.Emit.Return fmt {FS} using (module FromBufFrames)
open import Data.List.Relation.Unary.All.Properties using (++⁻ˡ; ++⁻ʳ)
open import Data.List using (length)
open import Once.LinCore.VCode.Emit.Vop fmt {FS} using (module JointVop; module VopStep)
open import Once.LinCore.VCode.Emit.Op fmt {FS} using (module OpStep)
open import Once.LinCore.Core.Syntax fmt using (Sig; module Sig)
open import Once.LinCore.VCode.Syntax fmt using (vop)
open import Once.LinCore.VCode.Emit.RegisterSigop fmt {FS} using (module JointRSig; module RSigStep; module RegAns; kp-rsig)
open import Once.LinCore.VCode.Emit.FusedLoad fmt {FS} using (module JointFuse)
open import Once.LinCore.VCode.Emit.Load fmt {FS} using (module LoadStep)
open import Once.LinCore.VCode.Emit.RegisterResidue fmt {FS} using (module RegExOf; Inst; module Inst)
open import Once.LinCore.VCode.Emit.Assemble fmt {FS} using (module Assemble; module RunFrames; gets-total)
open FlatMachine {FS} using (FlatState; straight-at; flat-step-straight; by-push)
open FlatStepsAPI {FS} using (FlatSteps)
open FlatEventTrace {FS} using (chain-ctrls)
open import Once.LinCore.VCode.Emit.Steady {FS} using (Turn; Back; Crossed)
open MemOps {FS} using (readLoc)
open ExecFinal {FS} using (exec-load-with-value)
open AbstractExec {FS} using (tsize)

open import Once.LinCore.VCode.Emit.Jump fmt {FS} using (module JointJmp; module Differ)
open import Once.LinCore.VCode.Emit.Branch fmt {FS} using (module JointBrt)
open import Once.LinCore.VCode.Emit.BranchAny fmt {FS} using (module JointBrK)
open import Once.LinCore.VCode.Syntax fmt using (VBlock; module VBlock; jmp)

module AssembleJmp (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (VP : List (VFun ℕ)) (k : ℕ) (ro : RegOps) (H : Once.Spec.Name.CanonicalName → ℕ) (image : AbstractTrace) where
  open Assemble ldConst fr VP k ro H image
  open VStack ldConst using (Keep0)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; Env; gets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; blockAt)
  open Calls ldConst fr VP k ro H image using (FunP; module FunP; Frames; keepsA; frames-straight; RetOK)
  open RunFrames ldConst fr VP k ro H image using (frames-run)
  module CJm (P : FunP) = JointJmp ldConst fr VP k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P) (FunP.LI P) (FunP.Pm P) (FunP.ps P) (FunP.nb P) image (FunP.FR P) (FunP.Bl P) (FunP.gpfit P) (FunP.slfit P) (FunP.bufit P)
  private
    module COp (P : FunP) = OpStep ldConst k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P)
    module CVj (P : FunP) = JointVop ldConst fr VP k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P) (FunP.LI P) (FunP.Pm P) (FunP.ps P) (FunP.nb P) image (FunP.FR P) (FunP.Bl P) (FunP.gpfit P) (FunP.slfit P) (FunP.bufit P)
    module CTB (P : FunP) = ToBufFrames ldConst k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P)
    module CFB (P : FunP) = FromBufFrames ldConst k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P)
    module CDf (P : FunP) = Differ ldConst k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P)
  module CBK (P : FunP) = JointBrK ldConst fr VP k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P) (FunP.LI P) (FunP.Pm P) (FunP.ps P) (FunP.nb P) image (FunP.FR P) (FunP.Bl P) (FunP.gpfit P) (FunP.slfit P) (FunP.bufit P)

  -- the frames: what a branch, or a jump's moves, keeps
  frames-kept : ∀ P st → CBK.Kept P (Frames (FunP.B P) (keepsA P) (FunP.h P) st)
  frames-kept P st = record
    { k-run = λ t fs₀ K F FB N b fr₀ → frames-run t K b (free-run t F fs₀) (freeB-run (FunP.B P) t FB fs₀) fr₀
    ; k-pc  = λ fs₀ n fr₀ → frames-straight (kept-refl (FunP.h P) (LocState.regs (FlatMachine.FlatState.floc fs₀))) refl refl refl (other-refl _ (FlatMachine.FlatState.floc fs₀)) refl fr₀
    ; k-flt = λ fs₀ fr₀ → frames-straight (kept-refl (FunP.h P) (LocState.regs (FlatMachine.FlatState.floc fs₀))) refl refl refl (other-refl _ (FlatMachine.FlatState.floc fs₀)) refl fr₀ }

  -- (plan 0.159 arm 2) the saved frames kept, and, the function bare, the stack's slot 0 (`FK`)
  FKc : FunP → FlatState → FlatState → Set
  FKc P fs fs′ = (savedOf (FlatMachine.FlatState.falloc fs′) ≡ savedOf (FlatMachine.FlatState.falloc fs)) × (FunP.FR P ≡ 0 → FK fs fs′)

  fkc-kept : ∀ P fs → CBK.Kept P (FKc P fs)
  fkc-kept P fs = record
    { k-run = λ t fs₀ K F FB N b q → trans (runS-saved t fs₀) (proj₁ q) , λ z → fk-trans (proj₂ q z) (fk-run P t fs₀ z K N b)
    ; k-pc  = λ fs₀ n q → proj₁ q , λ z → fk-trans (proj₂ q z) (fk refl refl (λ _ → refl))
    ; k-flt = λ fs₀ q → proj₁ q , λ z → fk-trans (proj₂ q z) (fk refl refl (λ _ → refl)) }

  fkc-refl : ∀ P fs → FKc P fs fs
  fkc-refl P fs = refl , λ _ → fk-refl fs

  -- two kept facts at once
  kept-× : ∀ P {Q₁ Q₂ : FlatState → Set} → CBK.Kept P Q₁ → CBK.Kept P Q₂ → CBK.Kept P (λ x → Q₁ x × Q₂ x)
  kept-× P K₁ K₂ = record
    { k-run = λ t fs₀ K F FB N b q → CBK.Kept.k-run {P} K₁ t fs₀ K F FB N b (proj₁ q) , CBK.Kept.k-run {P} K₂ t fs₀ K F FB N b (proj₂ q)
    ; k-pc  = λ fs₀ n q → CBK.Kept.k-pc {P} K₁ fs₀ n (proj₁ q) , CBK.Kept.k-pc {P} K₂ fs₀ n (proj₂ q)
    ; k-flt = λ fs₀ q → CBK.Kept.k-flt {P} K₁ fs₀ (proj₁ q) , CBK.Kept.k-flt {P} K₂ fs₀ (proj₂ q) }

  -- under a pushed top the function is bare: the stack kept on both sides
  kept-of : ∀ {σ fs σ′ fs′} (L : Live σ fs) → FKc (Live.P L) fs fs′ → Keep0 (VState.vmem σ) (VState.vmem σ′) → anyB fs′ ≡ true → Kept0 σ fs σ′ fs′
  kept-of {σ} {fs} {σ′} {fs′} L q kv p = kept0 (proj₂ q (fr0-of L fs′ (proj₁ q) p)) kv

  -- a step that only moves the VCode memory to its state's: the stack kept
  vk-eq : ∀ {σ₀ X : VState} → stepS VP σ₀ ≡ X → Keep0 (VState.vmem σ₀) (VState.vmem X) → Keep0 (VState.vmem σ₀) (VState.vmem (stepS VP σ₀))
  vk-eq {σ₀} {X} q kx g = trans (cong (λ x → LocState.stackMem (Step.Mem.loc (VState.vmem x)) g 0) q) (kx g)

  -- ★ the jump: its joint (hypotheses: the target block, its arity, the buffer's size), the frames kept
  step-jmp : ∀ {l as frm bl e m st fs b} (L : Live (vstate frm bl (jmp l as) e m st) fs)
           → blockAt bl l ≡ just b → Once.LinCore.VCode.Emit.Jump.JumpBlock.BlockAt fmt {FS} ldConst k ro (FunP.B (Live.P L)) (FunP.owner (Live.P L)) (FunP.fb (Live.P L)) (FunP.col (Live.P L)) (FunP.us (Live.P L)) (FunP.LI (Live.P L)) (FunP.Pm (Live.P L)) (FunP.ps (Live.P L)) (FunP.nb (Live.P L)) image (FunP.Bl (Live.P L)) l b
           → length as ≡ length (VBlock.params b) → length as ≤ FunP.B (Live.P L) → 0 < FunP.B (Live.P L)
           → Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps image M fs fs′) λ ch
             → Rel (stepS VP (vstate frm bl (jmp l as) e m st)) fs′ × Turn ch
  step-jmp {l} {as} {frm} {bl} {e} {m} {st} {fs} {b} L bq BA lp lb bp =
    proj₁ J , proj₁ (proj₂ J) , proj₁ (proj₂ (proj₂ J))
    , lift L (proj₁ (proj₂ (proj₂ (proj₂ J)))) (subst (λ st₀ → Frames (FunP.B P) (keepsA P) (FunP.h P) st₀ (proj₁ (proj₂ J))) (sym sq) F₃) fq (stays L tt tt)
           (kept-of L FK₃ (vk-eq {σ} s-eq (λ g → refl)))
    , proj₁ (proj₂ (proj₂ (proj₂ (proj₂ J))))
    where
      P = Live.P L
      Rn = Live.run L
      σ = vstate frm bl (jmp l as) e m st
      G = gets-total e as (λ n mn → CJ.Run.dfn {P} Rn n (subN-mem n as (CJ.Run.D {P} Rn) (∧-l _ (CJ.Run.defd {P} Rn)) mn))
      J = CJm.joint-jmp P l as frm bl e m st fs bq (proj₂ G) BA Rn lp (Data.Nat.Properties.m≤n⇒m≤1+n lb)
      s-eq : stepS VP σ ≡ vstate frm bl (VBlock.body b) (Step.sets {FS} {ℕ} Data.Nat._≟_ ldConst e (VBlock.params b) (proj₁ G)) m st
      s-eq = trans (CJ.step-eq P {σ} refl (CJ.vm-runs P Rn)) (CJm.jump-eq P σ l as bq (proj₂ G))
      sq : VState.stack (stepS VP σ) ≡ st
      sq = cong VState.stack s-eq
      fq : VState.frame (stepS VP σ) ≡ frm
      fq = cong VState.frame s-eq
      -- (D580) the frames, through the moves (`CBK.moves-kept`), then the pc's move
      F₃ : Frames (FunP.B P) (keepsA P) (FunP.h P) st (proj₁ (proj₂ J))
      F₃ = subst (Frames (FunP.B P) (keepsA P) (FunP.h P) st) (sym (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ J))))))
                 (CBK.Kept.k-pc {P} (frames-kept P st) _ _ (CBK.moves-kept P (frames-kept P st) bp l as fs lb (++⁻ˡ (CE.movesTo P (FunP.ps P) l as) (CJ.Run.bel {P} Rn)) (Live.frames L)))
      FK₃ : FKc P fs (proj₁ (proj₂ J))
      FK₃ = subst (FKc P fs) (sym (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ J))))))
                 (CBK.Kept.k-pc {P} (fkc-kept P fs) _ _ (CBK.moves-kept P (fkc-kept P fs) bp l as fs lb (++⁻ˡ (CE.movesTo P (FunP.ps P) l as) (CJ.Run.bel {P} Rn)) (fkc-refl P fs)))

-- ★ brt in the relation
open import Once.LinCore.VCode.Syntax fmt using (brt; leave)

module AssembleBrt (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (VP : List (VFun ℕ)) (k : ℕ) (ro : RegOps) (H : Once.Spec.Name.CanonicalName → ℕ) (image : AbstractTrace) where
  open Assemble ldConst fr VP k ro H image
  open VStack ldConst using (Keep0)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; Env; gets; use)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; jumpS; faultS; blockAt)
  open Calls ldConst fr VP k ro H image using (FunP; module FunP; Frames; keepsA; frames-straight; RetOK)
  open RunFrames ldConst fr VP k ro H image using (frames-run)
  private
    module CB (P : FunP) = JointBrt ldConst fr VP k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P) (FunP.LI P) (FunP.Pm P) (FunP.ps P) (FunP.nb P) image (FunP.FR P) (FunP.Bl P) (FunP.gpfit P) (FunP.slfit P) (FunP.bufit P)
  module CBK (P : FunP) = JointBrK ldConst fr VP k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P) (FunP.LI P) (FunP.Pm P) (FunP.ps P) (FunP.nb P) image (FunP.FR P) (FunP.Bl P) (FunP.gpfit P) (FunP.slfit P) (FunP.bufit P)

  open AssembleJmp ldConst fr VP k ro H image using (frames-kept; FKc; fkc-kept; fkc-refl; kept-×; kept-of; vk-eq)

  -- the frame and the stack kept
  SF : VState → VState → Set
  SF σ σ′ = VState.frame σ′ ≡ VState.frame σ × VState.stack σ′ ≡ VState.stack σ

  maybe-SF : ∀ {σ} {A : Set} (f : A → VState) d mx → (∀ a → SF σ (f a)) → SF σ d → SF σ (maybe′ f d mx)
  maybe-SF f d (just a) fa sd = fa a
  maybe-SF f d nothing  fa sd = sd

  jump-SF : ∀ σ l as → SF σ (jumpS σ l as)
  jump-SF σ l as = maybe-SF {σ} _ (faultS σ) (blockAt (VState.blocks σ) l) (λ b → maybe-SF {σ} _ (faultS σ) (gets (VState.env σ) as) (λ ws → refl , refl) (refl , refl)) (refl , refl)

  -- (plan 0.159 arm 2) a jump's memory: kept, or faulted
  jump-k0 : ∀ σ l as → Keep0 (VState.vmem σ) (VState.vmem (jumpS σ l as))
  jump-k0 σ l as = mk (blockAt (VState.blocks σ) l) (λ b → mk (gets (VState.env σ) as) (λ ws g → refl) (λ g → refl)) (λ g → refl)
    where
      mk : ∀ {A : Set} {f : A → VState} {d} mx → (∀ a → Keep0 (VState.vmem σ) (VState.vmem (f a))) → Keep0 (VState.vmem σ) (VState.vmem d)
         → Keep0 (VState.vmem σ) (VState.vmem (maybe′ f d mx))
      mk (just a) fa sd = fa a
      mk nothing  fa sd = sd

  -- ★ the branch: its joint (hypotheses: its own label found, the arms' targets, a buffer), the frames kept
  step-brt : ∀ {t l₀ a₀ l₁ a₁ frm bl e m st fs} (L : Live (vstate frm bl (brt t l₀ a₀ l₁ a₁) e m st) fs)
           → (∀ p → FlatMachine.fetch {FS} image p ≡ just (instr-ctrl (c-label (CE.lab (Live.P L) (CJ.Run.lab {Live.P L} (Live.run L)))))
              → FlatMachine.find-label {FS} image (CE.lab (Live.P L) (CJ.Run.lab {Live.P L} (Live.run L))) ≡ just p)
           → CBK.Arm (Live.P L) bl e l₀ a₀ → CBK.Arm (Live.P L) bl e l₁ a₁ → 0 < FunP.B (Live.P L)
           → Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps image M fs fs′) λ ch
             → Rel (stepS VP (vstate frm bl (brt t l₀ a₀ l₁ a₁) e m st)) fs′ × Turn ch
  step-brt {t} {l₀} {a₀} {l₁} {a₁} {frm} {bl} {e} {m} {st} {fs} L fl A₀ A₁ bp =
    proj₁ J , proj₁ (proj₂ J) , proj₁ (proj₂ (proj₂ J))
    , lift L (proj₁ (proj₂ (proj₂ (proj₂ J)))) (subst (λ st₀ → Frames (FunP.B P) (keepsA P) (FunP.h P) st₀ (proj₁ (proj₂ J))) (sym (proj₂ sf)) (proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ J)))))))
           (proj₁ sf) (stays L tt tt) (kept-of L (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ J)))))) vk)
    , proj₁ (proj₂ (proj₂ (proj₂ (proj₂ J))))
    where
      P = Live.P L
      Rn = Live.run L
      σ = vstate frm bl (brt t l₀ a₀ l₁ a₁) e m st
      J = CB.joint-brt P t l₀ a₀ l₁ a₁ frm bl e m st fs Rn fl A₀ A₁ (kept-× P (frames-kept P st) (fkc-kept P fs)) (Live.frames L , fkc-refl P fs) bp
      K : Bool → VState
      K z = if z then jumpS σ l₀ a₀ else jumpS σ l₁ a₁
      kz : ∀ z → SF σ (K z)
      kz true  = jump-SF σ l₀ a₀
      kz false = jump-SF σ l₁ a₁
      sf₀ : SF σ (use e t m (λ x → maybe′ K (faultS σ) (FlatMachine.tag-test {FS} (just x))) (λ m′ → record σ { vmem = m′ }))
      sf₀ = maybe-SF {σ} _ _ (e t) (λ x → maybe-SF {σ} K (faultS σ) (FlatMachine.tag-test {FS} (just x)) kz (refl , refl)) (refl , refl)
      sf : SF σ (stepS VP σ)
      sf = subst (SF σ) (sym (CJ.step-eq P {σ} refl (CJ.vm-runs P Rn))) sf₀
      -- (plan 0.159 arm 2) the memory: kept, or faulted
      VK : VState → Set
      VK σ′ = Keep0 m (VState.vmem σ′)
      maybe-VK : ∀ {A : Set} (f : A → VState) d mx → (∀ a → VK (f a)) → VK d → VK (maybe′ f d mx)
      maybe-VK f d (just a) fa sd = fa a
      maybe-VK f d nothing  fa sd = sd
      kvz : ∀ z → VK (K z)
      kvz true  = jump-k0 σ l₀ a₀
      kvz false = jump-k0 σ l₁ a₁
      vk : Keep0 m (VState.vmem (stepS VP σ))
      vk = vk-eq {σ} {use e t m (λ x → maybe′ K (faultS σ) (FlatMachine.tag-test {FS} (just x))) (λ m′ → record σ { vmem = m′ })} (CJ.step-eq P {σ} refl (CJ.vm-runs P Rn))
             (maybe-VK _ _ (e t) (λ x → maybe-VK K (faultS σ) (FlatMachine.tag-test {FS} (just x)) kvz (λ g → refl)) (λ g → refl))

  -- ★ leave: both halt, having left
  step-leave : ∀ {frm bl e m st fs} (L : Live (vstate frm bl leave e m st) fs)
             → Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps image M fs fs′) λ ch
               → Rel (stepS VP (vstate frm bl leave e m st)) fs′ × Back ch
  step-leave {frm} {bl} {e} {m} {st} {fs} L =
    proj₁ J , proj₁ (proj₂ J) , proj₁ (proj₂ (proj₂ J))
    , lift L (proj₁ (proj₂ (proj₂ (proj₂ J))))
           (subst (λ st₀ → Frames (FunP.B P) (keepsA P) (FunP.h P) st₀ (proj₁ (proj₂ J))) (sym (proj₂ sf))
                  (frames-straight (kept-refl (FunP.h P) (LocState.regs (FlatMachine.FlatState.floc fs))) refl refl refl (other-refl _ (FlatMachine.FlatState.floc fs)) refl (Live.frames L)))
           (proj₁ sf) (stays L tt tt) (λ _ → kept0 (fk refl refl (λ _ → refl)) (vk-eq {σ} {record σ { vmem = record m { loc = record (Mem.loc m) { halted = true ; left = true } } }} (CJ.step-eq P {σ} refl (CJ.vm-runs P Rn)) (λ g → refl)))
    , proj₂ (proj₂ (proj₂ (proj₂ J)))
    where
      P = Live.P L
      Rn = Live.run L
      σ = vstate frm bl leave e m st
      J = CB.joint-leave P frm bl e m st fs Rn
      sf : SF σ (stepS VP σ)
      sf = subst (SF σ) (sym (CJ.step-eq P {σ} refl (CJ.vm-runs P Rn))) (refl , refl)

----------------------------------------------------------------------
-- ★★ (D581) ret in the relation: the caller's frame running, one frame fewer below
----------------------------------------------------------------------

open import Once.LinCore.VCode.Emit.Return fmt {FS} using (module JointRet)
open import Once.LinCore.VCode.Syntax fmt using (ret)

module AssembleRet (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (VP : List (VFun ℕ)) (k : ℕ) (ro : RegOps) (H : Once.Spec.Name.CanonicalName → ℕ) (image : AbstractTrace) where
  open Assemble ldConst fr VP k ro H image
  open VStack ldConst using (Keep0)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; Env; gets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; Susp; module Susp)
  open Calls ldConst fr VP k ro H image using (FunP; module FunP; Frames; keepsA; module Top; chain-inv; module SavedAt; RetOK; PushedTop)
  private
    module CR (P : FunP) = JointRet ldConst fr VP k ro H (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P) (FunP.LI P) (FunP.Pm P) (FunP.ps P) (FunP.nb P) image (FunP.FR P) (FunP.h P) (FunP.gpfit P) (FunP.slfit P) (FunP.bufit P)
    module COr (P : FunP) = OpStep ldConst k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P)

  -- ★ the return, a caller suspended: its joint (hypothesis: the results' arity; the caller's buffer from its saved
  -- place, D587)
  -- (plan 0.159 arm 2) a return over a pushed top frame: the function is bare (`SlotsOK.bare`), its return
  -- moves and `c-ret`, which faults on a pushed mark (`Flat.do-ret` wants `by-call`), as VCode's `leaveM` does
  -- (`Return.JointRet.joint-ret-pushed`): both stopped
  ret-pushed : ∀ {xs frm bl e m sp st fs} (L : Live (vstate frm bl (ret xs) e m (sp ∷ st)) fs)
             → PushedTop (savedOf (FlatMachine.FlatState.falloc fs))
             → Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps image M fs fs′) λ ch
               → Rel (stepS VP (vstate frm bl (ret xs) e m (sp ∷ st))) fs′ × Back ch
  ret-pushed {xs} {frm} {bl} {e} {m} {sp} {st} {fs} L pt =
    proj₁ J , proj₁ (proj₂ J) , proj₁ (proj₂ (proj₂ J)) , inj₂ (proj₁ (proj₂ (proj₂ (proj₂ J)))) , proj₂ (proj₂ (proj₂ (proj₂ J)))
    where
      P = Live.P L
      Rn = Live.run L
      G = gets-total e xs (λ n mn → CJ.Run.dfn {P} Rn n (subN-mem n xs (CJ.Run.D {P} Rn) (CJ.Run.defd {P} Rn) mn))
      J = CR.joint-ret-pushed P xs frm bl e m sp st fs Rn pt (proj₂ G)
            (Data.Nat.Properties.≤-trans (Once.LinCore.VCode.Emit.Placed.Sizes.code-buf fmt ldConst k ro (FunP.fn P) (proj₂ (Live.place L))) (FunP.fnbuf P))
            (FunP.kgp P)

  step-ret-np : ∀ {xs frm bl e m sp st fs} (L : Live (vstate frm bl (ret xs) e m (sp ∷ st)) fs)
           → length (Susp.sres sp) ≡ length xs → (np : PushedTop (savedOf (FlatMachine.FlatState.falloc fs)) → ⊥)
           → Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps image M fs fs′) λ ch
             → Rel (stepS VP (vstate frm bl (ret xs) e m (sp ∷ st))) fs′ × Back ch
  step-ret-np {xs} {frm} {bl} {e} {m} {sp} {st} {fs} L lr np =
    proj₁ J , proj₁ (proj₂ J) , proj₁ (proj₂ (proj₂ J))
    , inj₁ (subst (λ σ₀ → Live σ₀ (proj₁ (proj₂ J))) (sym v-eq)
             record { P = P′ ; run = proj₁ (proj₂ R) ; frames = proj₁ (proj₂ (proj₂ R)) ; frm = SavedAt.fr-eq (Top.saved T)
                    ; place = SavedAt.sblk (Top.saved T) , SavedAt.spos (Top.saved T) ; own = SavedAt.sown (Top.saved T) ; rok = Top.rok T
                    ; vstk = vstkC (λ g p → trans (VStk.at (Live.vstk L) g (proj₁ (PK g p))) (sym (proj₂ (PK g p))))
                                   (λ g p w q → VStk.wns (Live.vstk L) g (proj₁ (PK g p)) w (trans (sym (proj₂ (PK g p))) q)) })
    , proj₂ (proj₂ (proj₂ (proj₂ R)))
    where
      P = Live.P L
      Rn = Live.run L
      T = chain-inv (Live.frames L) np
      P′ = Top.P T
      lB : length xs ≤ FunP.B P′
      lB = subst (_≤ FunP.B P′) lr (SavedAt.rbuf (Top.saved T))
      G = gets-total e xs (λ n mn → CJ.Run.dfn {P} Rn n (subN-mem n xs (CJ.Run.D {P} Rn) (CJ.Run.defd {P} Rn) mn))
      ln : length xs ≡ length (proj₁ G)
      ln = COr.gets-len P e xs (proj₂ G)
      J = CR.joint-ret P xs frm bl e m sp st fs Rn (Live.frames L) np (proj₂ G) (Live.frm L) (FunP.fbfr P)
            (trans lr ln) (subst (_≤ FunP.B P′) ln lB)
            (Data.Nat.Properties.≤-trans (Once.LinCore.VCode.Emit.Placed.Sizes.code-buf fmt ldConst k ro (FunP.fn P) (proj₂ (Live.place L))) (FunP.fnbuf P))
            (Data.Nat.Properties.≤-trans (Once.LinCore.VCode.Emit.Placed.Sizes.buf-pos fmt ldConst k ro (FunP.fn P′)) (FunP.fnbuf P′))
            (Once.LinCore.VCode.Emit.Placed.Sizes.rets-keeps fmt ldConst k ro (FunP.fn P) (proj₂ (Live.place L)))
      R = proj₂ (proj₂ (proj₂ J))
      v-eq = proj₁ R
      -- (the top call) the caller's pushed words: the callee's, kept by the return
      PK = proj₁ (proj₂ (proj₂ (proj₂ R)))

  step-ret : ∀ {xs frm bl e m sp st fs} (L : Live (vstate frm bl (ret xs) e m (sp ∷ st)) fs)
           → length (Susp.sres sp) ≡ length xs
           → Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps image M fs fs′) λ ch
             → Rel (stepS VP (vstate frm bl (ret xs) e m (sp ∷ st))) fs′ × Back ch
  step-ret {xs} {frm} {bl} {e} {m} {sp} {st} {fs} L lr = go (by-push (proj₁ sv) (proj₂ sv)) refl
    where
      sv = savedOf (FlatMachine.FlatState.falloc fs)
      t≢f : true ≡ false → ⊥
      t≢f ()
      go : ∀ x → by-push (proj₁ sv) (proj₂ sv) ≡ x
         → Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps image M fs fs′) λ ch
           → Rel (stepS VP (vstate frm bl (ret xs) e m (sp ∷ st))) fs′ × Back ch
      go true  q = ret-pushed L q
      go false q = step-ret-np L lr (λ pt → t≢f (trans (sym pt) q))

----------------------------------------------------------------------
-- ★★ (D581) the calls in the relation: the callee's frame running, the caller one frame below
----------------------------------------------------------------------

open import Once.LinCore.VCode.Emit.Enter fmt {FS} using (module JointCall)
open import Once.LinCore.VCode.Syntax fmt using (vcall; vcallc; vcallt)
open import Once.CCC.Label using (e-fn; e-thunk)
open import Once.Memory.HeapAddress using (offsetHL)
open ExecFinal {FS} using (in-block?)
open import Data.Nat using (_∸_)

module AssembleCall (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (VP : List (VFun ℕ)) (k : ℕ) (ro : RegOps) (H : Once.Spec.Name.CanonicalName → ℕ) (image : AbstractTrace) where
  open Assemble ldConst fr VP k ro H image
  open VStack ldConst using (Keep0)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; mem; module Mem; Env; gets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; susp; enterM)
  open Calls ldConst fr VP k ro H image using (FunP; module FunP; Frames; keepsA; RetOK; Across; OwnP)
  open Once.LinCore.VCode.Emit.Placed.Placed fmt {FS} {ℕ} Data.Nat._≟_ ldConst fr VP using (At; past-tail)
  module CC (P : FunP) = JointCall ldConst fr VP k ro H image P

  -- the names live across the call of `q`, but its results: above its bound, or in slots (plan 0.159 C12.4)
  Cross : FunP → EntryId → VCode ℕ → List ℕ → Set
  Cross P q c rs = Across (FunP.LI P) (FunP.Pm P) (FunP.col P) q c rs

  open import Once.LinCore.VCode.Emit.Landing fmt {FS} ldConst fr k ro H using (Landed)

  -- (plan 0.159 4a) … which function it is, and where the pc is in its code
  landed : ∀ P {q ws rs′} (Ce : CC.Callee P q ws rs′) {frm bl e c rs m st σ fs} → σ ≡ CC.called P Ce frm bl e c rs m st
         → CJ.Run (CC.Callee.P {P} Ce) (CC.called P Ce frm bl e c rs m st) fs → FlatState.fpc fs ≡ CC.landsAt P Ce → Landed VP image σ fs
  landed P Ce refl rn p = record
    { F = CC.Callee.F {P} Ce ; found = CC.Callee.found {P} Ce ; entry = CC.Callee.entry {P} Ce ; blks = refl ; code = refl ; runs = CJ.Run.runs {CC.Callee.P {P} Ce} rn ; pc = trans p (cong (Data.Nat.suc (CC.Callee.j {P} Ce) Data.Nat.+_) (CC.Callee.preE {P} Ce)) }

  -- (D587) the callee's place: its entry, under its blocks
  entered : ∀ P {q ws rs′} (Ce : CC.Callee P q ws rs′) {frm bl e c rs m st}
          → Σ (At (FunP.fn (CC.Callee.P {P} Ce)) (CC.called P Ce frm bl e c rs m st)) λ a
            → OwnP (CC.Callee.P {P} Ce) (Once.LinCore.VCode.Emit.Placed.prevP fmt {F = FunP.fn (CC.Callee.P {P} Ce)} (proj₂ a)) (VState.code (CC.called P Ce frm bl e c rs m st))
  entered P Ce {frm} {bl} {e} {c} {rs} {m} {st} =
    subst (λ G → Σ (At G σ) λ a → OwnP Q (Once.LinCore.VCode.Emit.Placed.prevP fmt {F = G} (proj₂ a)) (VState.code σ)) (sym (CC.Callee.fnF {P} Ce))
          ((refl , inj₁ Once.LinCore.VCode.Emit.Placed.here) , after Q nothing (λ _ _ _ → refl) (VState.code σ))
    where
      Q = CC.Callee.P {P} Ce
      σ = CC.called P Ce frm bl e c rs m st

  -- (D587) a call's place: the caller's continuation, its results within its buffer (the call's buffer need)
  CallRs : VIns ℕ → List ℕ → Set
  CallRs i rs = length rs ≤ Once.LinCore.VCode.Compile.Emit.Emit.bufI fmt ldConst k ro i

  callPl : ∀ {i c frm bl e m st fs rs} (L : Live (vstate frm bl (i ⨾ c) e m st) fs) → {ci : CallRs i rs} → OwnP (Live.P L) (just i) c → CC.CallPl (Live.P L) bl c rs
  callPl {i} {c} L {ci} ow =
    proj₁ (Live.place L)
    , (Once.LinCore.VCode.Emit.Placed.pos-tail fmt {F = FunP.fn (Live.P L)} (proj₂ (Live.place L))
      , past-tail (OwnP (Live.P L)) (after (Live.P L) nothing (λ _ _ _ → refl)) {FunP.fn (Live.P L)} (proj₂ (Live.place L)) ow)
    , Data.Nat.Properties.≤-trans ci (Data.Nat.Properties.≤-trans (Once.LinCore.VCode.Emit.Placed.Sizes.ins-buf fmt ldConst k ro (FunP.fn (Live.P L)) (proj₂ (Live.place L)))
                                                                  (FunP.fnbuf (Live.P L)))

  -- ★ a call of a function: its joint (hypotheses: the callee's facts, the cross names, the buffer)
  step-vcall : ∀ {fn as rs c frm bl e m st fs} (L : Live (vstate frm bl (vcall fn as rs ⨾ c) e m st) fs)
             → length as ≤ FunP.B (Live.P L) → Cross (Live.P L) (e-fn fn) c rs
             → (∀ {ws} → gets e as ≡ just ws → CC.Callee (Live.P L) (e-fn fn) ws rs)
             → Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps image M fs fs′) λ ch
               → Rel (stepS VP (vstate frm bl (vcall fn as rs ⨾ c) e m st)) fs′ × Crossed ch × Landed VP image (stepS VP (vstate frm bl (vcall fn as rs ⨾ c) e m st)) fs′
  step-vcall {fn} {as} {rs} {c} {frm} {bl} {e} {m} {st} {fs} L la xc ce =
    proj₁ J , proj₁ (proj₂ J) , proj₁ (proj₂ (proj₂ J))
    , inj₁ (subst (λ σ₀ → Live σ₀ (proj₁ (proj₂ J))) (sym (proj₁ R))
             record { P = Callee.P Ce ; run = proj₁ (proj₂ R) ; frames = proj₁ (proj₂ (proj₂ R)) ; frm = Callee.frF Ce
                    ; place = proj₁ (entered P Ce {frm} {bl} {e} {c} {rs} {m} {st}) ; own = proj₂ (entered P Ce {frm} {bl} {e} {c} {rs} {m} {st})
                    ; rok = subst (λ G → RetOK G (susp frm bl e c rs ∷ st)) (sym (Callee.fnF Ce)) (Callee.rets Ce)
                    ; vstk = vstk-none (proj₁ (proj₂ (proj₂ (proj₂ R)))) })
    , proj₁ (proj₂ (proj₂ (proj₂ (proj₂ R)))) , landed P Ce (proj₁ R) (proj₁ (proj₂ R)) (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ R)))))
    where
      P = Live.P L
      Rn = Live.run L
      G = gets-total e as (λ n mn → def-use P (vcall fn as rs) Rn n mn)
      Ce = ce (proj₂ G)
      open CC P using (module Callee)
      J = CC.joint-call P fn as rs c frm bl e m st fs Rn (Live.frames L) (proj₂ G) (Live.frm L) la (callPl {rs = rs} L {Data.Nat.Properties.m≤n⊔m (length as) (length rs)} (after P (just (vcall fn as rs)) (λ _ _ _ → refl) c)) xc (Live.rok L) Ce
      R = proj₂ (proj₂ (proj₂ J))

  -- (the top call) a frame of none entered: the stack's cells as they were
  clear0 : ∀ (sm : StackMem FS) f g j → MemOps.clear-frame {FS} sm f 0 g j ≡ sm g j
  clear0 sm f g j = aux (FrameSemantics._≟F_ FS f g) (Data.Nat.Properties._<?_ j 0)
    where
      aux : ∀ d (d′ : Dec (j Data.Nat.< 0)) → MemOps.clear-frame-aux {FS} d d′ (sm g j) ≡ sm g j
      aux (no _)  _        = refl
      aux (yes _) (yes ())
      aux (yes _) (no _)   = refl

  -- ★ (plan 0.159 arm 2) a push function's own top call: its joint (`JointCall.joint-calltop`). Both functions bare
  -- (`FunP.pushFR`: a top call is a push instruction), the callee the function itself (`FunP.callTT`); the callee's
  -- pushed words the caller's (`PKept`), its frame of none clearing no cell
  step-vcallt : ∀ {fn as rs c frm bl e m st fs} (L : Live (vstate frm bl (vcallt fn as rs ⨾ c) e m st) fs)
              → FunP.setr (Live.P L) ≡ false → length as ≤ FunP.B (Live.P L)
              → (∀ {ws} → gets e as ≡ just ws → CC.Callee (Live.P L) (e-fn fn) ws rs)
              → Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps image M fs fs′) λ ch
                → Rel (stepS VP (vstate frm bl (vcallt fn as rs ⨾ c) e m st)) fs′ × Crossed ch × Landed VP image (stepS VP (vstate frm bl (vcallt fn as rs ⨾ c) e m st)) fs′
  step-vcallt {fn} {as} {rs} {c} {frm} {bl} {e} {m} {st} {fs} L sn la ce =
    proj₁ J , proj₁ (proj₂ J) , proj₁ (proj₂ (proj₂ J))
    , inj₁ (subst (λ σ₀ → Live σ₀ (proj₁ (proj₂ J))) (sym (proj₁ R))
             record { P = Callee.P Ce ; run = proj₁ (proj₂ R) ; frames = proj₁ (proj₂ (proj₂ R)) ; frm = Callee.frF Ce
                    ; place = proj₁ (entered P Ce {frm} {bl} {e} {c} {rs} {m} {st}) ; own = proj₂ (entered P Ce {frm} {bl} {e} {c} {rs} {m} {st})
                    ; rok = subst (λ G → RetOK G (susp frm bl e c rs ∷ st)) (sym (Callee.fnF Ce)) (Callee.rets Ce)
                    ; vstk = vstkC (λ g p → trans (vk g) (trans (VStk.at (Live.vstk L) g (proj₁ (PK g p))) (sym (proj₂ (PK g p)))))
                                   (λ g p w q → VStk.wns (Live.vstk L) g (proj₁ (PK g p)) w (trans (sym (proj₂ (PK g p))) q)) })
    , proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ R))))) , landed P Ce (proj₁ R) (proj₁ (proj₂ R)) (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ R))))))
    where
      P = Live.P L
      Rn = Live.run L
      G = gets-total e as (λ n mn → def-use P (vcallt fn as rs) Rn n mn)
      Ce = ce (proj₂ G)
      open CC P using (module Callee)
      -- a top call is a push instruction: its function bare
      f≢t′ : false ≡ true → ⊥
      f≢t′ ()
      nv : ∀ b → Once.LinCore.VCode.Check.Soundness.allIF fmt (Once.LinCore.VCode.Emit.Vop.VopShape.vopI fmt {FS} ldConst) (FunP.fn P) ≡ b → b ≡ false
      nv true  q = ⊥-elim (f≢t′ (Once.LinCore.VCode.Check.Soundness.allI-at fmt (Once.LinCore.VCode.Emit.Vop.VopShape.vopI fmt {FS} ldConst) (FunP.fn P) (proj₂ (Live.place L)) q))
      nv false q = refl
      fr0 : FunP.FR P ≡ 0
      fr0 = FunP.pushFR P (nv _ refl) sn
      -- the callee: the function itself
      tt′ = FunP.callTT P (proj₂ (Live.place L))
      just-injF : ∀ {a b : VFun ℕ} → just a ≡ just b → a ≡ b
      just-injF refl = refl
      fnC : FunP.fn (Callee.P Ce) ≡ FunP.fn P
      fnC = trans (Callee.fnF Ce) (just-injF (trans (sym (Callee.found Ce)) (proj₁ tt′)))
      fr0′ : FunP.FR (Callee.P Ce) ≡ 0
      fr0′ = FunP.pushFR (Callee.P Ce) (trans (cong (Once.LinCore.VCode.Check.Soundness.allIF fmt (Once.LinCore.VCode.Emit.Vop.VopShape.vopI fmt {FS} ldConst)) fnC) (nv _ refl))
               (trans (FunP.setE (Callee.P Ce)) (trans (cong (Once.LinCore.VCode.Compile.Emit.EmitAt.regFramed fmt ldConst k ro H) fnC) (trans (sym (FunP.setE P)) sn)))
      J = CC.joint-calltop P fn as rs c frm bl e m st fs Rn (Live.frames L) (proj₂ G) (Live.frm L) fr0 la
            (callPl {rs = rs} L {Data.Nat.Properties.m≤n⊔m (length as) (length rs)} (after P (just (vcallt fn as rs)) (λ _ _ _ → refl) c))
            (FunP.crossT P (proj₂ (Live.place L))) (Live.rok L) Ce fr0′
      R = proj₂ (proj₂ (proj₂ J))
      PK = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ R))))
      -- the VCode side: the callee's frame of none clears no cell
      vk : ∀ g → LocState.stackMem (Mem.loc (enterM (fr (Callee.F Ce)) m)) g 0 ≡ LocState.stackMem (Mem.loc m) g 0
      vk g = subst (λ b → LocState.stackMem (Mem.loc (enterM b m)) g 0 ≡ LocState.stackMem (Mem.loc m) g 0) (sym (trans (Callee.frF Ce) fr0′))
                   (clear0 (LocState.stackMem (Mem.loc m)) _ g 0)

  -- ★ a closure's call: its joint (hypotheses as a function's, and the closure's: a heap pointer, its code word
  -- at `w`, the cell before it in the block)
  step-vcallc : ∀ {x w as rs c frm bl e m st fs hl ℓ} (L : Live (vstate frm bl (vcallc x w as rs ⨾ c) e m st) fs)
              → e x ≡ just (SV-Ptr (AtDynamic hl)) → 1 ≤ w
              → LocState.heapMem (FlatMachine.FlatState.floc fs) (offsetHL hl w) ≡ just (SV-Code ℓ)
              → in-block? (AllocState.block-size (FlatMachine.FlatState.falloc fs)) (AtDynamic (offsetHL hl (w ∸ 1))) ≡ true
              → length as ≤ FunP.B (Live.P L) → Cross (Live.P L) (e-thunk ℓ) c rs
              → (∀ {ws} → gets e as ≡ just ws → CC.Callee (Live.P L) (e-thunk ℓ) ws rs)
              → Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps image M fs fs′) λ ch
                → Rel (stepS VP (vstate frm bl (vcallc x w as rs ⨾ c) e m st)) fs′ × Crossed ch × Landed VP image (stepS VP (vstate frm bl (vcallc x w as rs ⨾ c) e m st)) fs′
  step-vcallc {x} {w} {as} {rs} {c} {frm} {bl} {e} {m} {st} {fs} {hl} {ℓ} L ex w1 cw ib la xc ce =
    proj₁ J , proj₁ (proj₂ J) , proj₁ (proj₂ (proj₂ J))
    , inj₁ (subst (λ σ₀ → Live σ₀ (proj₁ (proj₂ J))) (sym (proj₁ R))
             record { P = Callee.P Ce ; run = proj₁ (proj₂ R) ; frames = proj₁ (proj₂ (proj₂ R)) ; frm = Callee.frF Ce
                    ; place = proj₁ (entered P Ce {frm} {bl} {e} {c} {rs} {m} {st}) ; own = proj₂ (entered P Ce {frm} {bl} {e} {c} {rs} {m} {st})
                    ; rok = subst (λ G → RetOK G (susp frm bl e c rs ∷ st)) (sym (Callee.fnF Ce)) (Callee.rets Ce)
                    ; vstk = vstk-none (proj₁ (proj₂ (proj₂ (proj₂ R)))) })
    , proj₁ (proj₂ (proj₂ (proj₂ (proj₂ R)))) , landed P Ce (proj₁ R) (proj₁ (proj₂ R)) (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ R)))))
    where
      P = Live.P L
      Rn = Live.run L
      G = gets-total e as (λ n mn → def-use P (vcallc x w as rs) Rn n
                                     (trans (cong (λ b → (n Data.Nat.≡ᵇ x) Data.Bool.∨ b) mn) (Data.Bool.Properties.∨-zeroʳ (n Data.Nat.≡ᵇ x))))
      Ce = ce (proj₂ G)
      open CC P using (module Callee)
      J = CC.joint-callc P x w as rs c frm bl e m st fs Rn (Live.frames L) ex w1 cw ib (proj₂ G) (Live.frm L) la (callPl {rs = rs} L {Data.Nat.Properties.m≤n⊔m (length as) (length rs)} (after P (just (vcallc x w as rs)) (λ _ _ _ → refl) c)) xc (Live.rok L) Ce
      R = proj₂ (proj₂ (proj₂ J))
