{-# OPTIONS --guardedness #-}

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.AssembleTag:
-- Plan 0.159 (D802): the tag-to-jump segment (`VCode.Emit.TagJump`) at the
-- relation: its two VCode steps against the flat stretch, the frames below
-- kept (a straight run of the tag's code, the arm's moves, the pc's move),
-- the running function's frame, stack and placement kept (the tag's step,
-- then the jump's).
------------------------------------------------------------------------

import Once.Spec.Name
open import Data.Nat using (ℕ; suc; _<ᵇ_; _≤_; _<_; _≡ᵇ_)
open import Data.Bool using (Bool; true; false)
open import Data.List using (List; []; _∷_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
import Data.Nat
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.LinCore.Core.FlatTypes using (Lit)

module Once.LinCore.VCode.Emit.AssembleTag (fmt : TargetNum) {FS : FrameSemantics} where

import Once.LinCore.VCode.Emit.Placed
open import Once.LinCore.VCode.Syntax fmt using (module Step; module Machine; VFun; VBlock; vtag; brt; _⨾_)
open import Once.LinCore.VCode.Compile.Alloc fmt using (memN; none; module Walk)
open import Once.LinCore.VCode.Emit.SuspendedCallers fmt {FS} using (module Calls)
open import Once.LinCore.VCode.Emit.Assemble fmt {FS} using (module Assemble)
open import Once.LinCore.VCode.Emit.AssembleCtrl fmt {FS} using (module AssembleJmp; module AssembleBrt)
open import Once.LinCore.VCode.Emit.TagJump fmt {FS} using (module JointTagJ)
open import Once.LinCore.VCode.Emit.PushedStack fmt {FS} using (module VStack)
open import Once.LinCore.VCode.Emit.BranchAny fmt {FS} using (module JointBrK)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open import Once.Adequacy.FlatEvents using (module FlatEventTrace)
open FlatStepsAPI {FS} using (FlatSteps)
open FlatEventTrace {FS} using (chain-ctrls)
open FlatMachine {FS} using (FlatState)

module AssembleTagJ (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (VP : List (VFun ℕ)) (k : ℕ) (ro : RegOps) (H : Once.Spec.Name.CanonicalName → ℕ) (image : AbstractTrace) where
  open Assemble ldConst fr VP k ro H image using (Live; module Live; Rel; lift; AtO; stayO; module CJ; module CE; step-k0)
  open AssembleJmp ldConst fr VP k ro H image using (frames-kept; fkc-kept; fkc-refl; kept-×; kept-of; vk-eq)
  open AssembleBrt ldConst fr VP k ro H image using (SF; jump-SF; jump-k0)
  open VStack ldConst using (Keep0; keep0-trans; vtag-k0)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; Env; set; run; outOf)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; Susp)
  open Calls ldConst fr VP k ro H image using (FunP; module FunP; Frames; keepsA)
  open Once.LinCore.VCode.Emit.Placed.Placed fmt {FS} {ℕ} Data.Nat._≟_ ldConst fr VP using (At; AtS; stayS)
  module CT (P : FunP) = JointTagJ ldConst fr VP k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P) (FunP.LI P) (FunP.Pm P) (FunP.ps P) (FunP.nb P) image (FunP.FR P) (FunP.Bl P) (FunP.gpfit P) (FunP.slfit P) (FunP.bufit P)
  module CBK (P : FunP) = JointBrK ldConst fr VP k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P) (FunP.LI P) (FunP.Pm P) (FunP.ps P) (FunP.nb P) image (FunP.FR P) (FunP.Bl P) (FunP.gpfit P) (FunP.slfit P) (FunP.bufit P)
  private
    module CW (P : FunP) = Walk none (FunP.LI P) (FunP.Pm P)

  -- the environment past the tag, the arm the tag picks
  envT : Env → ℕ → ℕ → Mem → Env
  envT e d t m = set e d (outOf (run (instr-load (s-tag t) Output) m))

  -- ★ the tag and the branch on it, as one jump: two VCode steps, the frames and the placement kept
  step-tagJ : ∀ {d t d′ l₀ a₀ l₁ a₁ frm bl e m st fs} (L : Live (vstate frm bl (vtag d t ⨾ brt d′ l₀ a₀ l₁ a₁) e m st) fs)
            → (dd : (d ≡ᵇ d′) ≡ true)
            → (CE.once (Live.P L) d ≡ true → memN d (CW.jlive (Live.P L) (CE.pickL (Live.P L) t l₀ l₁) (CE.pickL (Live.P L) t a₀ a₁)) ≡ false)
            → CBK.Arm (Live.P L) bl (envT e d t m) (CE.pickL (Live.P L) t l₀ l₁) (CE.pickL (Live.P L) t a₀ a₁)
            → 0 < FunP.B (Live.P L)
            → Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps image M fs fs′) λ ch
              → Rel (stepS VP (stepS VP (vstate frm bl (vtag d t ⨾ brt d′ l₀ a₀ l₁ a₁) e m st))) fs′ × 1 ≤ chain-ctrls ch
  step-tagJ {d} {t} {d′} {l₀} {a₀} {l₁} {a₁} {frm} {bl} {e} {m} {st} {fs} L dd dead Ar bp =
    let P  = Live.P L
        Rn = Live.run L
        J  = CT.TagAt.tagJ P d t d′ l₀ a₀ l₁ a₁ frm bl e m st fs Rn dd dead Ar (kept-× P (frames-kept P st) (fkc-kept P fs)) (Live.frames L , fkc-refl P fs) bp
        σ₁ = CT.TagAt.σ₁ P d t d′ l₀ a₀ l₁ a₁ frm bl e m st fs Rn dd
        s₁ = CT.TagAt.s₁ P d t d′ l₀ a₀ l₁ a₁ frm bl e m st fs Rn dd
        sf : SF σ₁ (stepS VP σ₁)
        sf = subst (SF σ₁) (sym (CT.TagAt.s₂J P d t d′ l₀ a₀ l₁ a₁ frm bl e m st fs Rn dd))
               (jump-SF σ₁ (CE.pickL P t l₀ l₁) (CE.pickL P t a₀ a₁))
        a₁′ : AtS (FunP.fn P) st σ₁
        a₁′ = subst (AtS (FunP.fn P) st) s₁ (stayS (FunP.fn P) (vstate frm bl (vtag d t ⨾ brt d′ l₀ a₀ l₁ a₁) e m st) (Live.place L) tt)
        a₂ : AtO P st (stepS VP σ₁)
        a₂ = subst (λ z → AtO P z (stepS VP σ₁)) (proj₂ a₁′) (stayO P σ₁ (proj₁ a₁′) tt refl tt)
        R : Rel (stepS VP σ₁) (proj₁ (proj₂ J))
        R = lift L (proj₁ (proj₂ (proj₂ (proj₂ J))))
                 (subst (λ st₀ → Frames (FunP.B P) (keepsA P) (FunP.h P) st₀ (proj₁ (proj₂ J))) (sym (proj₂ sf)) (proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ J)))))))
                 (proj₁ sf) a₂
                 (kept-of L (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ J)))))) 
                    (keep0-trans {m} {VState.vmem σ₁} {VState.vmem (stepS VP σ₁)} (subst (λ z → Keep0 m (VState.vmem z)) s₁ (step-k0 {vstate frm bl (vtag d t ⨾ brt d′ l₀ a₀ l₁ a₁) e m st} refl (vtag-k0 d t e m)))
                       (vk-eq {σ₁} (CT.TagAt.s₂J P d t d′ l₀ a₀ l₁ a₁ frm bl e m st fs Rn dd) (jump-k0 σ₁ (CE.pickL P t l₀ l₁) (CE.pickL P t a₀ a₁)))))
    in proj₁ J , proj₁ (proj₂ J) , proj₁ (proj₂ (proj₂ J))
       , subst (λ σ′ → Rel (stepS VP σ′) (proj₁ (proj₂ J))) (sym s₁) R
       , proj₁ (proj₂ (proj₂ (proj₂ (proj₂ J))))
