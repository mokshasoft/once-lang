{-# OPTIONS --guardedness #-}

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.AssembleLoadBranch:
-- Plan 0.159: the load and the branch on its word (`VCode.Emit.LoadBranch`) at the relation: its two VCode
-- steps against the flat stretch, the frames below kept, the running function's frame, stack and placement.
------------------------------------------------------------------------

import Once.Spec.Name
open import Data.Nat using (ℕ; _<_; _≤_)
open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.List using (List; []; _∷_)
open import Data.Maybe using (Maybe; just; nothing; maybe′)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
import Data.Nat
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.LinCore.Core.FlatTypes using (Lit)

module Once.LinCore.VCode.Emit.AssembleLoadBranch (fmt : TargetNum) {FS : FrameSemantics} where

import Once.LinCore.VCode.Emit.Placed
open import Once.LinCore.VCode.Syntax fmt using (module Step; module Machine; VFun; vld; brt; _⨾_)
open import Once.LinCore.VCode.Compile.Alloc fmt using (memN; none; module Walk)
open import Once.LinCore.VCode.Emit.SuspendedCallers fmt {FS} using (module Calls)
open import Once.LinCore.VCode.Emit.Assemble fmt {FS} using (module Assemble)
open import Once.LinCore.VCode.Emit.AssembleCtrl fmt {FS} using (module AssembleJmp; module AssembleBrt)
open import Once.LinCore.VCode.Emit.PushedStack fmt {FS} using (module VStack)
open import Once.LinCore.VCode.Emit.LoadBranch fmt {FS} using (module JointLdBr)
open import Once.LinCore.VCode.Emit.BranchAny fmt {FS} using (module JointBrK)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open import Once.Adequacy.FlatEvents using (module FlatEventTrace)
open FlatStepsAPI {FS} using (FlatSteps)
open FlatEventTrace {FS} using (chain-ctrls)
open FlatMachine {FS} using (FlatState; tag-test; fetch; find-label)

module AssembleLdBrJ (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (VP : List (VFun ℕ)) (k : ℕ) (ro : RegOps) (H : Once.Spec.Name.CanonicalName → ℕ) (image : AbstractTrace) where
  open Assemble ldConst fr VP k ro H image using (Live; module Live; Rel; lift; AtO; stayO; module CJ; module CE; module CFu)
  open AssembleJmp ldConst fr VP k ro H image using (frames-kept; FKc; fkc-kept; fkc-refl; kept-×; kept-of; vk-eq)
  open AssembleBrt ldConst fr VP k ro H image using (SF; maybe-SF; jump-SF; jump-k0)
  open VStack ldConst using (Keep0; keep0-trans)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; faultS)
  open Calls ldConst fr VP k ro H image using (FunP; module FunP; Frames; keepsA)
  open Once.LinCore.VCode.Emit.Placed.Placed fmt {FS} {ℕ} Data.Nat._≟_ ldConst fr VP using (AtS; stayS)
  module CLB (P : FunP) = JointLdBr ldConst fr VP k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P) (FunP.LI P) (FunP.Pm P) (FunP.ps P) (FunP.nb P) image (FunP.FR P) (FunP.Bl P) (FunP.gpfit P) (FunP.slfit P) (FunP.bufit P)
  module CBK (P : FunP) = JointBrK ldConst fr VP k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P) (FunP.LI P) (FunP.Pm P) (FunP.ps P) (FunP.nb P) image (FunP.FR P) (FunP.Bl P) (FunP.gpfit P) (FunP.slfit P) (FunP.bufit P)

  module _ {h p j t l₀ a₀ l₁ a₁ frm bl e m st fs} (L : Live (vstate frm bl (vld h p j ⨾ brt t l₀ a₀ l₁ a₁) e m st) fs)
           {x} (ep : e p ≡ just x) (ok : CFu.memOk (Live.P L) h t p ≡ true) (E : CLB.MemBr (Live.P L) h p j t l₀ a₀ l₁ a₁)
           (dead : ∀ b → memN h (Walk.jlive none (FunP.LI (Live.P L)) (FunP.Pm (Live.P L)) (if b then l₀ else l₁) (if b then a₀ else a₁)) ≡ false) where
    private
      P  = Live.P L
      Rn = Live.run L
      module LB = CLB.LdBrAt P h p j t l₀ a₀ l₁ a₁ frm bl e m st fs Rn ep ok E dead

      -- the branch's step keeps the frame and the stack, at a word or at the stop
      sfK : ∀ τ z → SF τ (LB.K τ z)
      sfK τ true  = jump-SF τ l₀ a₀
      sfK τ false = jump-SF τ l₁ a₁
      sf : ∀ y → SF (LB.S₁ y) (stepS VP (LB.S₁ y))
      sf (just w) = subst (SF (LB.S₁ (just w))) (sym (LB.s₂ w))
                      (maybe-SF {LB.S₁ (just w)} (LB.K (LB.S₁ (just w))) (faultS (LB.S₁ (just w))) (tag-test (just w)) (sfK (LB.S₁ (just w))) (refl , refl))
      sf nothing  = refl , refl

      τ = LB.S₁ LB.mw

      -- (plan 0.159 arm 2) the load and the branch write no stack cell
      vV : ∀ y → Keep0 m (LB.V y)
      vV (just w) g = refl
      vV nothing  g = refl
      kt : ∀ τ′ my → Keep0 (VState.vmem τ′) (VState.vmem (Data.Maybe.maybe′ (LB.K τ′) (faultS τ′) my))
      kt τ′ (just true)  = jump-k0 τ′ l₀ a₀
      kt τ′ (just false) = jump-k0 τ′ l₁ a₁
      kt τ′ nothing      = λ g → refl
      kz : ∀ y → Keep0 (LB.V y) (VState.vmem (stepS VP (LB.S₁ y)))
      kz (just w) = vk-eq {LB.S₁ (just w)} (LB.s₂ w) (kt (LB.S₁ (just w)) (tag-test (just w)))
      kz nothing  = λ g → refl
      vk : Keep0 m (VState.vmem (stepS VP τ))
      vk = keep0-trans {m} {LB.V LB.mw} {VState.vmem (stepS VP τ)} (vV LB.mw) (kz LB.mw)
      at₁ : AtS (FunP.fn P) st τ
      at₁ = subst (AtS (FunP.fn P) st) LB.s₁ (stayS (FunP.fn P) LB.σ (Live.place L) tt)
      at₂ : AtO P st (stepS VP τ)
      at₂ = subst (λ z → AtO P z (stepS VP τ)) (proj₂ at₁) (stayO P τ (proj₁ at₁) tt refl tt)

    -- ★ two VCode steps, one flat stretch
    step-ldBr : (∀ q → fetch image q ≡ just (instr-ctrl (c-label (CE.lab P (CJ.Run.lab {P} Rn)))) → find-label image (CE.lab P (CJ.Run.lab {P} Rn)) ≡ just q)
              → CBK.Arm P bl (LB.e₂ LB.mw) l₀ a₀ → CBK.Arm P bl (LB.e₂ LB.mw) l₁ a₁ → 0 < FunP.B P
              → Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps image M fs fs′) λ ch
                → Rel (stepS VP (stepS VP (vstate frm bl (vld h p j ⨾ brt t l₀ a₀ l₁ a₁) e m st))) fs′ × 1 ≤ chain-ctrls ch
    step-ldBr flU A₀ A₁ bp =
      let (M , fs′ , ch , en , c , q) = LB.seg flU A₀ A₁ (kept-× P (frames-kept P st) (fkc-kept P fs)) (Live.frames L , fkc-refl P fs) bp
          R : Rel (stepS VP τ) fs′
          R = lift L en (subst (λ st₀ → Frames (FunP.B P) (keepsA P) (FunP.h P) st₀ fs′) (sym (proj₂ (sf LB.mw))) (proj₁ q)) (proj₁ (sf LB.mw)) at₂
                (kept-of L (proj₂ q) vk)
      in M , fs′ , ch , subst (λ σ′ → Rel (stepS VP σ′) fs′) (sym LB.s₁) R , c
