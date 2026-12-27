-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson
------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWalk.Call — plan 0.159, the other tree walks W6: ★ A WALK FUNCTION'S CALL, from its body's
-- run (`Arm.Walk.Call.Call`'s form, the body abstract). From the caller at `vcall`, the function's frame entered; where
-- its body runs from the entry to `ret (acc ∷ [])`, the answer's word at `acc`, the cells freed and the residue along
-- (`BodyRun`), the call returns past the frame's gate: the caller's next code, the answer bound, the cells freed, every
-- other word kept. Each tree walk's function (sum, height, …) gives its body's run.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_)
open import Data.List using (List; []; _∷_)
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Data.Unit.Base using (tt)
import Data.Bool.Base
open import Data.Bool.Base using (false)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState; AllocState; module AllocState)
open import Once.CCC.Machine.Flat using (module FlatMachine)

module Once.LinCore.VCode.Arm.TreeWalk.Call (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Data.List.Membership.Propositional using (_∈_)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Values fmt bw using (Id)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; ret; vcall; _⨾_; module Step; module Machine)
open import Once.Spec.Name using (CanonicalName)
open import Once.CCC.Label using (e-fn)
import Once.LinCore.VCode.Machine.Leave
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Arm.Monoid.Function
import Once.LinCore.VCode.Arm.Walk.Loop
import Once.LinCore.VCode.Trace.Residue

module TWC {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
           (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
           (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; mem; module Mem; set; sets; gets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepS; stepsS; findFn; Susp; susp; ∅; enterM)
  open Once.LinCore.VCode.Machine.Leave fmt {FS} ldConst fr using (leaveM-ok)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (Freed; module Freed; step+)
  open Once.LinCore.VCode.Arm.Monoid.Function.C fmt ans bw {FS} U ncty wordOf ldConst fr P using (ret-step; ret0-step; call-step)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; tr-+)
  open Once.LinCore.VCode.Arm.Walk.Loop.WL fmt ans bw {FS} U ncty wordOf ldConst fr P using (tr-then; steps-then)

  -- ★ the body's run: from the entry, at the parameters' words, to `ret (acc ∷ [])`, `w` at `acc`, the cells freed
  BodyRun : (F : VFun ℕ) (acc : ℕ) → List Susp → Env → Mem → W → List Id → Set
  BodyRun F acc st eP mE w is =
    Σ ℕ λ N → Σ Env λ e′ → Σ Mem λ m′ → stepsS P N (vstate (fr F) (VFun.blocks F) (VFun.entry F) eP mE st)
                                          ≡ vstate (fr F) (VFun.blocks F) (ret (acc ∷ [])) e′ m′ st
      × e′ acc ≡ just w × Freed mE m′ is × Tr N (vstate (fr F) (VFun.blocks F) (VFun.entry F) eP mE st)

  -- ★★ THE CALL OF A WALK FUNCTION, from its body's run
  callAt : ∀ (F : VFun ℕ) (g : CanonicalName) (acc : ℕ) → findFn P (e-fn g) ≡ just F
         → ∀ frm₀ bl₀ cK st₀ (e₀ : Env) m₀ as r ws {w is}
         → gets e₀ as ≡ just ws → LocState.halted (Mem.loc m₀) ≡ false
         → BodyRun F acc (susp frm₀ bl₀ e₀ cK (r ∷ []) ∷ st₀) (sets ∅ (VFun.params F) ws) (enterM (fr F) m₀) w is
         → Σ ℕ λ N → Σ Mem λ m′ → stepsS P N (vstate frm₀ bl₀ (vcall g as (r ∷ []) ⨾ cK) e₀ m₀ st₀)
             ≡ vstate frm₀ bl₀ cK (set e₀ r w) m′ st₀
             × Freed m₀ m′ is
             × Tr N (vstate frm₀ bl₀ (vcall g as (r ∷ []) ⨾ cK) e₀ m₀ st₀)
  callAt F g acc fF frm₀ bl₀ cK st₀ e₀ m₀ as r ws {w} {is} eg hm (N₁ , e′ , m′ , R1 , ea , FD , TR) =
    suc (N₁ + 1) , mF
    , step+ (N₁ + 1) σ₀ σ₁ S1 (steps-then N₁ 1 σ₁ σR _ R1 (step+ 0 σR _ RT refl))
    , record { f-miss = Freed.f-miss FD ; f-hit = Freed.f-hit FD ; f-M = Freed.f-M FD
             ; f-al = cong (FlatMachine.leave-frame {FS}) (Freed.f-al FD) ; f-M-miss = Freed.f-M-miss FD
             ; f-hlt = Freed.f-hlt FD ; f-log = Freed.f-log FD }
    , tr-then S1 (λ _ → tt) (tr-+ TR (subst (Tr 1) (sym R1) (tr-then RT (λ _ → tt) (λ _ ()))))
    where
      stF = susp frm₀ bl₀ e₀ cK (r ∷ []) ∷ st₀
      eP = sets ∅ (VFun.params F) ws
      mE = enterM (fr F) m₀
      σ₀ = vstate frm₀ bl₀ (vcall g as (r ∷ []) ⨾ cK) e₀ m₀ st₀
      σ₁ = vstate (fr F) (VFun.blocks F) (VFun.entry F) eP mE stF
      σR = vstate (fr F) (VFun.blocks F) (ret (acc ∷ [])) e′ m′ stF
      S1 : stepS P σ₀ ≡ σ₁
      S1 = call-step frm₀ bl₀ cK st₀ g as (r ∷ []) e₀ m₀ fF eg hm
      fsm : AllocState.frame-slots (Mem.alloc m′) ≡ fr F
      fsm = cong AllocState.frame-slots (Freed.f-al FD)
      mkm : FlatMachine.by-call {FS} (AllocState.marks (Mem.alloc m′)) ≡ Data.Bool.Base.true
      mkm = cong (λ a → FlatMachine.by-call {FS} (AllocState.marks a)) (Freed.f-al FD)
      mF = mem (Mem.loc m′) (FlatMachine.leave-frame {FS} (Mem.alloc m′))
      RT : stepS P σR ≡ vstate frm₀ bl₀ cK (set e₀ r w) mF st₀
      RT = trans (ret-step (fr F) (VFun.blocks F) acc e′ m′ frm₀ bl₀ e₀ cK (r ∷ []) st₀ ea (Freed.f-hlt FD))
                 (cong (λ q → vstate frm₀ bl₀ cK (set e₀ r w) q st₀) (leaveM-ok (fr F) m′ mkm fsm))

  -- ★ …of one answering nothing (a tree's free), from its body's run to `ret []`: the caller's names as they were
  callNone : ∀ (F : VFun ℕ) (g : CanonicalName) → findFn P (e-fn g) ≡ just F
           → ∀ frm₀ bl₀ cK st₀ (e₀ : Env) m₀ as ws {is}
           → gets e₀ as ≡ just ws → LocState.halted (Mem.loc m₀) ≡ false
           → (Σ ℕ λ N → Σ Env λ e′ → Σ Mem λ m′
                → stepsS P N (vstate (fr F) (VFun.blocks F) (VFun.entry F) (sets ∅ (VFun.params F) ws) (enterM (fr F) m₀) (susp frm₀ bl₀ e₀ cK [] ∷ st₀))
                  ≡ vstate (fr F) (VFun.blocks F) (ret []) e′ m′ (susp frm₀ bl₀ e₀ cK [] ∷ st₀)
                × Freed (enterM (fr F) m₀) m′ is
                × Tr N (vstate (fr F) (VFun.blocks F) (VFun.entry F) (sets ∅ (VFun.params F) ws) (enterM (fr F) m₀) (susp frm₀ bl₀ e₀ cK [] ∷ st₀)))
           → Σ ℕ λ N → Σ Mem λ m′ → stepsS P N (vstate frm₀ bl₀ (vcall g as [] ⨾ cK) e₀ m₀ st₀) ≡ vstate frm₀ bl₀ cK e₀ m′ st₀
             × Freed m₀ m′ is
             × Tr N (vstate frm₀ bl₀ (vcall g as [] ⨾ cK) e₀ m₀ st₀)
  callNone F g fF frm₀ bl₀ cK st₀ e₀ m₀ as ws {is} eg hm (N₁ , e′ , m′ , R1 , FD , TR) =
    suc (N₁ + 1) , mF
    , step+ (N₁ + 1) σ₀ σ₁ S1 (steps-then N₁ 1 σ₁ σR _ R1 (step+ 0 σR _ RT refl))
    , record { f-miss = Freed.f-miss FD ; f-hit = Freed.f-hit FD ; f-M = Freed.f-M FD
             ; f-al = cong (FlatMachine.leave-frame {FS}) (Freed.f-al FD) ; f-M-miss = Freed.f-M-miss FD
             ; f-hlt = Freed.f-hlt FD ; f-log = Freed.f-log FD }
    , tr-then S1 (λ _ → tt) (tr-+ TR (subst (Tr 1) (sym R1) (tr-then RT (λ _ → tt) (λ _ ()))))
    where
      stF = susp frm₀ bl₀ e₀ cK [] ∷ st₀
      eP = sets ∅ (VFun.params F) ws
      mE = enterM (fr F) m₀
      σ₀ = vstate frm₀ bl₀ (vcall g as [] ⨾ cK) e₀ m₀ st₀
      σ₁ = vstate (fr F) (VFun.blocks F) (VFun.entry F) eP mE stF
      σR = vstate (fr F) (VFun.blocks F) (ret []) e′ m′ stF
      S1 : stepS P σ₀ ≡ σ₁
      S1 = call-step frm₀ bl₀ cK st₀ g as [] e₀ m₀ fF eg hm
      fsm : AllocState.frame-slots (Mem.alloc m′) ≡ fr F
      fsm = cong AllocState.frame-slots (Freed.f-al FD)
      mkm : FlatMachine.by-call {FS} (AllocState.marks (Mem.alloc m′)) ≡ Data.Bool.Base.true
      mkm = cong (λ a → FlatMachine.by-call {FS} (AllocState.marks a)) (Freed.f-al FD)
      mF = mem (Mem.loc m′) (FlatMachine.leave-frame {FS} (Mem.alloc m′))
      RT : stepS P σR ≡ vstate frm₀ bl₀ cK e₀ mF st₀
      RT = trans (ret0-step (fr F) (VFun.blocks F) e′ m′ frm₀ bl₀ e₀ cK st₀ (Freed.f-hlt FD))
                 (cong (λ q → vstate frm₀ bl₀ cK e₀ q st₀) (leaveM-ok (fr F) m′ mkm fsm))
