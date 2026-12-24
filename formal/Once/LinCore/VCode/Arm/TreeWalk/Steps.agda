-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson
------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWalk.Steps — plan 0.159, the other tree walks W6: ★ THE WALK'S OWN STEPS. A word pushed
-- (`vpush`, `push-step`); a cell's word pushed unless null (`vpushz`: a null child left, `pushz-null`; a child's cell
-- pushed, `pushz-ptr`). The stack of waiting words (`Arm.Recursion.Push.PP.Stk`) is kept by any step that changes only
-- registers or the heap (`stk-same`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _+_)
import Data.Nat.Properties
open import Data.List using (List; []; _∷_)
open import Data.Unit.Base using (tt)
open import Data.Bool.Base using (false)
open import Data.Maybe.Base using (just; maybe′)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState; AllocState; SV-Tag; SV-Ptr)
open import Once.Memory.HeapAddress using (heap-loc)
open import Once.CCC.Machine.Flat using (module FlatMachine)

module Once.LinCore.VCode.Arm.TreeWalk.Steps (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Data.List.Membership.Propositional using (_∈_)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Values fmt bw using (Id)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VCode; vpush; vpushz; _⨾_; module Step; module Machine)
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Arm.Recursion.Push

module TS {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; cellLoc; cellPtr)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; mem; module Mem; pushM; pushzM; pushIf)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (vstate; stepS)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (step-run)
  open Once.LinCore.VCode.Arm.Recursion.Push.PP fmt ans bw {FS} U ncty wordOf ldConst fr P using (Stk; module Stk; StkF)

  -- ★ a register's word pushed
  push-step : ∀ frm bl c st s (e : Env) m {v} → e s ≡ just v → LocState.halted (Mem.loc m) ≡ false
            → stepS P (vstate frm bl (vpush s ⨾ c) e m st) ≡ vstate frm bl c e (pushM v m) st
  push-step frm bl c st s e m es h =
    trans (step-run refl h) (cong (λ q → vstate frm bl c (proj₁ q) (proj₂ q) st) (cong (maybe′ (λ x → e , pushM x m) (e , _)) es))

  -- the word at a cell's offset, as `vpushz` reads and tests it
  pz-eq : ∀ k i (m : Mem) → pushzM k (cellPtr i) m
        ≡ pushIf (FlatMachine.tag-test {FS} (LocState.heapMem (Mem.loc m) (cellLoc i k))) (LocState.heapMem (Mem.loc m) (cellLoc i k)) m
  pz-eq k i m = cong (λ o → pushIf (FlatMachine.tag-test {FS} (LocState.heapMem (Mem.loc m) (heap-loc _ o))) (LocState.heapMem (Mem.loc m) (heap-loc _ o)) m)
                     (Data.Nat.Properties.+-identityʳ k)

  pushz-run : ∀ frm bl c st p k i (e : Env) m → e p ≡ just (cellPtr i) → LocState.halted (Mem.loc m) ≡ false
            → stepS P (vstate frm bl (vpushz p k ⨾ c) e m st) ≡ vstate frm bl c e (pushzM k (cellPtr i) m) st
  pushz-run frm bl c st p k i e m ep h =
    trans (step-run refl h) (cong (λ q → vstate frm bl c (proj₁ q) (proj₂ q) st) (cong (maybe′ (λ x → e , pushzM k x m) (e , _)) ep))

  -- ★ a null child: nothing pushed
  pushz-null : ∀ frm bl c st p k i (e : Env) m → e p ≡ just (cellPtr i) → LocState.heapMem (Mem.loc m) (cellLoc i k) ≡ just (SV-Tag 0)
             → LocState.halted (Mem.loc m) ≡ false
             → stepS P (vstate frm bl (vpushz p k ⨾ c) e m st) ≡ vstate frm bl c e m st
  pushz-null frm bl c st p k i e m ep hz h =
    trans (pushz-run frm bl c st p k i e m ep h)
          (cong (λ q → vstate frm bl c e q st) (trans (pz-eq k i m) (cong (λ w → pushIf (FlatMachine.tag-test {FS} w) w m) hz)))

  -- ★ a child's cell: its word pushed
  pushz-ptr : ∀ frm bl c st p k i j (e : Env) m → e p ≡ just (cellPtr i) → LocState.heapMem (Mem.loc m) (cellLoc i k) ≡ just (cellPtr j)
            → LocState.halted (Mem.loc m) ≡ false
            → stepS P (vstate frm bl (vpushz p k ⨾ c) e m st) ≡ vstate frm bl c e (pushM (cellPtr j) m) st
  pushz-ptr frm bl c st p k i j e m ep hj h =
    trans (pushz-run frm bl c st p k i e m ep h)
          (cong (λ q → vstate frm bl c e q st) (trans (pz-eq k i m) (cong (λ w → pushIf (FlatMachine.tag-test {FS} w) w m) hj)))

  -- the stack's words read at stacks that agree
  stkF-cong : ∀ c rs {sm sm′ : _} → (∀ f k → sm f k ≡ sm′ f k) → StkF c rs sm → StkF c rs sm′
  stkF-cong c []       e t       = tt
  stkF-cong c (w ∷ rs) e (h , s) = trans (sym (e _ 0)) h , stkF-cong c rs e s

  -- ★ the stack kept by a step of registers or the heap alone
  stk-same : ∀ {a₀ M rs m m′} → Stk a₀ M rs m → Mem.alloc m′ ≡ Mem.alloc m
           → (∀ f k → LocState.stackMem (Mem.loc m′) f k ≡ LocState.stackMem (Mem.loc m) f k) → LocState.halted (Mem.loc m′) ≡ false
           → Stk a₀ M rs m′
  stk-same {a₀} {M} {rs} {m} {m′} S ea es h = record
    { al = trans ea (Stk.al S)
    ; sf = stkF-cong (AllocState.current-frame a₀) rs (λ f k → sym (es f k)) (Stk.sf S)
    ; hlt = h }
