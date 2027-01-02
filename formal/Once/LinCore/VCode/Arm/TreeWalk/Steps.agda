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
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
import Data.Unit.Base
open import Data.Maybe.Base using (just; maybe′)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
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
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; vblock; VCode; vpush; vpushz; vpop; brt; _⨾_; module Step; module Machine)
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Arm.Recursion.Push
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Trace.Residue

module TS {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; cellLoc; cellPtr)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; mem; module Mem; pushM; pushzM; pushIf; set; popM)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepS; stepsS; jumpS; blockAt)
  open FlatMachine {FS} using (tag-test)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-hit)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (brt-step; jump-eq; step+)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; tr-step; steps-+)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (step-run)
  open Once.LinCore.VCode.Arm.Recursion.Push.PP fmt ans bw {FS} U ncty wordOf ldConst fr P using (Stk; module Stk; StkF; Same; stk-pop; out-pop; same-pop; pop-step)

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

  -- two runs, one after the other (over state variables: no machine step unfolded to compare them)
  steps-∘ : ∀ a b (σ τ υ : VState) → stepsS P a σ ≡ τ → stepsS P b τ ≡ υ → stepsS P (a + b) σ ≡ υ
  steps-∘ a b σ τ υ p q = trans (steps-+ a b σ) (trans (cong (stepsS P b) p) q)

  -- ★ THE POP BLOCK (`vpop x ⨾ brt x 3 [] 1 []`): the top word into `x`, to the end block at the null, to the node
  -- block at a node
  -- (the pop block at any head label `hL`: a walk at a base label, `TreeRead.D′`)
  pop-runH : ∀ frm bl st x (endL hL : ℕ) (endC nodeC : VCode ℕ) → blockAt bl endL ≡ just (vblock [] endC) → blockAt bl hL ≡ just (vblock [] nodeC)
          → ∀ (e : Env) m {a₀ M w rs z} → Stk a₀ M (w ∷ rs) m → tag-test (just w) ≡ just z
          → (stepsS P 2 (vstate frm bl (vpop x ⨾ brt x endL [] hL []) e m st) ≡ vstate frm bl (if z then endC else nodeC) (set e x w) (popM m) st)
            × Stk a₀ M rs (popM m) × Same m (popM m) × Tr 2 (vstate frm bl (vpop x ⨾ brt x endL [] hL []) e m st)
  pop-runH frm bl st x endL hL endC nodeC b3 b1 e m {a₀} {M} {w} {rs} {z} S tz =
    step+ 1 σ₀ σ₁ L (step+ 0 σ₁ σ₂ (trans (brt-step frm bl st x endL [] hL [] e₁ m₁ (set-hit e x w) tz (Stk.hlt S₁)) (jmp z)) refl)
    , S₁ , same-pop m S
    , tr-step (λ _ → Data.Unit.Base.tt) (subst (Tr 1) (sym L) (tr-step (λ _ → Data.Unit.Base.tt) (λ _ ())))
    where
      m₁ : Mem
      m₁ = popM m
      e₁ : Env
      e₁ = set e x w
      S₁ : Stk a₀ M rs m₁
      S₁ = stk-pop m S
      σ₀ σ₁ σ₂ : VState
      σ₀ = vstate frm bl (vpop x ⨾ brt x endL [] hL []) e m st
      σ₁ = vstate frm bl (brt x endL [] hL []) e₁ m₁ st
      σ₂ = vstate frm bl (if z then endC else nodeC) e₁ m₁ st
      L : stepS P σ₀ ≡ σ₁
      L = trans (pop-step frm bl (brt x endL [] hL []) st x e m (Stk.hlt S)) (cong (λ v → vstate frm bl (brt x endL [] hL []) (set e x v) m₁ st) (out-pop m S))
      jmp : ∀ b → (if b then jumpS σ₁ endL [] else jumpS σ₁ hL []) ≡ vstate frm bl (if b then endC else nodeC) e₁ m₁ st
      jmp true  = jump-eq σ₁ endL [] b3 refl
      jmp false = jump-eq σ₁ hL [] b1 refl

  pop-runL : ∀ frm bl st x (endL : ℕ) (endC nodeC : VCode ℕ) → blockAt bl endL ≡ just (vblock [] endC) → blockAt bl 1 ≡ just (vblock [] nodeC)
          → ∀ (e : Env) m {a₀ M w rs z} → Stk a₀ M (w ∷ rs) m → tag-test (just w) ≡ just z
          → (stepsS P 2 (vstate frm bl (vpop x ⨾ brt x endL [] 1 []) e m st) ≡ vstate frm bl (if z then endC else nodeC) (set e x w) (popM m) st)
            × Stk a₀ M rs (popM m) × Same m (popM m) × Tr 2 (vstate frm bl (vpop x ⨾ brt x endL [] 1 []) e m st)
  pop-runL frm bl st x endL = pop-runH frm bl st x endL 1

  pop-run : ∀ frm bl st x (endC nodeC : VCode ℕ) → blockAt bl 3 ≡ just (vblock [] endC) → blockAt bl 1 ≡ just (vblock [] nodeC)
          → ∀ (e : Env) m {a₀ M w rs z} → Stk a₀ M (w ∷ rs) m → tag-test (just w) ≡ just z
          → (stepsS P 2 (vstate frm bl (vpop x ⨾ brt x 3 [] 1 []) e m st) ≡ vstate frm bl (if z then endC else nodeC) (set e x w) (popM m) st)
            × Stk a₀ M rs (popM m) × Same m (popM m) × Tr 2 (vstate frm bl (vpop x ⨾ brt x 3 [] 1 []) e m st)
  pop-run frm bl st x = pop-runL frm bl st x 3
