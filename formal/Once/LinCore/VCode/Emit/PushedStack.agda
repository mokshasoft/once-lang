-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.PushedStack — plan 0.159 arm 2 (D827): ★ A BARE FUNCTION'S VCODE STEP KEEPS THE STACK.
--
-- The words a bare function pushed sit in slot 0 of its pushed frames, in the VCode memory and in the flat one
-- (`Assemble.Live.vstk`); the flat memory's stack is no part of `MemRel` (`Pub (AtStack …) = ⊥`). While the top is
-- pushed the running function is bare (`Joint.SlotsOK.bare`): its code is frameless (`Frames.fl-free`, `fl-freeB`),
-- and its VCode steps write no stack cell either — each one a flat instruction run on the VCode memory that writes
-- no slot (`run-k0`), or no memory at all; a SigOp a word one (D816, `pureW`: no buffer, no frame).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ)
open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.Maybe.Base using (Maybe; just; nothing; maybe′)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
import Data.List.Base
import Once.SigOp.Info
import Once.LinCore.Core.Syntax
import Data.Nat
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.LinCore.Core.FlatTypes using (Lit)
open import Once.Type using (fits-int; fits-float)

module Once.LinCore.VCode.Emit.PushedStack (fmt : TargetNum) {FS : FrameSemantics} where

open import Once.LinCore.VCode.Syntax fmt using (VIns; module Step; vmov; vld; vaddr; valloc; vbumpt; vfree; vfreec; vlit; vtag; vcode; vnz; vz; vop)
open import Once.LinCore.VCode.Emit.Frames {FS} using (Free; FreeB; Ok; OkB; exec-stack)
open FlatMachine {FS} using (gate-ok)
open AbstractExec {FS} using (exec-abstract)
open AllocState using (current-frame)

module VStack (ldConst : ∀ {b} → Lit b → AbstractInstr) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (W; Env; Mem; mem; module Mem; run; faultM; withI; withO; use; named; stepI;
                                                   nzRun; zRun; vopRun; wordRun; pureW; gets)

  -- slot 0 of every frame of the VCode memory's stack, kept
  Keep0 : Mem → Mem → Set
  Keep0 m m′ = ∀ g → LocState.stackMem (Mem.loc m′) g 0 ≡ LocState.stackMem (Mem.loc m) g 0

  keep0-refl : ∀ m → Keep0 m m
  keep0-refl m g = refl

  keep0-trans : ∀ {m₁ m₂ m₃} → Keep0 m₁ m₂ → Keep0 m₂ m₃ → Keep0 m₁ m₃
  keep0-trans a b g = trans (b g) (a g)

  -- a flat instruction that is `Free` and `FreeB` at slot 0, run on the VCode memory
  run-k0 : ∀ i m → Free i → FreeB 0 i → Keep0 m (run i m)
  run-k0 i (mem s al) F FB g = go (gate-ok i s al)
    where
      go : ∀ b → LocState.stackMem (Mem.loc (if b then mem (proj₁ (exec-abstract i s al)) (proj₂ (exec-abstract i s al)) else faultM (mem s al))) g 0
                 ≡ LocState.stackMem s g 0
      go true  = exec-stack 0 i s al (F s (current-frame al)) (FB s (current-frame al)) g
      go false = refl

  -- … or `Ok` and `OkB` at slot 0 where it runs (a store through a name's word: NS, off the stack)
  run-k0-at : ∀ i s al → Ok i s (current-frame al) → OkB i s (current-frame al) 0 → Keep0 (mem s al) (run i (mem s al))
  run-k0-at i s al o ob g = go (gate-ok i s al)
    where
      go : ∀ b → LocState.stackMem (Mem.loc (if b then mem (proj₁ (exec-abstract i s al)) (proj₂ (exec-abstract i s al)) else faultM (mem s al))) g 0
                 ≡ LocState.stackMem s g 0
      go true  = exec-stack 0 i s al o ob g
      go false = refl

  -- a register written
  withI-k0 : ∀ x m → Keep0 m (withI x m)
  withI-k0 x (mem s al) g = refl

  -- an operand's word, or a fault
  use-k0 : ∀ e n m (k : W → Env × Mem) → (∀ x → Keep0 m (proj₂ (k x))) → Keep0 m (proj₂ (use e n m k (e ,_)))
  use-k0 e n m k h = go (e n)
    where
      go : ∀ mx → Keep0 m (proj₂ (maybe′ k (e , faultM m) mx))
      go (just x) = h x
      go nothing  = λ g → refl

  -- ★ the straight VCode instructions of a bare function, one by one (a literal's load `Free` at slot 0, a SigOp a
  -- word one)
  vmov-k0 : ∀ d s e m → Keep0 m (proj₂ (stepI (vmov d s) e m))
  vmov-k0 d s e m = use-k0 e s m _ (λ x → keep0-refl m)

  vld-k0 : ∀ d p j e m → Keep0 m (proj₂ (stepI (vld d p j) e m))
  vld-k0 d p j e (mem s al) = use-k0 e p (mem s al) _ (λ x → run-k0 (load-at j) (withI x (mem s al)) (λ _ _ → _) (λ _ _ → _))

  vaddr-k0 : ∀ d p j e m → Keep0 m (proj₂ (stepI (vaddr d p j) e m))
  vaddr-k0 d p j e (mem s al) = use-k0 e p (mem s al) _ (λ x → run-k0 (addr-at j) (withI x (mem s al)) (λ _ _ → _) (λ _ _ → _))

  valloc-k0 : ∀ d j e m → Keep0 m (proj₂ (stepI (valloc d j) e m))
  valloc-k0 d j e m = run-k0 (instr-alloc-heap Output j) m (λ _ _ → _) (λ _ _ → _)

  vbumpt-k0 : ∀ d j e m → Keep0 m (proj₂ (stepI (vbumpt d j) e m))
  vbumpt-k0 d j e m = run-k0 (instr-list (l-bumpt Output j)) m (λ _ _ → _) (λ _ _ → _)

  vfree-k0 : ∀ p j e m → Keep0 m (proj₂ (stepI (vfree p j) e m))
  vfree-k0 p j e (mem s al) = use-k0 e p (mem s al) _ (λ x → run-k0 (instr-free-heap j) (withI x (mem s al)) (λ _ _ → _) (λ _ _ → _))

  vfreec-k0 : ∀ f l j e m → Keep0 m (proj₂ (stepI (vfreec f l j) e m))
  vfreec-k0 f l j e (mem s al) =
    use-k0 e f (mem s al) _ (λ x → use-k0 e l (mem s al) _ (λ y →
      run-k0 (instr-free-chain j Output Input1) (withI y (withO x (mem s al))) (λ _ _ → _) (λ _ _ → _)))

  vlit-k0 : ∀ {b} d (v : Lit b) e m → Free (ldConst v) → FreeB 0 (ldConst v) → Keep0 m (proj₂ (stepI (vlit d v) e m))
  vlit-k0 d v e m F FB = run-k0 (ldConst v) m F FB

  vtag-k0 : ∀ d t e m → Keep0 m (proj₂ (stepI (vtag d t) e m))
  vtag-k0 d t e m = run-k0 (instr-load-tag-lit t) m (λ _ _ → _) (λ _ _ → _)

  vcode-k0 : ∀ d ℓ e m → Keep0 m (proj₂ (stepI (vcode d ℓ) e m))
  vcode-k0 d ℓ e m = run-k0 (instr-load-code-addr ℓ) m (λ _ _ → _) (λ _ _ → _)

  nz-k0 : ∀ x m → Keep0 m (nzRun x m)
  nz-k0 (SV-Lit fits-int n) (mem s al) = run-k0 (instr-reg-op out-nz) (withO (SV-Lit fits-int n) (mem s al)) (λ _ _ → _) (λ _ _ → _)
  nz-k0 (SV-Lit fits-float n) (mem s al) = λ g → refl
  nz-k0 (SV-Tag t)  (mem s al) = λ g → refl
  nz-k0 (SV-Ptr l)  (mem s al) = λ g → refl
  nz-k0 (SV-Code c) (mem s al) = λ g → refl

  vnz-k0 : ∀ d s e m → Keep0 m (proj₂ (stepI (vnz d s) e m))
  vnz-k0 d s e m = use-k0 e s m _ (λ x → nz-k0 x m)

  vz-k0 : ∀ d s e m → Keep0 m (proj₂ (stepI (vz d s) e m))
  vz-k0 d s e (mem s₀ al) = use-k0 e s (mem s₀ al) _ (λ x → run-k0 (instr-reg-op out-z) (withO x (mem s₀ al)) (λ _ _ → _) (λ _ _ → _))

  -- a word SigOp: its value, the memory as it was or faulted
  vop-k0 : ∀ s as rs e m → pureW s ≡ true → Keep0 m (proj₂ (stepI (vop s as rs) e m))
  vop-k0 s as rs e m pw = go (gets e as)
    where
      if-k0 : ∀ b → Keep0 m (if b then m else faultM m)
      if-k0 true  g = refl
      if-k0 false g = refl
      wk : ∀ ws → Keep0 m (proj₂ (wordRun s ws m))
      wk ws = if-k0 (FlatMachine.present {FS} (decodeWs {FS} (Once.SigOp.Info.SigOpInfo.baseA (Once.LinCore.Core.Syntax.Sig.info s)) ws))
      vk : ∀ ws → Keep0 m (proj₂ (vopRun s ws (Data.List.Base.length rs) m))
      vk ws = subst (λ b → Keep0 m (proj₂ (if b then wordRun s ws m else Step.opRun {FS} {ℕ} Data.Nat._≟_ ldConst s ws (Data.List.Base.length rs) m))) (sym pw) (wk ws)
      go : ∀ mw → Keep0 m (proj₂ (maybe′ (λ ws → let r = vopRun s ws (Data.List.Base.length rs) m in Step.sets {FS} {ℕ} Data.Nat._≟_ ldConst e rs (proj₁ r) , proj₂ r) (e , faultM m) mw))
      go (just ws) = vk ws
      go nothing   = λ g → refl
