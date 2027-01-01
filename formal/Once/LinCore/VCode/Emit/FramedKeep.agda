-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.FramedKeep — plan 0.159 step 4a (3e): THE VCODE MACHINE LEAVES THE PUSHED WORDS. Slot 0 of every frame is
-- kept by each instruction a framed function takes beside its pushes and pops (`FramedMem.Framed`), a store too, its pointer a
-- name's word and so off the stack (`framed-k0`), and so by a step of a code of them (`step-framed`): `FramedBelow`'s other half.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ)
open import Data.List.Base using (List)
open import Once.Spec.Numerics using (TargetNum)
open import Once.Spec.Name using (CanonicalName)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.LinCore.Core.FlatTypes using (Lit)
import Once.LinCore.VCode.Syntax

module Once.LinCore.VCode.Emit.FramedKeep (fmt : TargetNum) {FS : FrameSemantics} (ldConst : ∀ {b} → Lit b → AbstractInstr)
  (fr : Once.LinCore.VCode.Syntax.VFun fmt ℕ → ℕ) (VP : List (Once.LinCore.VCode.Syntax.VFun fmt ℕ)) (k : ℕ) (ro : RegOps) (H : CanonicalName → ℕ)
  (image : AbstractTrace) where

import Data.Nat
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Maybe.Base using (Maybe; just; nothing; maybe′)
open import Data.Product.Base using (proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; subst; sym)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open Once.LinCore.VCode.Syntax fmt using (module Step; module Machine; VCode; _⨾_; jmp; brt)
open import Once.LinCore.VCode.Emit.Frames {FS} using (Free; FreeB)
open import Once.LinCore.VCode.Emit.PushedStack fmt {FS} using (module VStack)
open import Once.LinCore.VCode.Emit.Assemble fmt {FS} using (module Assemble)
open import Once.LinCore.VCode.Emit.AssembleWords fmt {FS} using (module AssembleSt)
open import Once.LinCore.VCode.Emit.AssembleCtrl fmt {FS} using (module AssembleBrt)
open AssembleBrt ldConst fr VP k ro H image using (jump-k0)
open import Once.LinCore.VCode.Emit.FramedMem fmt {FS} ldConst using (FramedC; c-ins; c-jump; c-brt; Framed; NSE; f-mov; f-ld; f-st; f-addr; f-alloc; f-freec; f-lit; f-tag; f-code; f-z; f-nz; f-bumpt; f-room; f-fits; f-op)
open Assemble ldConst fr VP k ro H image using (LitC; lit-src; step-k0)
open AssembleSt ldConst fr VP k ro H image using (vst-k0)
open VStack ldConst
open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; module Mem; stepI; faultM)
open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; jumpS; faultS)

framed-k0 : LitC → ∀ {i} → Framed i → ∀ e m → NSE e → Keep0 m (proj₂ (stepI i e m))
framed-k0 lc (f-mov d s)      e m n = vmov-k0 d s e m
framed-k0 lc (f-ld d p j)     e m n = vld-k0 d p j e m
framed-k0 lc (f-st p j s)     e m n = vst-k0 p j s e m n
framed-k0 lc (f-addr d p j)   e m n = vaddr-k0 d p j e m
framed-k0 lc (f-alloc d j)    e m n = valloc-k0 d j e m
framed-k0 lc (f-freec f l j)  e m n = vfreec-k0 f l j e m
framed-k0 lc (f-lit d v _)    e m n = vlit-k0 d v e m (subst Free (sym (proj₂ (lit-src lc v))) (λ _ _ → tt)) (subst (FreeB 0) (sym (proj₂ (lit-src lc v))) (λ _ _ → tt))
framed-k0 lc (f-tag d t)      e m n = vtag-k0 d t e m
framed-k0 lc (f-code d ℓ)     e m n = vcode-k0 d ℓ e m
framed-k0 lc (f-z d s)        e m n = vz-k0 d s e m
framed-k0 lc (f-nz d s)       e m n = vnz-k0 d s e m
framed-k0 lc (f-bumpt d j)    e m n = vbumpt-k0 d j e m
framed-k0 lc (f-room j)       e m n = run-k0 (instr-list (l-room j)) m (λ _ _ → tt) (λ _ _ → tt)
framed-k0 lc f-fits           e m n = run-k0 (instr-list l-fits) m (λ _ _ → tt) (λ _ _ → tt)
framed-k0 lc (f-op s as rs q) e m n = vop-k0 s as rs e m q

-- each is a straight one
framed-step : ∀ {i} → Framed i → ∀ frm bl c e m st → stepS VP (vstate frm bl (i ⨾ c) e m st)
        ≡ (if LocState.halted (Mem.loc m) then vstate frm bl (i ⨾ c) e m st else vstate frm bl c (proj₁ (stepI i e m)) (proj₂ (stepI i e m)) st)
framed-step (f-mov d s) frm bl c e m st = refl
framed-step (f-ld d p j) frm bl c e m st = refl
framed-step (f-st p j s) frm bl c e m st = refl
framed-step (f-addr d p j) frm bl c e m st = refl
framed-step (f-alloc d j) frm bl c e m st = refl
framed-step (f-freec f l j) frm bl c e m st = refl
framed-step (f-lit d v q) frm bl c e m st = refl
framed-step (f-tag d t) frm bl c e m st = refl
framed-step (f-code d ℓ) frm bl c e m st = refl
framed-step (f-z d s) frm bl c e m st = refl
framed-step (f-nz d s) frm bl c e m st = refl
framed-step (f-bumpt d j) frm bl c e m st = refl
framed-step (f-room j) frm bl c e m st = refl
framed-step f-fits frm bl c e m st = refl
framed-step (f-op s as rs q) frm bl c e m st = refl

-- ★ a step
step-framed : LitC → ∀ {σ} → FramedC fr VP (VState.code σ) → NSE (VState.env σ) → Keep0 (VState.vmem σ) (VState.vmem (stepS VP σ))
step-framed lc {σ@(vstate frm bl (i ⨾ c) e m st)}               (c-ins F) n = step-k0 {σ} (framed-step F frm bl c e m st) (framed-k0 lc F e m n)
step-framed lc {σ@(vstate frm bl (jmp l as) e m st)}            c-jump    n = step-k0 {σ} {jumpS σ l as} refl (jump-k0 σ l as)
step-framed lc {σ@(vstate frm bl (brt t l₀ a₀ l₁ a₁) e m st)}   c-brt     n = step-k0 {σ} {to (e t)} refl (kept (e t))
  where
    arm : Maybe Bool → VState
    arm = maybe′ (λ z → if z then jumpS σ l₀ a₀ else jumpS σ l₁ a₁) (faultS σ)
    to : Maybe (StoredValue FS) → VState
    to = maybe′ (λ x → arm (FlatMachine.tag-test {FS} (just x))) (record σ { vmem = faultM m })
    two : ∀ o → Keep0 m (VState.vmem (arm o))
    two (just true)  = jump-k0 σ l₀ a₀
    two (just false) = jump-k0 σ l₁ a₁
    two nothing      = λ g → refl
    kept : ∀ o → Keep0 m (VState.vmem (to o))
    kept (just x) = two (FlatMachine.tag-test {FS} (just x))
    kept nothing  = λ g → refl
