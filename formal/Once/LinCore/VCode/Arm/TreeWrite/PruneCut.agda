-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.PruneCut — plan 0.159, the other tree walks, prune B: ★ A CUT. A node the test cuts
-- (`Lowering.TreeWrite.Prune`'s `cutL` block, `vtag t null ⨾ vst h 0 t ⨾ jmp freeL`): a null into its hole, its parent's
-- link to it, then to the in-line free of the cut tree (`cut-run`; the free: `TreeWalk.PruneFree`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _<_)
import Data.Nat
open import Data.List using (List; []; _∷_)
open import Data.Maybe.Base using (just)
import Data.Maybe.Base
open import Data.Bool.Base using (false)
import Data.Bool.Base
open import Data.Product.Base using (_,_)
import Data.Unit.Base
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; subst)
open import Relation.Nullary using (¬_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState; AllocState; module AllocState; module MemOps; SV-Tag)
open import Once.Memory.HeapAddress using (HeapLocation)
open import Data.List.Membership.Propositional using (_∈_)

module Once.LinCore.VCode.Arm.TreeWrite.PruneCut (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Values fmt bw using (Id; serial)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; vblock; VCode; vst; vtag; jmp; _⨾_; module Step; module Machine)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (nullTag)
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Machine.AddrCell
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Arm.Recursion.Push
import Once.LinCore.VCode.Arm.TreeWalk.Steps
import Once.LinCore.VCode.Trace.Residue

module PCt {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
           (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
           (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; cellLoc)
  open MemOps {FS} using (writeHeapMem)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; set)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepS; stepsS; Susp; blockAt)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-miss; set-hit)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (tag-step; tagM; stM; inb)
  open Once.LinCore.VCode.Machine.AddrCell.AC fmt ans bw {FS} U ncty wordOf ldConst fr P using (addrPtr; st-addr-step)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (jmp-step; step+)
  open Once.LinCore.VCode.Arm.Recursion.Push.PP fmt ans bw {FS} U ncty wordOf ldConst fr P using (Stk; module Stk)
  open Once.LinCore.VCode.Arm.TreeWalk.Steps.TS fmt ans bw {FS} U ncty wordOf ldConst fr P using (stk-same)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; tr-step; VResR)

  null : W
  null = SV-Tag nullTag

  private
    hpOf : Mem → HeapLocation → Data.Maybe.Base.Maybe W
    hpOf m = LocState.heapMem (Mem.loc m)

    tr-then : ∀ {N σ σ₁} → stepS P σ ≡ σ₁ → VResR σ → Tr N σ₁ → Tr (suc N) σ
    tr-then {N} e r t = tr-step r (subst (Tr N) (sym e) t)

  -- `B` the free's first block, at `freeL`
  module Cut (frm : ℕ) (bl : List (VBlock ℕ)) (st : List Susp) (t h freeL : ℕ) (B : VCode ℕ) (h≢t : ¬ h ≡ t) where
    cutC : VCode ℕ
    cutC = vtag t nullTag ⨾ vst h 0 t ⨾ jmp freeL []

    -- ★ what a cut gives: a null in the hole, `t` null, the stack and the rest of the heap as they were
    record COut (e : Env) (mm : Mem) (a : AllocState {FS}) (M : ℕ → Data.Bool.Base.Bool) (rs : List W) (i : Id) (k : ℕ) : Set where
      field
        m′   : Mem
        run  : stepsS P 3 (vstate frm bl cutC e mm st) ≡ vstate frm bl B (set e t null) m′ st
        heap : ∀ l → hpOf m′ l ≡ writeHeapMem (hpOf mm) (cellLoc i k) null l
        al   : Mem.alloc m′ ≡ Mem.alloc mm
        stk  : Stk a M rs m′
        log  : LocState.ev-log (Mem.loc m′) ≡ LocState.ev-log (Mem.loc mm)
        tr   : Tr 3 (vstate frm bl cutC e mm st)

    cut-run : blockAt bl freeL ≡ just (vblock [] B) → ∀ (e : Env) mm {a M rs} (S : Stk a M rs mm) i k → e h ≡ just (addrPtr i k)
            → AllocState.freed (Mem.alloc mm) (serial i) ≡ false → k < AllocState.block-size (Mem.alloc mm) (serial i)
            → COut e mm a M rs i k
    cut-run bF e mm {a} {M} {rs} S i k eh fz lt = record
      { m′ = m₂ ; run = step+ 2 σ₀ σ₁ L1 (step+ 1 σ₁ σ₂ L2 (step+ 0 σ₂ σ₃ L3 refl))
      ; heap = λ l → refl ; al = refl
      ; stk = stk-same S refl (λ _ _ → refl) (Stk.hlt S) ; log = refl
      ; tr = tr-then L1 (λ _ → Data.Unit.Base.tt) (tr-then L2 (λ _ → Data.Unit.Base.tt) (tr-then L3 (λ _ → Data.Unit.Base.tt) (λ _ ()))) }
      where
        e₁ = set e t null
        m₁ = tagM mm nullTag
        m₂ = stM m₁ (addrPtr i k) null (cellLoc i k)
        σ₀ σ₁ σ₂ σ₃ : VState
        σ₀ = vstate frm bl cutC e mm st
        σ₁ = vstate frm bl (vst h 0 t ⨾ jmp freeL []) e₁ m₁ st
        σ₂ = vstate frm bl (jmp freeL []) e₁ m₂ st
        σ₃ = vstate frm bl B e₁ m₂ st
        L1 : stepS P σ₀ ≡ σ₁
        L1 = tag-step frm bl (vst h 0 t ⨾ jmp freeL []) st t nullTag e mm (Stk.hlt S)
        L2 : stepS P σ₁ ≡ σ₂
        L2 = st-addr-step frm bl (jmp freeL []) st h t i k e₁ m₁ (trans (set-miss e t null h h≢t) eh) (set-hit e t null)
               (inb (Mem.alloc m₁) i k fz lt) (Stk.hlt S)
        L3 : stepS P σ₂ ≡ σ₃
        L3 = jmp-step frm bl st freeL [] e₁ m₂ bF refl (Stk.hlt S)
