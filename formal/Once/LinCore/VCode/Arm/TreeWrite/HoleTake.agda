-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.HoleTake — plan 0.159, the other tree walks: ★ THE NEXT HOLE TAKEN. A walk whose
-- waiting children wait in holes (`HoleWaits`) pops the next hole into `h` and takes the word it holds into `x`
-- (`vpop h ⨾ brt h endL takeL`, `vld x h 0 ⨾ jmp 1`), to block 1, whatever block 1 does with it: the lent copy's a
-- fresh cell, the prune's the test (`take-run`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc)
import Data.Nat
open import Data.List using (List; []; _∷_)
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (_,_)
import Data.Maybe.Base
import Data.Bool.Base
import Data.Unit.Base
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState; AllocState)
open import Once.Memory.HeapAddress using (HeapLocation)
open import Data.List.Membership.Propositional using (_∈_)

module Once.LinCore.VCode.Arm.TreeWrite.HoleTake (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Values fmt bw using (Id)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; vblock; VCode; vld; vpop; brt; jmp; _⨾_; module Step; module Machine)
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Machine.AddrCell
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Arm.Recursion.Push
import Once.LinCore.VCode.Arm.TreeWalk.Steps
import Once.LinCore.VCode.Trace.Residue

module HT {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; cellLoc)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; set; popM)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepS; stepsS; Susp; blockAt)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-hit)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (ldM)
  open Once.LinCore.VCode.Machine.AddrCell.AC fmt ans bw {FS} U ncty wordOf ldConst fr P using (addrPtr; ld-addr-step)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (brt-step; jump-eq; jmp-step; step+)
  open Once.LinCore.VCode.Arm.Recursion.Push.PP fmt ans bw {FS} U ncty wordOf ldConst fr P using (Stk; module Stk; stk-pop; out-pop; same-pop; pop-step; Same; module Same)
  open Once.LinCore.VCode.Arm.TreeWalk.Steps.TS fmt ans bw {FS} U ncty wordOf ldConst fr P using (stk-same)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; tr-step; VResR)

  private
    hpOf : Mem → HeapLocation → Data.Maybe.Base.Maybe W
    hpOf m = LocState.heapMem (Mem.loc m)

    tr-then : ∀ {N σ σ₁} → stepS P σ ≡ σ₁ → VResR σ → Tr N σ₁ → Tr (suc N) σ
    tr-then {N} e r t = tr-step r (subst (Tr N) (sym e) t)

  -- `B1` block 1's code
  module Take (frm : ℕ) (bl : List (VBlock ℕ)) (st : List Susp) (x h endL takeL : ℕ) (B1 : VCode ℕ) where
    popT takeC : VCode ℕ
    popT  = vpop h ⨾ brt h endL [] takeL []
    takeC = vld x h 0 ⨾ jmp 1 []

    -- ★ the pop and the take: the next hole into `h`, the word it holds into `x`, to block 1
    record TOut (e : Env) (mm : Mem) (a : AllocState {FS}) (M : ℕ → Data.Bool.Base.Bool) (rs : List W) (i : Id) (k : ℕ) (w : W) : Set where
      field
        m′   : Mem
        -- (the count a field: met where the run is opaque, `stepsS` cannot run on it, so a caller's spelling of the
        -- states meets this module's without the four steps run)
        N    : ℕ
        run  : stepsS P N (vstate frm bl popT e mm st) ≡ vstate frm bl B1 (set (set e h (addrPtr i k)) x w) m′ st
        same : Same mm m′
        stk  : Stk a M rs m′
        tr   : Tr N (vstate frm bl popT e mm st)

    take-run : blockAt bl takeL ≡ just (vblock [] takeC) → blockAt bl 1 ≡ just (vblock [] B1)
             → ∀ (e : Env) mm {a M rs} i k → Stk a M (addrPtr i k ∷ rs) mm → ∀ {w} → hpOf mm (cellLoc i k) ≡ just w → TOut e mm a M rs i k w
    take-run bt b1 e mm {a} {M} {rs} i k S {w} hw = record
      { m′ = m₂
      ; N = 4
      ; run = step+ 3 σ₀ σ₁ L1 (step+ 2 σ₁ σ₂ L2 (step+ 1 σ₂ σ₃ L3 (step+ 0 σ₃ σ₄ L4 refl)))
      ; same = record { s-heap = λ l → Same.s-heap SP l ; s-log = Same.s-log SP }
      ; stk = stk-same S₁ refl (λ _ _ → refl) (Stk.hlt S₁)
      ; tr = tr-then L1 (λ _ → Data.Unit.Base.tt) (tr-then L2 (λ _ → Data.Unit.Base.tt) (tr-then L3 (λ _ → Data.Unit.Base.tt) (tr-then L4 (λ _ → Data.Unit.Base.tt) (λ _ ())))) }
      where
        ap = addrPtr i k
        m₁ = popM mm
        e₁ = set e h ap
        e₂ = set e₁ x w
        m₂ = ldM m₁ ap w
        S₁ : Stk a M rs m₁
        S₁ = stk-pop mm S
        SP : Same mm m₁
        SP = same-pop mm S
        σ₀ σ₁ σ₂ σ₃ σ₄ : VState
        σ₀ = vstate frm bl popT e mm st
        σ₁ = vstate frm bl (brt h endL [] takeL []) e₁ m₁ st
        σ₂ = vstate frm bl takeC e₁ m₁ st
        σ₃ = vstate frm bl (jmp 1 []) e₂ m₂ st
        σ₄ = vstate frm bl B1 e₂ m₂ st
        L1 : stepS P σ₀ ≡ σ₁
        L1 = trans (pop-step frm bl (brt h endL [] takeL []) st h e mm (Stk.hlt S)) (cong (λ v → vstate frm bl (brt h endL [] takeL []) (set e h v) m₁ st) (out-pop mm S))
        L2 : stepS P σ₁ ≡ σ₂
        L2 = trans (brt-step frm bl st h endL [] takeL [] e₁ m₁ (set-hit e h ap) refl (Stk.hlt S₁)) (jump-eq σ₁ takeL [] bt refl)
        hw₁ : hpOf m₁ (cellLoc i k) ≡ just w
        hw₁ = trans (Same.s-heap SP (cellLoc i k)) hw
        L3 : stepS P σ₂ ≡ σ₃
        L3 = ld-addr-step frm bl (jmp 1 []) st x h i k e₁ m₁ (set-hit e h ap) hw₁ (Stk.hlt S₁)
        L4 : stepS P σ₃ ≡ σ₄
        L4 = jmp-step frm bl st 1 [] e₂ m₂ b1 refl (Stk.hlt S₁)
