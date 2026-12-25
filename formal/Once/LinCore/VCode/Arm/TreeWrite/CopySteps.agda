-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.CopySteps — plan 0.159, the other tree walks, map B31: the lent copy's small blocks
-- run. The head (`vbumpt m wC ⨾ vst h 0 m ⨾ jmp 2`, D833 option a): a fresh cell, its pointer into the hole, to the node block
-- (`head-run`); a nil child's fill (`vst h 0 x`, the pop block's first: `fill-run`); the pop and the take (`vpop h ⨾
-- brt h endL takeL`, `vld x h 0 ⨾ jmp 1`): the next hole off the stack, its walked child (the word the waits left in
-- it) into `x`, to the head (`take-run`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _<_; _≤_)
import Data.Nat
import Data.Nat.Properties
open import Data.Bool.Base using (Bool; true; false)
open import Data.List using (List; []; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
import Data.Unit.Base
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState; AllocState; module AllocState; module MemOps)
open import Once.Memory.HeapAddress using (HeapLocation)
open import Data.List.Membership.Propositional using (_∈_)

module Once.LinCore.VCode.Arm.TreeWrite.CopySteps (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Values fmt bw using (Id; serial)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; vblock; VCode; vld; vst; vbumpt; vpop; brt; jmp; _⨾_; module Step; module Machine)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Machine.AddrCell
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Arm.Recursion.Push
import Once.LinCore.VCode.Arm.TreeWalk.Steps
import Once.LinCore.VCode.Arm.TreeWrite.CopyAlloc
import Once.LinCore.VCode.Trace.Residue

module CS {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; cellLoc; cellPtr)
  open MemOps {FS} using (writeHeapMem)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; set; popM)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepS; stepsS; Susp; blockAt)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-miss; set-hit)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (allocM; bumpt-step; stM; ldM; inb)
  open Once.LinCore.VCode.Machine.AddrCell.AC fmt ans bw {FS} U ncty wordOf ldConst fr P using (addrPtr; st-addr-step; ld-addr-step)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (brt-step; jump-eq; jmp-step; step+)
  open Once.LinCore.VCode.Arm.Recursion.Push.PP fmt ans bw {FS} U ncty wordOf ldConst fr P using (Stk; module Stk; stk-pop; out-pop; same-pop; pop-step; Same; module Same)
  open Once.LinCore.VCode.Arm.TreeWalk.Steps.TS fmt ans bw {FS} U ncty wordOf ldConst fr P using (stk-same)
  open Once.LinCore.VCode.Arm.TreeWrite.CopyAlloc.CA fmt ans bw {FS} U ncty wordOf ldConst fr P using (bump; stk-alloc; next-stk; size-stk; freed-stk; size-old)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; tr-step; VResR)

  Heap : Set
  Heap = HeapLocation → Maybe W

  hpOf : Mem → Heap
  hpOf m = LocState.heapMem (Mem.loc m)

  private
    tr-then : ∀ {N σ σ₁} → stepS P σ ≡ σ₁ → VResR σ → Tr N σ₁ → Tr (suc N) σ
    tr-then {N} e r t = tr-step r (subst (Tr N) (sym e) t)

  -- `x` the walked node, `m` the copy, `h` the hole; the blocks at `takeL`, `endL`, the node block's code `nodeB`
  module Blocks (frm : ℕ) (bl : List (VBlock ℕ)) (st : List Susp) (x m h wC endL takeL : ℕ) (nodeB : VCode ℕ)
                (h≢m : ¬ h ≡ m) (x≢h : ¬ x ≡ h) where
    headC popT takeC : VCode ℕ
    headC = vbumpt m wC ⨾ vst h 0 m ⨾ jmp 2 []
    popT  = vpop h ⨾ brt h endL [] takeL []
    takeC = vld x h 0 ⨾ jmp 1 []

    -- a hole: a word of a cell met before, live
    record Hole (a : AllocState {FS}) (M : ℕ → Bool) (i : Id) (k : ℕ) : Set where
      field
        lt  : k < AllocState.block-size a (serial i)
        fz  : M (serial i) ≡ false
        old : serial i < AllocState.next-heap-ref a

    -- ★ the head: a fresh cell (the next block), its pointer into the hole, to the node block
    record HOut (e : Env) (mm : Mem) (a : AllocState {FS}) (M : ℕ → Bool) (rs : List W) (i : Id) (k : ℕ) : Set where
      field
        e′   : Env
        m′   : Mem
        run  : stepsS P 3 (vstate frm bl headC e mm st) ≡ vstate frm bl nodeB e′ m′ st
        mE   : e′ m ≡ just (cellPtr (0 , AllocState.next-heap-ref a))
        keep : ∀ y → ¬ y ≡ m → e′ y ≡ e y
        heap : ∀ l → hpOf m′ l ≡ writeHeapMem (hpOf mm) (cellLoc i k) (cellPtr (0 , AllocState.next-heap-ref a)) l
        stk  : Stk (bump wC a) M rs m′
        log  : LocState.ev-log (Mem.loc m′) ≡ LocState.ev-log (Mem.loc mm)
        tr   : Tr 3 (vstate frm bl headC e mm st)

    head-run : blockAt bl 2 ≡ just (vblock [] nodeB) → ∀ (e : Env) mm {a M rs} (S : Stk a M rs mm) i k → e h ≡ just (addrPtr i k)
             → Hole a M i k → HOut e mm a M rs i k
    head-run b2 e mm {a} {M} {rs} S i k eh H = record
      { e′ = e₁ ; m′ = m₂ ; run = step+ 2 σ₀ σ₁ L1 (step+ 1 σ₁ σ₂ L2 (step+ 0 σ₂ σ₃ L3 refl))
      ; mE = trans (set-hit e m c′) (cong (λ n → just (cellPtr (0 , n))) (next-stk S))
      ; keep = λ y ne → set-miss e m c′ y (λ q → ne q)
      ; heap = λ l → cong (λ n → writeHeapMem (hpOf mm) (cellLoc i k) (cellPtr (0 , n)) l) (next-stk S)
      ; stk = stk-same (stk-alloc wC S) refl (λ _ _ → refl) (Stk.hlt S)
      ; log = refl
      ; tr = tr-then L1 (λ _ → Data.Unit.Base.tt) (tr-then L2 (λ _ → Data.Unit.Base.tt) (tr-then L3 (λ _ → Data.Unit.Base.tt) (λ _ ()))) }
      where
        c′ : W
        c′ = cellPtr (0 , AllocState.next-heap-ref (Mem.alloc mm))
        e₁ = set e m c′
        m₁ = allocM mm wC
        m₂ = stM m₁ (addrPtr i k) c′ (cellLoc i k)
        σ₀ σ₁ σ₂ σ₃ : VState
        σ₀ = vstate frm bl headC e mm st
        σ₁ = vstate frm bl (vst h 0 m ⨾ jmp 2 []) e₁ m₁ st
        σ₂ = vstate frm bl (jmp 2 []) e₁ m₂ st
        σ₃ = vstate frm bl nodeB e₁ m₂ st
        L1 : stepS P σ₀ ≡ σ₁
        L1 = bumpt-step frm bl (vst h 0 m ⨾ jmp 2 []) st m wC e mm (Stk.hlt S)
        old′ : serial i < AllocState.next-heap-ref (Mem.alloc mm)
        old′ = subst (serial i <_) (sym (next-stk S)) (Hole.old H)
        L2 : stepS P σ₁ ≡ σ₂
        L2 = st-addr-step frm bl (jmp 2 []) st h m i k e₁ m₁ (trans (set-miss e m c′ h h≢m) eh) (set-hit e m c′)
               (inb (Mem.alloc m₁) i k (trans (freed-stk S (serial i)) (Hole.fz H))
                    (subst (k <_) (sym (trans (size-old wC 1 (Mem.alloc mm) (serial i) old′) (size-stk S (serial i)))) (Hole.lt H)))
               (Stk.hlt S)
        L3 : stepS P σ₂ ≡ σ₃
        L3 = jmp-step frm bl st 2 [] e₁ m₂ b2 refl (Stk.hlt S)

    -- ★ a nil child's fill: `x` (nil) into the hole
    record FOut (e : Env) (mm : Mem) (a : AllocState {FS}) (M : ℕ → Bool) (rs : List W) (i : Id) (k : ℕ) (w : W) : Set where
      field
        m′   : Mem
        run  : stepS P (vstate frm bl (vst h 0 x ⨾ popT) e mm st) ≡ vstate frm bl popT e m′ st
        heap : ∀ l → hpOf m′ l ≡ writeHeapMem (hpOf mm) (cellLoc i k) w l
        stk  : Stk a M rs m′
        log  : LocState.ev-log (Mem.loc m′) ≡ LocState.ev-log (Mem.loc mm)

    fill-run : ∀ (e : Env) mm {a M rs} (S : Stk a M rs mm) i k {w} → e h ≡ just (addrPtr i k) → e x ≡ just w → Hole a M i k → FOut e mm a M rs i k w
    fill-run e mm {a} {M} {rs} S i k {w} eh ex H = record
      { m′ = stM mm (addrPtr i k) w (cellLoc i k)
      ; run = st-addr-step frm bl popT st h x i k e mm eh ex
                (inb (Mem.alloc mm) i k (trans (freed-stk S (serial i)) (Hole.fz H)) (subst (k <_) (sym (size-stk S (serial i))) (Hole.lt H))) (Stk.hlt S)
      ; heap = λ l → refl
      ; stk = stk-same S refl (λ _ _ → refl) (Stk.hlt S)
      ; log = refl }

    -- ★ the pop and the take: the next hole into `h`, the walked child it holds into `x`, to the head
    record TOut (e : Env) (mm : Mem) (a : AllocState {FS}) (M : ℕ → Bool) (rs : List W) (i : Id) (k : ℕ) (w : W) : Set where
      field
        m′   : Mem
        run  : stepsS P 4 (vstate frm bl popT e mm st) ≡ vstate frm bl headC (set (set e h (addrPtr i k)) x w) m′ st
        same : Same mm m′
        stk  : Stk a M rs m′
        tr   : Tr 4 (vstate frm bl popT e mm st)

    take-run : blockAt bl takeL ≡ just (vblock [] takeC) → blockAt bl 1 ≡ just (vblock [] headC)
             → ∀ (e : Env) mm {a M rs} i k → Stk a M (addrPtr i k ∷ rs) mm → ∀ {w} → hpOf mm (cellLoc i k) ≡ just w → TOut e mm a M rs i k w
    take-run bt b1 e mm {a} {M} {rs} i k S {w} hw = record
      { m′ = m₂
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
        σ₄ = vstate frm bl headC e₂ m₂ st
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
