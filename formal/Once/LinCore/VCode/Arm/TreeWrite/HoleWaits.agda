-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.HoleWaits — plan 0.159, the other tree walks, prune B E3: ★ A NODE'S WAITING
-- CHILDREN, EACH WAITING IN A HOLE (`Lowering.TreeDown.Apart` with `pushAddr`: a child's word into `u` by the load
-- code `ld`, the branch on its tag, the push block: the address of the child's field of the cell `m`). The stack gains,
-- for each child that is a node, the hole it waits in (`pushH`, the last on top); the heap as the loads leave it (`hwQ`
-- of each load's `hw`); every name but `u` and `t` kept (`waits-run`). The loads are the instance's (`ldR`, carrying its
-- facts `Ok`): the lent copy's read the walked node and write the copy's field (`CopyWaits`), the owned prune's read the
-- node itself, whose fields are the holes (`PruneWaits`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _<_)
import Data.Nat
import Data.List.Relation.Unary.Any
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.List using (List; []; _∷_; _++_; map)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; SV-Ptr; AbstractInstr; LocState; module LocState; AllocState)
open import Once.CCC.Machine.Locations using (AtDynamic)
open import Once.Memory.HeapAddress using (HeapLocation)
open import Data.List.Membership.Propositional using (_∈_)

module Once.LinCore.VCode.Arm.TreeWrite.HoleWaits (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (LF)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mmu; minl; minr; serial)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; vblock; VCode; vaddr; brt; vpush; jmp; _⨾_; module Step; module Machine)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Arm.Recursion.Push
import Once.LinCore.VCode.Arm.TreeWalk.Steps
import Once.LinCore.VCode.Arm.TreeWalk.Pushes
import Once.LinCore.VCode.Arm.TreeWalk.NodeLent
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Machine.AddrCell
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Trace.Residue

module HW {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) {G : LF} where
  open Rel {FS} U wordOf using (W; cellLoc; cellPtr)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; set; pushM)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepS; stepsS; Susp; blockAt; jumpS)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-miss; set-hit)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (ldM; ltb)
  open Once.LinCore.VCode.Machine.AddrCell.AC fmt ans bw {FS} U ncty wordOf ldConst fr P using (addrPtr; vaddr-step)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (brt-step; jump-eq; jmp-step; step+)
  open Once.LinCore.VCode.Arm.Recursion.Push.PP fmt ans bw {FS} U ncty wordOf ldConst fr P using (Stk; module Stk; stk-push; enterN)
  open Once.LinCore.VCode.Arm.TreeWalk.Steps.TS fmt ans bw {FS} U ncty wordOf ldConst fr P using (push-step; stk-same)
  open Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (T; treeW; isNil)
  open Once.LinCore.VCode.Arm.TreeWalk.NodeLent.NL fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (tag-tree)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; tr-step; tr-+)
  open Lowering U ncty using (cellOff)

  Heap : Set
  Heap = HeapLocation → Maybe W

  hpOf : Mem → Heap
  hpOf m = LocState.heapMem (Mem.loc m)

  -- a subtree waiting, and the hole it waits in
  Pend : Set
  Pend = (MV T × ℕ) × HeapLocation

  holeW : HeapLocation → W
  holeW hl = SV-Ptr (AtDynamic hl)

  stkH : List Pend → List W
  stkH = map (λ pd → holeW (proj₂ pd))

  private
    size-enterN : ∀ k (a : AllocState {FS}) y → AllocState.block-size (enterN k a) y ≡ AllocState.block-size a y
    size-enterN zero    a y = refl
    size-enterN (suc k) a y = size-enterN k a y

  -- (a block's size, read through the stack's allocator)
  bs-of : ∀ {a₀ M rs mm} → Stk a₀ M rs mm → ∀ y → AllocState.block-size (Mem.alloc mm) y ≡ AllocState.block-size a₀ y
  bs-of {a₀} {M} {rs} S y = trans (cong (λ a → AllocState.block-size a y) (Stk.al S)) (size-enterN (Data.List.length rs) a₀ y)

  -- `x` the walked node, `m` the cell whose fields are the holes, `u` the name a child is tested in, `t` the address's,
  -- `wC` the cell's width, `K` the code after the last child, `ld` a child's load into `u`
  module Wait (frm : ℕ) (bl : List (VBlock ℕ)) (st : List Susp) (x m u t wC : ℕ) (K : VCode ℕ) (ld : ℕ → VCode ℕ → VCode ℕ) where

    -- the address of `m`'s word at offset `o`, pushed
    pushO : ℕ → VCode ℕ → VCode ℕ
    pushO zero    k = vpush m ⨾ k
    pushO (suc o) k = vaddr t m (suc o) ⨾ vpush t ⨾ k

    -- the waits' code from push block `n`
    wts : ℕ → List ℕ → VCode ℕ
    wts n []       = K
    wts n (q ∷ qs) = ld q (brt u (suc n) [] n [])

    WB : ℕ → List ℕ → Set
    WB n []       = ⊤
    WB n (q ∷ qs) = (blockAt bl n ≡ just (vblock [] (pushO (cellOff wC q) (jmp (suc n) []))))
                  × (blockAt bl (suc n) ≡ just (vblock [] (wts (2 + n) qs))) × WB (2 + n) qs

    -- the holes pushed (the children that are nodes, the last on top)
    pushH : Id → List ℕ → List (MV T × ℕ) → List Pend → List Pend
    pushH c []       ks                             pend = pend
    pushH c (q ∷ qs) []                             pend = pend
    pushH c (q ∷ qs) ((mmu j (minl o) , n) ∷ ks)    pend = pushH c qs ks pend
    pushH c (q ∷ qs) ((mmu j (minr pv) , n) ∷ ks)   pend = pushH c qs ks (((mmu j (minr pv) , n) , cellLoc c (cellOff wC q)) ∷ pend)

    -- ★ the address pushed: the stack gains it, the heap kept, every name but `t` kept
    record POut (o : ℕ) (n : ℕ) (e : Env) (m₀ : Mem) (c : Id) : Set where
      field
        N     : ℕ
        e′    : Env
        m′    : Mem
        run   : stepsS P N (vstate frm bl (pushO o (jmp (suc n) [])) e m₀ st) ≡ vstate frm bl (jmp (suc n) []) e′ (pushM (addrPtr c o) m′) st
        keepE : ∀ y → ¬ y ≡ t → e′ y ≡ e y
        mem-h : hpOf m′ ≡ hpOf m₀
        mem-a : Mem.alloc m′ ≡ Mem.alloc m₀
        mem-s : ∀ f k → LocState.stackMem (Mem.loc m′) f k ≡ LocState.stackMem (Mem.loc m₀) f k
        mem-l : LocState.ev-log (Mem.loc m′) ≡ LocState.ev-log (Mem.loc m₀)
        hlt   : LocState.halted (Mem.loc m′) ≡ false
        tr    : Tr N (vstate frm bl (pushO o (jmp (suc n) [])) e m₀ st)

    push-run : ∀ o n (e : Env) m₀ c → e m ≡ just (cellPtr c) → o < AllocState.block-size (Mem.alloc m₀) (serial c)
             → LocState.halted (Mem.loc m₀) ≡ false → POut o n e m₀ c
    push-run zero n e m₀ c em lt h = record
      { N = 1 ; e′ = e ; m′ = m₀ ; run = push-step frm bl (jmp (suc n) []) st m e m₀ em h ; keepE = λ _ _ → refl
      ; mem-h = refl ; mem-a = refl ; mem-s = λ _ _ → refl ; mem-l = refl ; hlt = h ; tr = tr-step (λ _ → tt) (λ _ ()) }
    push-run (suc o) n e m₀ c em lt h = record
      { N = 2 ; e′ = e₁ ; m′ = m₁
      ; run = step+ 1 σ₀ σ₁ A (push-step frm bl (jmp (suc n) []) st t e₁ m₁ (set-hit e t (addrPtr c (suc o))) h)
      ; keepE = λ y ne → set-miss e t (addrPtr c (suc o)) y ne
      ; mem-h = refl ; mem-a = refl ; mem-s = λ _ _ → refl ; mem-l = refl ; hlt = h
      ; tr = tr-step (λ _ → tt) (subst (Tr 1) (sym A) (tr-step (λ _ → tt) (λ _ ()))) }
      where
        e₁ = set e t (addrPtr c (suc o))
        m₁ = ldM m₀ (cellPtr c) (addrPtr c (suc o))
        σ₀ = vstate frm bl (pushO (suc o) (jmp (suc n) [])) e m₀ st
        σ₁ = vstate frm bl (vpush t ⨾ jmp (suc n) []) e₁ m₁ st
        A : stepS P σ₀ ≡ σ₁
        A = vaddr-step frm bl (vpush t ⨾ jmp (suc n) []) st t m c (suc o) e m₀ em (ltb (suc o) _ lt) h

    -- ★★ THE WAITS' RUN, over the instance's loads: each moves a child's word into `u` and the heap by `hw`, keeping the
    -- instance's facts `Ok` on the children after it (and `Ok` kept by a push: the heap kept, every name but `t`)
    module Run (θ : Id → ℕ) (c : Id) (a₀ : AllocState {FS}) (M : ℕ → Bool) (hw : ℕ → MV T → Heap → Heap)
               (hw-cong : ∀ q v {h h′ : Heap} → (∀ l → h l ≡ h′ l) → ∀ l → hw q v h l ≡ hw q v h′ l)
               (Ok : List ℕ → List (MV T × ℕ) → Env → Mem → Set) where
      hwQ : List ℕ → List (MV T × ℕ) → Heap → Heap
      hwQ []       ks             h = h
      hwQ (q ∷ qs) []             h = h
      hwQ (q ∷ qs) ((v , n) ∷ ks) h = hwQ qs ks (hw q v h)

      hwQ-cong : ∀ qs ks {h h′ : Heap} → (∀ l → h l ≡ h′ l) → ∀ l → hwQ qs ks h l ≡ hwQ qs ks h′ l
      hwQ-cong []       ks             e l = e l
      hwQ-cong (q ∷ qs) []             e l = e l
      hwQ-cong (q ∷ qs) ((v , n) ∷ ks) e l = hwQ-cong qs ks (hw-cong q v e) l

      -- ★ a load's run: on to the branch, the child's word in `u`
      record LdOut (q : ℕ) (qs : List ℕ) (v : MV T) (ks : List (MV T × ℕ)) (k : VCode ℕ) (e : Env) (m₀ : Mem) (L : List W) : Set where
        field
          N     : ℕ
          e′    : Env
          m′    : Mem
          run   : stepsS P N (vstate frm bl (ld q k) e m₀ st) ≡ vstate frm bl k e′ m′ st
          eu    : e′ u ≡ just (treeW θ v)
          keepE : ∀ y → ¬ y ≡ u → e′ y ≡ e y
          heap  : ∀ l → hpOf m′ l ≡ hw q v (hpOf m₀) l
          stk   : Stk a₀ M L m′
          log   : LocState.ev-log (Mem.loc m′) ≡ LocState.ev-log (Mem.loc m₀)
          tr    : Tr N (vstate frm bl (ld q k) e m₀ st)
          ok    : Ok qs ks e′ m′

      module Of (ldR : ∀ q qs v nv ks (k : VCode ℕ) (e : Env) m₀ {L} → Ok (q ∷ qs) ((v , nv) ∷ ks) e m₀ → Stk a₀ M L m₀
                     → LdOut q qs v ks k e m₀ L)
                (okP : ∀ qs ks (e e′ : Env) m₀ m′ → Ok qs ks e m₀ → (∀ y → ¬ y ≡ t → e′ y ≡ e y) → (∀ l → hpOf m′ l ≡ hpOf m₀ l)
                     → Ok qs ks e′ m′)
                (okNil : ∀ {q qs e m₀} → Ok (q ∷ qs) [] e m₀ → ⊥) where
        record WOut (n : ℕ) (qs : List ℕ) (e : Env) (m₀ : Mem)
                    (ks : List (MV T × ℕ)) (pend : List Pend) (base : List W) : Set where
          field
            N     : ℕ
            e′    : Env
            m′    : Mem
            run   : stepsS P N (vstate frm bl (wts n qs) e m₀ st) ≡ vstate frm bl K e′ m′ st
            keepE : ∀ y → ¬ y ≡ u → ¬ y ≡ t → e′ y ≡ e y
            stk   : Stk a₀ M (stkH (pushH c qs ks pend) ++ base) m′
            heap  : ∀ l → hpOf m′ l ≡ hwQ qs ks (hpOf m₀) l
            log   : LocState.ev-log (Mem.loc m′) ≡ LocState.ev-log (Mem.loc m₀)
            tr    : Tr N (vstate frm bl (wts n qs) e m₀ st)

        private
          steps-+′ : ∀ a b (σ : VState) → stepsS P (a + b) σ ≡ stepsS P b (stepsS P a σ)
          steps-+′ zero    b σ = refl
          steps-+′ (suc a) b σ = steps-+′ a b (stepS P σ)

        waits-run : ∀ (n : ℕ) qs → WB n qs → ∀ ks (e : Env) pend base m₀ → ¬ m ≡ u → ¬ m ≡ t
                  → e m ≡ just (cellPtr c) → (∀ {q} → q ∈ qs → cellOff wC q < AllocState.block-size a₀ (serial c))
                  → Ok qs ks e m₀ → Stk a₀ M (stkH pend ++ base) m₀
                  → WOut n qs e m₀ ks pend base
        waits-run n [] _ [] e pend base m₀ mu mt em bnd ok S = record
          { N = 0 ; e′ = e ; m′ = m₀ ; run = refl ; keepE = λ _ _ _ → refl ; stk = S ; heap = λ _ → refl ; log = refl ; tr = λ _ () }
        waits-run n [] _ (k ∷ ks) e pend base m₀ mu mt em bnd ok S = record
          { N = 0 ; e′ = e ; m′ = m₀ ; run = refl ; keepE = λ _ _ _ → refl ; stk = S ; heap = λ _ → refl ; log = refl ; tr = λ _ () }
        waits-run n (q ∷ qs) _ [] e pend base m₀ mu mt em bnd ok S = ⊥-elim (okNil ok)
        waits-run n (q ∷ qs) (bn , bs , wb) ((v , nv) ∷ ks) e pend base m₀ mu mt em bnd ok S = by v refl
          where
            o = cellOff wC q
            LR : LdOut q qs v ks (brt u (suc n) [] n []) e m₀ (stkH pend ++ base)
            LR = ldR q qs v nv ks (brt u (suc n) [] n []) e m₀ ok S
            e₂ : Env
            e₂ = LdOut.e′ LR
            m₂ : Mem
            m₂ = LdOut.m′ LR
            S₂ : Stk a₀ M (stkH pend ++ base) m₂
            S₂ = LdOut.stk LR
            em₂ : e₂ m ≡ just (cellPtr c)
            em₂ = trans (LdOut.keepE LR m mu) em
            lt : o < AllocState.block-size a₀ (serial c)
            lt = bnd (Data.List.Relation.Unary.Any.here refl)
            bnd′ : ∀ {q′} → q′ ∈ qs → cellOff wC q′ < AllocState.block-size a₀ (serial c)
            bnd′ m′ = bnd (Data.List.Relation.Unary.Any.there m′)
            σ₀ σ₂ : VState
            σ₀ = vstate frm bl (wts n (q ∷ qs)) e m₀ st
            σ₂ = vstate frm bl (brt u (suc n) [] n []) e₂ m₂ st
            R2 : stepsS P (LdOut.N LR) σ₀ ≡ σ₂
            R2 = LdOut.run LR
            B1 : stepS P σ₂ ≡ (if isNil v then jumpS σ₂ (suc n) [] else jumpS σ₂ n [])
            B1 = brt-step frm bl st u (suc n) [] n [] e₂ m₂ (LdOut.eu LR) (tag-tree θ v) (Stk.hlt S₂)
            keep₂ : ∀ y → ¬ y ≡ u → e₂ y ≡ e y
            keep₂ = LdOut.keepE LR
            by : ∀ (w : MV T) → w ≡ v → WOut n (q ∷ qs) e m₀ ((v , nv) ∷ ks) pend base
            by (mmu i (minl oo)) refl = record
              { N = LdOut.N LR + suc (WOut.N R) ; e′ = WOut.e′ R ; m′ = WOut.m′ R
              ; run = trans (steps-+′ (LdOut.N LR) (suc (WOut.N R)) σ₀) (trans (cong (stepsS P (suc (WOut.N R))) R2)
                        (step+ (WOut.N R) σ₂ σ₃ (trans B1 (jump-eq σ₂ (suc n) [] bs refl)) (WOut.run R)))
              ; keepE = λ y nu nt → trans (WOut.keepE R y nu nt) (keep₂ y nu)
              ; stk = WOut.stk R
              ; heap = λ l → trans (WOut.heap R l) (hwQ-cong qs ks (LdOut.heap LR) l)
              ; log = trans (WOut.log R) (LdOut.log LR)
              ; tr = tr-+ {LdOut.N LR} {suc (WOut.N R)} {σ₀} (LdOut.tr LR)
                       (subst (Tr (suc (WOut.N R))) (sym R2) (tr-step (λ _ → tt) (subst (Tr (WOut.N R)) (sym (trans B1 (jump-eq σ₂ (suc n) [] bs refl))) (WOut.tr R))))
              }
              where
                σ₃ = vstate frm bl (wts (2 + n) qs) e₂ m₂ st
                R = waits-run (2 + n) qs wb ks e₂ pend base m₂ mu mt em₂ bnd′ (LdOut.ok LR) S₂
            by (mmu i (minr pv)) refl = record
              { N = LdOut.N LR + suc (POut.N PO + suc (WOut.N R)) ; e′ = WOut.e′ R ; m′ = WOut.m′ R
              ; run = trans (steps-+′ (LdOut.N LR) (suc (POut.N PO + suc (WOut.N R))) σ₀) (trans (cong (stepsS P (suc (POut.N PO + suc (WOut.N R)))) R2)
                        (step+ (POut.N PO + suc (WOut.N R)) σ₂ σ₃ (trans B1 (jump-eq σ₂ n [] bn refl))
                          (trans (steps-+′ (POut.N PO) (suc (WOut.N R)) σ₃) (trans (cong (stepsS P (suc (WOut.N R))) (POut.run PO))
                            (step+ (WOut.N R) σ₄ σ₅ (jmp-step frm bl st (suc n) [] (POut.e′ PO) m₄ bs refl (Stk.hlt S₄)) (WOut.run R))))))
              ; keepE = λ y nu nt → trans (WOut.keepE R y nu nt) (trans (POut.keepE PO y nt) (keep₂ y nu))
              ; stk = WOut.stk R
              ; heap = λ l → trans (WOut.heap R l) (hwQ-cong qs ks (λ l′ → trans (cong (λ hh → hh l′) (POut.mem-h PO)) (LdOut.heap LR l′)) l)
              ; log = trans (WOut.log R) (trans (POut.mem-l PO) (LdOut.log LR))
              ; tr = tr-+ {LdOut.N LR} {suc (POut.N PO + suc (WOut.N R))} {σ₀} (LdOut.tr LR)
                       (subst (Tr (suc (POut.N PO + suc (WOut.N R)))) (sym R2)
                         (tr-step (λ _ → tt) (subst (Tr (POut.N PO + suc (WOut.N R))) (sym (trans B1 (jump-eq σ₂ n [] bn refl)))
                           (tr-+ {POut.N PO} {suc (WOut.N R)} {σ₃} (POut.tr PO)
                             (subst (Tr (suc (WOut.N R))) (sym (POut.run PO))
                               (tr-step (λ _ → tt) (subst (Tr (WOut.N R)) (sym (jmp-step frm bl st (suc n) [] (POut.e′ PO) m₄ bs refl (Stk.hlt S₄))) (WOut.tr R))))))))
              }
              where
                σ₃ = vstate frm bl (pushO o (jmp (suc n) [])) e₂ m₂ st
                PO : POut o n e₂ m₂ c
                PO = push-run o n e₂ m₂ c em₂ (subst (o <_) (sym (bs-of S₂ (serial c))) lt) (Stk.hlt S₂)
                m₃ = POut.m′ PO
                S₃ : Stk a₀ M (stkH pend ++ base) m₃
                S₃ = stk-same S₂ (POut.mem-a PO) (POut.mem-s PO) (POut.hlt PO)
                m₄ = pushM (addrPtr c o) m₃
                S₄ : Stk a₀ M (addrPtr c o ∷ stkH pend ++ base) m₄
                S₄ = stk-push (addrPtr c o) S₃
                σ₄ = vstate frm bl (jmp (suc n) []) (POut.e′ PO) m₄ st
                σ₅ = vstate frm bl (wts (2 + n) qs) (POut.e′ PO) m₄ st
                R = waits-run (2 + n) qs wb ks (POut.e′ PO) (((mmu i (minr pv) , nv) , cellLoc c o) ∷ pend) base m₄ mu mt
                      (trans (POut.keepE PO m mt) em₂) bnd′
                      (okP qs ks e₂ (POut.e′ PO) m₂ m₄ (LdOut.ok LR) (POut.keepE PO) (λ l → cong (λ hh → hh l) (POut.mem-h PO))) S₄
