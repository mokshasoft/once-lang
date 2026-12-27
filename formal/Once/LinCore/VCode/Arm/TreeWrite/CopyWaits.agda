-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.CopyWaits — plan 0.159, the other tree walks, map B26: ★ THE LENT COPY'S WAITING
-- CHILDREN (`Lowering.TreeWrite.CopyD`'s `apart`: the child loaded into `t` from the walked node `x`, stored at its
-- field of the copy `m`, the branch on its tag; the push block `pushAddr m q`: the address of that field). As
-- `Waits.AW.Wait.waits-run` for the owned map: the stack gains, for each child that is a node, the hole it waits in
-- (`pushH`: the copy's field, the last on top), the copy's child fields hold the walked children's words (`wrQ`),
-- the walked node read only, every name but `t` kept (`waits-run`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _<_)
import Data.Nat
import Data.Nat.Properties
import Data.List.Relation.Unary.Any
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.List using (List; []; _∷_; _++_; map)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; SV-Ptr; AbstractInstr; LocState; module LocState; AllocState; module ExecFinal)
open import Once.CCC.Machine.Locations using (AtDynamic)
open import Once.Memory.HeapAddress using (HeapLocation)
import Once.Memory.HeapAddress
open import Data.List.Membership.Propositional using (_∈_)

module Once.LinCore.VCode.Arm.TreeWrite.CopyWaits (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (LF)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mmu; minl; minr; serial)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; vblock; VCode; vld; vst; vaddr; brt; vpush; jmp; _⨾_; module Step; module Machine)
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

module CW {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) {G : LF} where
  open Rel {FS} U wordOf using (W; cellLoc; cellPtr)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; set; pushM)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepS; stepsS; Susp; blockAt; jumpS)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-miss; set-hit)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (ld-step; ldM; st-step; stM; inb; ltb; wh-hit; wh-miss)
  open Once.LinCore.VCode.Machine.AddrCell.AC fmt ans bw {FS} U ncty wordOf ldConst fr P using (addrPtr; vaddr-step)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (brt-step; jump-eq; jmp-step; step+)
  open Once.LinCore.VCode.Arm.Recursion.Push.PP fmt ans bw {FS} U ncty wordOf ldConst fr P using (Stk; module Stk; stk-push)
  open Once.LinCore.VCode.Arm.TreeWalk.Steps.TS fmt ans bw {FS} U ncty wordOf ldConst fr P using (push-step; stk-same)
  open Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (T; treeW; isNil; KidsAt; ka[]; ka∷)
  open Once.LinCore.VCode.Arm.TreeWalk.NodeLent.NL fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (tag-tree)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; tr-step; tr-+)
  open Once.LinCore.VCode.Arm.Recursion.Push.PP fmt ans bw {FS} U ncty wordOf ldConst fr P using (enterN)
  open Lowering U ncty using (cellOff)
  open Once.CCC.Machine.SMCore.MemOps {FS} using (writeHeapMem)

  Heap : Set
  Heap = HeapLocation → Maybe W

  hpOf : Mem → Heap
  hpOf m = LocState.heapMem (Mem.loc m)

  -- a subtree waiting, and the hole its copy goes into
  Pend : Set
  Pend = (MV T × ℕ) × HeapLocation

  holeW : HeapLocation → W
  holeW hl = SV-Ptr (AtDynamic hl)

  stkH : List Pend → List W
  stkH = map (λ pd → holeW (proj₂ pd))

  -- `x` the walked node, `m` the copy, `t` the child's name, `wC` the cell's width, `K` the code after the last child,
  -- `sr` the field each copy slot's child is read from (the walked node is only read: no order among the moves)
  module Wait (frm : ℕ) (bl : List (VBlock ℕ)) (st : List Susp) (x m t wC : ℕ) (K : VCode ℕ) (sr : ℕ → ℕ) where

    -- the address of the copy's word at offset `o`, pushed
    pushO : ℕ → VCode ℕ → VCode ℕ
    pushO zero    k = vpush m ⨾ k
    pushO (suc o) k = vaddr t m (suc o) ⨾ vpush t ⨾ k

    -- the waits' code from push block `n`: slot q's child read from field `sr q`
    wts : ℕ → List ℕ → VCode ℕ
    wts n []       = K
    wts n (q ∷ qs) = vld t x (cellOff wC (sr q)) ⨾ vst m (cellOff wC q) t ⨾ brt t (suc n) [] n []

    WB : ℕ → List ℕ → Set
    WB n []       = ⊤
    WB n (q ∷ qs) = (blockAt bl n ≡ just (vblock [] (pushO (cellOff wC q) (jmp (suc n) []))))
                  × (blockAt bl (suc n) ≡ just (vblock [] (wts (2 + n) qs))) × WB (2 + n) qs

    -- the holes pushed (the children that are nodes, the last on top), the copy's child fields written
    pushH : Id → List ℕ → List (MV T × ℕ) → List Pend → List Pend
    pushH c []       ks                             pend = pend
    pushH c (q ∷ qs) []                             pend = pend
    pushH c (q ∷ qs) ((mmu j (minl o) , n) ∷ ks)    pend = pushH c qs ks pend
    pushH c (q ∷ qs) ((mmu j (minr pv) , n) ∷ ks)   pend = pushH c qs ks (((mmu j (minr pv) , n) , cellLoc c (cellOff wC q)) ∷ pend)

    wrQ : Id → (Id → ℕ) → List ℕ → List (MV T × ℕ) → Heap → Heap
    wrQ c θ []       ks             h = h
    wrQ c θ (q ∷ qs) []             h = h
    wrQ c θ (q ∷ qs) ((v , n) ∷ ks) h = wrQ c θ qs ks (writeHeapMem h (cellLoc c (cellOff wC q)) (treeW θ v))

    record WOut (n : ℕ) (qs : List ℕ) (e : Env) (m₀ : Mem) (a₀ : AllocState {FS}) (M : ℕ → Bool) (θ : Id → ℕ) (c : Id)
                (ks : List (MV T × ℕ)) (pend : List Pend) (base : List W) : Set where
      field
        N     : ℕ
        e′    : Env
        m′    : Mem
        run   : stepsS P N (vstate frm bl (wts n qs) e m₀ st) ≡ vstate frm bl K e′ m′ st
        keepE : ∀ y → ¬ y ≡ t → e′ y ≡ e y
        stk   : Stk a₀ M (stkH (pushH c qs ks pend) ++ base) m′
        heap  : ∀ l → hpOf m′ l ≡ wrQ c θ qs ks (hpOf m₀) l
        log   : LocState.ev-log (Mem.loc m′) ≡ LocState.ev-log (Mem.loc m₀)
        tr    : Tr N (vstate frm bl (wts n qs) e m₀ st)

    -- (a write at the copy keeps the walked node's words)
    ser-ne : ∀ {c ci : Id} {o k} → ¬ serial c ≡ serial ci → ¬ cellLoc c o ≡ cellLoc ci k
    ser-ne ne eq = ne (cong (λ l → Once.Memory.HeapAddress.HeapRef.ref-id (Once.Memory.HeapAddress.HeapLocation.heap-ref l)) eq)

    ka-wr : ∀ {hp ci θ qs ks} c o w → ¬ serial c ≡ serial ci → KidsAt hp ci θ wC qs ks → KidsAt (writeHeapMem hp (cellLoc c o) w) ci θ wC qs ks
    ka-wr c o w ne ka[] = ka[]
    ka-wr {hp} {ci} c o w ne (ka∷ {q} h K′) = ka∷ (trans (wh-miss hp (cellLoc c o) w (cellLoc ci (cellOff wC q)) (ser-ne {c} {ci} {o} {cellOff wC q} ne)) h) (ka-wr c o w ne K′)

    ka-eq : ∀ {hp hp′ ci θ qs ks} → (∀ l → hp′ l ≡ hp l) → KidsAt hp ci θ wC qs ks → KidsAt hp′ ci θ wC qs ks
    ka-eq q ka[]      = ka[]
    ka-eq q (ka∷ h K′) = ka∷ (trans (q _) h) (ka-eq q K′)

    wrQ-cong : ∀ c θ qs ks {h h′ : Heap} → (∀ l → h l ≡ h′ l) → ∀ l → wrQ c θ qs ks h l ≡ wrQ c θ qs ks h′ l
    wrQ-cong c θ []       ks             e l = e l
    wrQ-cong c θ (q ∷ qs) []             e l = e l
    wrQ-cong c θ (q ∷ qs) ((v , n) ∷ ks) {h} {h′} e l =
      wrQ-cong c θ qs ks (λ l′ → cong (λ z → Once.CCC.Machine.SMCore.MemOps.writeHeapMem-aux {FS} (Once.Memory.HeapAddress._≟HL_ (cellLoc c (cellOff wC q)) l′) z (treeW θ v)) (e l′)) l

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
        A = vaddr-step frm bl (vpush t ⨾ jmp (suc n) []) st t m c (suc o) e m₀ em
              (ltb (suc o) _ lt) h

    private
      size-enterN : ∀ k (a : AllocState {FS}) y → AllocState.block-size (enterN k a) y ≡ AllocState.block-size a y
      size-enterN zero    a y = refl
      size-enterN (suc k) a y = size-enterN k a y

      bs-of : ∀ {a₀ M rs mm} → Stk a₀ M rs mm → ∀ y → AllocState.block-size (Mem.alloc mm) y ≡ AllocState.block-size a₀ y
      bs-of {a₀} {M} {rs} S y = trans (cong (λ a → AllocState.block-size a y) (Stk.al S)) (size-enterN (Data.List.length rs) a₀ y)

      fr-of : ∀ {a₀ M rs mm} → Stk a₀ M rs mm → ∀ y → AllocState.freed (Mem.alloc mm) y ≡ M y
      fr-of S y = cong (λ a → AllocState.freed a y) (Stk.al S)

    -- ★★ THE COPY'S WAITS' RUN
    waits-run : ∀ (n : ℕ) qs → WB n qs → ∀ (ci c : Id) θ ks (e : Env) {a₀ M} pend base m₀ → ¬ x ≡ t → ¬ m ≡ t
              → e x ≡ just (cellPtr ci) → e m ≡ just (cellPtr c) → ¬ serial c ≡ serial ci
              → M (serial c) ≡ false → (∀ {q} → q ∈ qs → cellOff wC q < AllocState.block-size a₀ (serial c))
              → KidsAt (hpOf m₀) ci θ wC (map sr qs) ks → Stk a₀ M (stkH pend ++ base) m₀
              → WOut n qs e m₀ a₀ M θ c ks pend base
    waits-run n [] _ ci c θ [] e pend base m₀ xt mt ex em nc live bnd ka[] S = record
      { N = 0 ; e′ = e ; m′ = m₀ ; run = refl ; keepE = λ _ _ → refl ; stk = S ; heap = λ _ → refl ; log = refl ; tr = λ _ () }
    waits-run n (q ∷ qs) (bn , bs , wb) ci c θ ((v , nv) ∷ ks) e {a₀} {M} pend base m₀ xt mt ex em nc live bnd (ka∷ hq KA) S = by v refl
      where
        w : W
        w = treeW θ v
        o = cellOff wC q
        e₁ : Env
        e₁ = set e t w
        m₁ : Mem
        m₁ = ldM m₀ (cellPtr ci) w
        S₁ : Stk a₀ M (stkH pend ++ base) m₁
        S₁ = stk-same S refl (λ _ _ → refl) (Stk.hlt S)
        ex₁ : e₁ x ≡ just (cellPtr ci)
        ex₁ = trans (set-miss e t w x xt) ex
        em₁ : e₁ m ≡ just (cellPtr c)
        em₁ = trans (set-miss e t w m mt) em
        m₂ : Mem
        m₂ = stM m₁ (cellPtr c) w (cellLoc c o)
        S₂ : Stk a₀ M (stkH pend ++ base) m₂
        S₂ = stk-same S₁ refl (λ _ _ → refl) (Stk.hlt S)
        lt : o < AllocState.block-size a₀ (serial c)
        lt = bnd (Data.List.Relation.Unary.Any.here refl)
        σ₀ σ₁ σ₂ : VState
        σ₀ = vstate frm bl (wts n (q ∷ qs)) e m₀ st
        σ₁ = vstate frm bl (vst m o t ⨾ brt t (suc n) [] n []) e₁ m₁ st
        σ₂ = vstate frm bl (brt t (suc n) [] n []) e₁ m₂ st
        L1 : stepS P σ₀ ≡ σ₁
        L1 = ld-step frm bl (vst m o t ⨾ brt t (suc n) [] n []) st t x (cellOff wC (sr q)) ci e m₀ ex hq (Stk.hlt S)
        L2 : stepS P σ₁ ≡ σ₂
        L2 = st-step frm bl (brt t (suc n) [] n []) st m o t c e₁ m₁ em₁ (set-hit e t w)
               (inb (Mem.alloc m₁) c o (trans (fr-of S₁ (serial c)) live) (subst (o <_) (sym (bs-of S₁ (serial c))) lt)) (Stk.hlt S)
        B1 : stepS P σ₂ ≡ (if isNil v then jumpS σ₂ (suc n) [] else jumpS σ₂ n [])
        B1 = brt-step frm bl st t (suc n) [] n [] e₁ m₂ (set-hit e t w) (tag-tree θ v) (Stk.hlt S)
        keep₁ : ∀ y → ¬ y ≡ t → e₁ y ≡ e y
        keep₁ y ne = set-miss e t w y ne
        KA₂ : KidsAt (hpOf m₂) ci θ wC (map sr qs) ks
        KA₂ = ka-wr c o w nc KA
        bnd′ : ∀ {q′} → q′ ∈ qs → cellOff wC q′ < AllocState.block-size a₀ (serial c)
        bnd′ m′ = bnd (Data.List.Relation.Unary.Any.there m′)
        T3 : ∀ {N′ τ} → Tr N′ τ → stepsS P 2 σ₀ ≡ τ → Tr (2 + N′) σ₀
        T3 {N′} tr′ q′ = tr-step (λ _ → tt) (subst (Tr (suc N′)) (sym L1) (tr-step (λ _ → tt) (subst (Tr N′) (trans (sym q′) (cong (stepS P) L1)) tr′)))
        R2 : stepsS P 2 σ₀ ≡ σ₂
        R2 = trans (cong (stepsS P 1) L1) (cong (stepsS P 0) L2)
        steps-2 : ∀ k (σ : VState) → stepsS P (3 + k) σ ≡ stepsS P (suc k) (stepsS P 2 σ)
        steps-2 k σ = refl
        steps-+′ : ∀ a b (σ : VState) → stepsS P (a + b) σ ≡ stepsS P b (stepsS P a σ)
        steps-+′ zero    b σ = refl
        steps-+′ (suc a) b σ = steps-+′ a b (stepS P σ)
        by : ∀ (u : MV T) → u ≡ v → WOut n (q ∷ qs) e m₀ a₀ M θ c ((v , nv) ∷ ks) pend base
        by (mmu i (minl oo)) refl = record
          { N = 3 + WOut.N R ; e′ = WOut.e′ R ; m′ = WOut.m′ R
          ; run = trans (steps-2 (WOut.N R) σ₀) (trans (cong (stepsS P (suc (WOut.N R))) R2)
                    (step+ (WOut.N R) σ₂ σ₃ (trans B1 (jump-eq σ₂ (suc n) [] bs refl)) (WOut.run R)))
          ; keepE = λ y ne → trans (WOut.keepE R y ne) (keep₁ y ne)
          ; stk = WOut.stk R
          ; heap = WOut.heap R
          ; log = WOut.log R
          ; tr = T3 (tr-step (λ _ → tt) (subst (Tr (WOut.N R)) (sym (trans B1 (jump-eq σ₂ (suc n) [] bs refl))) (WOut.tr R))) R2
          }
          where
            σ₃ = vstate frm bl (wts (2 + n) qs) e₁ m₂ st
            R = waits-run (2 + n) qs wb ci c θ ks e₁ pend base m₂ xt mt ex₁ em₁ nc live bnd′ KA₂ S₂
        by (mmu i (minr pv)) refl = record
          { N = 3 + (POut.N PO + suc (WOut.N R)) ; e′ = WOut.e′ R ; m′ = WOut.m′ R
          ; run = trans (steps-2 (POut.N PO + suc (WOut.N R)) σ₀) (trans (cong (stepsS P (suc (POut.N PO + suc (WOut.N R)))) R2)
                    (step+ (POut.N PO + suc (WOut.N R)) σ₂ σ₃ (trans B1 (jump-eq σ₂ n [] bn refl))
                      (trans (steps-+′ (POut.N PO) (suc (WOut.N R)) σ₃) (trans (cong (stepsS P (suc (WOut.N R))) (POut.run PO))
                        (step+ (WOut.N R) σ₄ σ₅ (jmp-step frm bl st (suc n) [] (POut.e′ PO) m₄ bs refl (Stk.hlt S₄)) (WOut.run R))))))
          ; keepE = λ y ne → trans (WOut.keepE R y ne) (trans (POut.keepE PO y ne) (keep₁ y ne))
          ; stk = WOut.stk R
          ; heap = λ l → trans (WOut.heap R l) (wrQ-cong c θ qs ks (λ l′ → cong (λ hh → hh l′) (POut.mem-h PO)) l)
          ; log = trans (WOut.log R) (POut.mem-l PO)
          ; tr = T3 (tr-step (λ _ → tt) (subst (Tr (POut.N PO + suc (WOut.N R))) (sym (trans B1 (jump-eq σ₂ n [] bn refl)))
                     (tr-+ {POut.N PO} {suc (WOut.N R)} {σ₃} (POut.tr PO)
                       (subst (Tr (suc (WOut.N R))) (sym (POut.run PO))
                         (tr-step (λ _ → tt) (subst (Tr (WOut.N R)) (sym (jmp-step frm bl st (suc n) [] (POut.e′ PO) m₄ bs refl (Stk.hlt S₄))) (WOut.tr R))))))) R2
          }
          where
            σ₃ = vstate frm bl (pushO o (jmp (suc n) [])) e₁ m₂ st
            PO : POut o n e₁ m₂ c
            PO = push-run o n e₁ m₂ c em₁ (subst (o <_) (sym (bs-of S₂ (serial c))) lt) (Stk.hlt S)
            m₃ = POut.m′ PO
            S₃ : Stk a₀ M (stkH pend ++ base) m₃
            S₃ = stk-same S₂ (POut.mem-a PO) (POut.mem-s PO) (POut.hlt PO)
            m₄ = pushM (addrPtr c o) m₃
            S₄ : Stk a₀ M (addrPtr c o ∷ stkH pend ++ base) m₄
            S₄ = stk-push (addrPtr c o) S₃
            σ₄ = vstate frm bl (jmp (suc n) []) (POut.e′ PO) m₄ st
            σ₅ = vstate frm bl (wts (2 + n) qs) (POut.e′ PO) m₄ st
            e₄ = POut.e′ PO
            R = waits-run (2 + n) qs wb ci c θ ks e₄ (((mmu i (minr pv) , nv) , cellLoc c o) ∷ pend) base m₄ xt mt
                  (trans (POut.keepE PO x xt) ex₁) (trans (POut.keepE PO m mt) em₁) nc live bnd′
                  (ka-eq (λ l → cong (λ hh → hh l) (POut.mem-h PO)) KA₂) S₄
