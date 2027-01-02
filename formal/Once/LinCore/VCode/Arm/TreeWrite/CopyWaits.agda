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
import Data.List.Relation.Unary.Any
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.List using (List; []; _∷_; _++_; map)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥)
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
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Machine.AddrCell
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Trace.Residue
import Once.LinCore.VCode.Arm.TreeWrite.HoleWaits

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
  open Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (tag-tree)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; tr-step; tr-+)
  open Once.LinCore.VCode.Arm.Recursion.Push.PP fmt ans bw {FS} U ncty wordOf ldConst fr P using (enterN)
  open Lowering U ncty using (cellOff)
  open Once.CCC.Machine.SMCore.MemOps {FS} using (writeHeapMem)

  open Once.LinCore.VCode.Arm.TreeWrite.HoleWaits.HW fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (Heap; hpOf; Pend; stkH; bs-of)

  -- `x` the walked node, `m` the copy, `t` the child's name, `wC` the cell's width, `K` the code after the last child,
  -- `sr` the field each copy slot's child is read from (the walked node is only read: no order among the moves)
  module Wait (frm : ℕ) (bl : List (VBlock ℕ)) (st : List Susp) (x m t wC : ℕ) (K : VCode ℕ) (sr : ℕ → ℕ) where

    -- a child's load: read from its source field, stored at the copy's field
    ldC : ℕ → VCode ℕ → VCode ℕ
    ldC q k = vld t x (cellOff wC (sr q)) ⨾ vst m (cellOff wC q) t ⨾ k

    module H = Once.LinCore.VCode.Arm.TreeWrite.HoleWaits.HW.Wait fmt ans bw {FS} U ncty wordOf ldConst fr P {G} frm bl st x m t t wC K ldC

    -- the waits' code from push block `n`, the push blocks, the holes pushed: the hole waits' at the copy's loads
    pushO : ℕ → VCode ℕ → VCode ℕ
    pushO = H.pushO

    wts : ℕ → List ℕ → VCode ℕ
    wts = H.wts

    WB : ℕ → List ℕ → Set
    WB = H.WB

    pushH : Id → List ℕ → List (MV T × ℕ) → List Pend → List Pend
    pushH = H.pushH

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

    wr-cong : ∀ c θ q v {h h′ : Heap} → (∀ l → h l ≡ h′ l) → ∀ l → writeHeapMem h (cellLoc c (cellOff wC q)) (treeW θ v) l ≡ writeHeapMem h′ (cellLoc c (cellOff wC q)) (treeW θ v) l
    wr-cong c θ q v {h} {h′} e l′ = cong (λ z → Once.CCC.Machine.SMCore.MemOps.writeHeapMem-aux {FS} (Once.Memory.HeapAddress._≟HL_ (cellLoc c (cellOff wC q)) l′) z (treeW θ v)) (e l′)

    wrQ-cong : ∀ c θ qs ks {h h′ : Heap} → (∀ l → h l ≡ h′ l) → ∀ l → wrQ c θ qs ks h l ≡ wrQ c θ qs ks h′ l
    wrQ-cong c θ []       ks             e l = e l
    wrQ-cong c θ (q ∷ qs) []             e l = e l
    wrQ-cong c θ (q ∷ qs) ((v , n) ∷ ks) e l = wrQ-cong c θ qs ks (wr-cong c θ q v e) l

    private
      fr-of : ∀ {a₀ M rs mm} → Stk a₀ M rs mm → ∀ y → AllocState.freed (Mem.alloc mm) y ≡ M y
      fr-of S y = cong (λ a → AllocState.freed a y) (Stk.al S)

    -- ★★ THE COPY'S WAITS' RUN: the hole waits', each load a read of the walked node and a write of the copy
    module Copy (ci c : Id) (θ : Id → ℕ) (a₀ : AllocState {FS}) (M : ℕ → Bool) (xt : ¬ x ≡ t) (mt : ¬ m ≡ t)
                (nc : ¬ serial c ≡ serial ci) (live : M (serial c) ≡ false) where
      Ok : List ℕ → List (MV T × ℕ) → Env → Mem → Set
      Ok qs ks e m₀ = (e x ≡ just (cellPtr ci)) × (e m ≡ just (cellPtr c)) × (∀ {q} → q ∈ qs → cellOff wC q < AllocState.block-size a₀ (serial c))
                    × KidsAt (hpOf m₀) ci θ wC (map sr qs) ks

      hw : ℕ → MV T → Heap → Heap
      hw q v h = writeHeapMem h (cellLoc c (cellOff wC q)) (treeW θ v)

      open H.Run θ c a₀ M hw (λ q v → wr-cong c θ q v) Ok using (LdOut; hwQ)

      ldR : ∀ q qs v nv ks (k : VCode ℕ) (e : Env) m₀ {L} → Ok (q ∷ qs) ((v , nv) ∷ ks) e m₀ → Stk a₀ M L m₀ → LdOut q qs v ks k e m₀ L
      ldR q qs v nv ks k e m₀ {L} (ex , em , bnd , ka∷ hq KA) S = record
        { N = 2 ; e′ = e₁ ; m′ = m₂ ; run = trans (cong (stepsS P 1) L1) (cong (stepsS P 0) L2)
        ; eu = set-hit e t w ; keepE = λ y ne → set-miss e t w y ne ; heap = λ _ → refl
        ; stk = stk-same S refl (λ _ _ → refl) (Stk.hlt S) ; log = refl
        ; tr = tr-step (λ _ → tt) (subst (Tr 1) (sym L1) (tr-step (λ _ → tt) (λ _ ())))
        ; ok = trans (set-miss e t w x xt) ex , em₁ , (λ mm → bnd (Data.List.Relation.Unary.Any.there mm)) , ka-wr c o w nc KA }
        where
          w : W
          w = treeW θ v
          o = cellOff wC q
          e₁ : Env
          e₁ = set e t w
          m₁ : Mem
          m₁ = ldM m₀ (cellPtr ci) w
          em₁ : e₁ m ≡ just (cellPtr c)
          em₁ = trans (set-miss e t w m mt) em
          m₂ : Mem
          m₂ = stM m₁ (cellPtr c) w (cellLoc c o)
          S₁ : Stk a₀ M L m₁
          S₁ = stk-same S refl (λ _ _ → refl) (Stk.hlt S)
          lt : o < AllocState.block-size a₀ (serial c)
          lt = bnd (Data.List.Relation.Unary.Any.here refl)
          L1 : stepS P (vstate frm bl (ldC q k) e m₀ st) ≡ vstate frm bl (vst m o t ⨾ k) e₁ m₁ st
          L1 = ld-step frm bl (vst m o t ⨾ k) st t x (cellOff wC (sr q)) ci e m₀ ex hq (Stk.hlt S)
          L2 : stepS P (vstate frm bl (vst m o t ⨾ k) e₁ m₁ st) ≡ vstate frm bl k e₁ m₂ st
          L2 = st-step frm bl k st m o t c e₁ m₁ em₁ (set-hit e t w)
                 (inb (Mem.alloc m₁) c o (trans (fr-of S₁ (serial c)) live) (subst (o <_) (sym (bs-of S₁ (serial c))) lt)) (Stk.hlt S)

      okP : ∀ qs ks (e e′ : Env) m₀ m′ → Ok qs ks e m₀ → (∀ y → ¬ y ≡ t → e′ y ≡ e y) → (∀ l → hpOf m′ l ≡ hpOf m₀ l) → Ok qs ks e′ m′
      okP qs ks e e′ m₀ m′ (ex , em , bnd , KA) ke hh = trans (ke x xt) ex , trans (ke m mt) em , bnd , ka-eq hh KA

      okNil : ∀ {q qs e m₀} → Ok (q ∷ qs) [] e m₀ → ⊥
      okNil (_ , _ , _ , ())


      -- (the hole waits' heap, the copy's writes)
      hw-wr : ∀ qs ks (h : Heap) l → hwQ qs ks h l ≡ wrQ c θ qs ks h l
      hw-wr []       ks             h l = refl
      hw-wr (q ∷ qs) []             h l = refl
      hw-wr (q ∷ qs) ((v , n) ∷ ks) h l = hw-wr qs ks (hw q v h) l

    waits-run : ∀ (n : ℕ) qs → WB n qs → ∀ (ci c : Id) θ ks (e : Env) {a₀ M} pend base m₀ → ¬ x ≡ t → ¬ m ≡ t
              → e x ≡ just (cellPtr ci) → e m ≡ just (cellPtr c) → ¬ serial c ≡ serial ci
              → M (serial c) ≡ false → (∀ {q} → q ∈ qs → cellOff wC q < AllocState.block-size a₀ (serial c))
              → KidsAt (hpOf m₀) ci θ wC (map sr qs) ks → Stk a₀ M (stkH pend ++ base) m₀
              → WOut n qs e m₀ a₀ M θ c ks pend base
    waits-run n qs wb ci c θ ks e {a₀} {M} pend base m₀ xt mt ex em nc live bnd KA S = record
      { N = R.N ; e′ = R.e′ ; m′ = R.m′ ; run = R.run ; keepE = λ y ne → R.keepE y ne ne ; stk = R.stk
      ; heap = λ l → trans (R.heap l) (CP.hw-wr qs ks (hpOf m₀) l) ; log = R.log ; tr = R.tr }
      where
        module CP = Copy ci c θ a₀ M xt mt nc live using (Ok; hw; hw-wr; ldR; okNil; okP)
        module R = H.Run.Of.WOut
                     (H.Run.Of.waits-run θ c a₀ M CP.hw (λ q v → wr-cong c θ q v) CP.Ok CP.ldR CP.okP (λ {q′} {qs′} {e′} {m′} → CP.okNil {q′} {qs′} {e′} {m′}) n qs wb ks e pend base m₀ mt mt em bnd (ex , em , bnd , KA) S) using (N; e′; heap; keepE; log; m′; run; stk; tr)
