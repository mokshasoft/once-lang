-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWalk.Pushes — plan 0.159, the other tree walks W6: ★ A NODE'S WAITING CHILDREN PUSHED.
-- The walk pushes each waiting child where it is not null (`TreeDown.inLines`: a `vpushz` each, D-W5): a child's word
-- is its tree's (`treeW`: the null tag of a nil, a node's cell, `kid-word`), so the stack gains the children that are
-- nodes, the last on top (`pushK`), the heap kept (`pushes-run`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_)
import Data.Nat
open import Data.List using (List; []; _∷_; _++_; map)
open import Data.Unit.Base using (tt)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.Memory.HeapAddress using (HeapLocation)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState; AllocState; SV-Tag)
open import Once.CCC.Machine.Flat using (module FlatMachine)

module Once.LinCore.VCode.Arm.TreeWalk.Pushes (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Data.List.Membership.Propositional using (_∈_)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (LF; LF∙; μt; Kone; _⊕f_)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mmu; minl; minr)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; VCode; vpushz; _⨾_; module Step; module Machine)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
import Once.LinCore.VCode.Arm.Recursion.Push
import Once.LinCore.VCode.Arm.TreeWalk.Steps
import Once.LinCore.VCode.Trace.Residue
open import Once.LinCore.VCode.Arm.TreeWrite.Walked using (PW; pw[]; pw∷; wks; wks-pw)

module PZ {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) {G : LF} where
  open Rel {FS} U wordOf using (W; cellLoc; cellPtr)
  open VRelW {FS} U wordOf using (VV; Rd; θR; place; vmuC; vnil; vcons)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; mem; module Mem; pushM)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepS; stepsS; Susp)
  open Once.LinCore.VCode.Arm.Recursion.Push.PP fmt ans bw {FS} U ncty wordOf ldConst fr P using (Stk; module Stk; stk-push; Same; same-refl; same-trans)
  open Once.LinCore.VCode.Arm.TreeWalk.Steps.TS fmt ans bw {FS} U ncty wordOf ldConst fr P using (pushz-null; pushz-ptr)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; tr-step)
  open Lowering U ncty using (cellOff)
  open FlatMachine {FS} using (tag-test)

  T = μt (Kone ⊕f G)

  -- ★ a tree's word: a nil's the null tag, a node's its cell
  treeW : (Id → ℕ) → MV T → W
  treeW θ (mmu i (minl _)) = SV-Tag 0
  treeW θ (mmu i (minr _)) = cellPtr (place θ i)

  kid-word : ∀ {R} {v : MV T} {ws} → VV R v ws → ws ≡ treeW (θR R) v ∷ []
  kid-word (vmuC () _ _ _)
  kid-word (vnil _) = refl
  kid-word (vcons _ _ _) = refl

  isNil : MV T → Bool
  isNil (mmu i (minl _)) = true
  isNil (mmu i (minr _)) = false

  -- the tag test of a tree's word: whether it is nil
  tag-tree : ∀ θ (v : MV T) → tag-test (just (treeW θ v)) ≡ just (isNil v)
  tag-tree θ (mmu i (minl _)) = refl
  tag-tree θ (mmu i (minr _)) = refl

  -- the children that are nodes, pushed in turn onto `pend` (the last on top)
  pushK : List (MV T × ℕ) → List (MV T × ℕ) → List (MV T × ℕ)
  pushK []             pend = pend
  pushK ((v , n) ∷ ks) pend = pushK ks (if isNil v then pend else (v , n) ∷ pend)

  -- the stack's words of pending trees
  stkW : (Id → ℕ) → List (MV T × ℕ) → List W
  stkW θ = map (λ vn → treeW θ (proj₁ vn))

  -- the pushes' code
  pzC : ℕ → ℕ → List ℕ → VCode ℕ → VCode ℕ
  pzC xN wC []       k = k
  pzC xN wC (q ∷ qs) k = vpushz xN (cellOff wC q) ⨾ pzC xN wC qs k

  -- ★ each waiting field holds its child's word
  data KidsAt (hp : HeapLocation → Maybe W) (ci : Id) (θ : Id → ℕ) (wC : ℕ) : List ℕ → List (MV T × ℕ) → Set where
    ka[] : KidsAt hp ci θ wC [] []
    ka∷  : ∀ {q qs v n ks} → hp (cellLoc ci (cellOff wC q)) ≡ just (treeW θ v) → KidsAt hp ci θ wC qs ks → KidsAt hp ci θ wC (q ∷ qs) ((v , n) ∷ ks)

  -- ★ the walked children (`Walked.wks`) at their source fields: a fact pointwise, walked as `Walked` walks
  KP : (HeapLocation → Maybe W) → Id → (Id → ℕ) → ℕ → ℕ → MV T × ℕ → Set
  KP hp ci θ wC q v = hp (cellLoc ci (cellOff wC q)) ≡ just (treeW θ (proj₁ v))

  ka-pw : ∀ {hp ci θ wC qs ks} → KidsAt hp ci θ wC qs ks → PW (KP hp ci θ wC) qs ks
  ka-pw ka[]      = pw[]
  ka-pw (ka∷ h K) = pw∷ h (ka-pw K)

  pw-ka : ∀ {hp ci θ wC qs ks} → PW (KP hp ci θ wC) qs ks → KidsAt hp ci θ wC qs ks
  pw-ka pw[]      = ka[]
  pw-ka (pw∷ h K) = ka∷ h (pw-ka K)

  ka-walk : ∀ {hp ci θ wC js ks} ys → KidsAt hp ci θ wC js ks → (∀ {y} → y ∈ ys → y ∈ js) → KidsAt hp ci θ wC ys (wks js ys ks)
  ka-walk ys K sub = pw-ka (wks-pw ys (ka-pw K) sub)

  record PzOut (frm : ℕ) (bl : List (VBlock ℕ)) (st : List Susp) (xN wC : ℕ) (qs : List ℕ) (k : VCode ℕ) (e : Env) (m : Mem)
               (a₀ : AllocState {FS}) (M : ℕ → Bool) (θ : Id → ℕ) (ks pend : List (MV T × ℕ)) (base : List W) : Set where
    field
      N    : ℕ
      m′   : Mem
      run  : stepsS P N (vstate frm bl (pzC xN wC qs k) e m st) ≡ vstate frm bl k e m′ st
      stk  : Stk a₀ M (stkW θ (pushK ks pend) ++ base) m′
      same : Same m m′
      tr   : Tr N (vstate frm bl (pzC xN wC qs k) e m st)

  private
    same-push : ∀ w m → Same m (pushM w m)
    same-push w (mem s al) = record { s-heap = λ _ → refl ; s-log = refl }

  -- ★★ THE PUSHES' RUN
  pushes-run : ∀ frm bl st xN wC (ci : Id) θ qs ks k (e : Env) {a₀ M} pend base m → e xN ≡ just (cellPtr ci)
             → KidsAt (LocState.heapMem (Mem.loc m)) ci θ wC qs ks → Stk a₀ M (stkW θ pend ++ base) m
             → PzOut frm bl st xN wC qs k e m a₀ M θ ks pend base
  pushes-run frm bl st xN wC ci θ [] [] k e pend base m ex ka[] S = record
    { N = 0 ; m′ = m ; run = refl ; stk = S ; same = same-refl m ; tr = λ _ () }
  pushes-run frm bl st xN wC ci θ (q ∷ qs) ((mmu i (minl u) , n) ∷ ks) k e pend base m ex (ka∷ hq KA) S = record
    { N = suc (PzOut.N R) ; m′ = PzOut.m′ R
    ; run = trans (cong (stepsS P (PzOut.N R)) (pushz-null frm bl (pzC xN wC qs k) st xN (cellOff wC q) ci e m ex hq (Stk.hlt S))) (PzOut.run R)
    ; stk = PzOut.stk R ; same = PzOut.same R
    ; tr = tr-step (λ _ → tt) (subst (Tr (PzOut.N R)) (sym (pushz-null frm bl (pzC xN wC qs k) st xN (cellOff wC q) ci e m ex hq (Stk.hlt S))) (PzOut.tr R))
    }
    where
      R = pushes-run frm bl st xN wC ci θ qs ks k e pend base m ex KA S
  pushes-run frm bl st xN wC ci θ (q ∷ qs) ((mmu i (minr u) , n) ∷ ks) k e {a₀} {M} pend base m ex (ka∷ hq KA) S = record
    { N = suc (PzOut.N R) ; m′ = PzOut.m′ R
    ; run = trans (cong (stepsS P (PzOut.N R)) L) (PzOut.run R)
    ; stk = PzOut.stk R ; same = same-trans (same-push w m) (PzOut.same R)
    ; tr = tr-step (λ _ → tt) (subst (Tr (PzOut.N R)) (sym L) (PzOut.tr R))
    }
    where
      w = cellPtr (place θ i)
      L = pushz-ptr frm bl (pzC xN wC qs k) st xN (cellOff wC q) ci (place θ i) e m ex hq (Stk.hlt S)
      R = pushes-run frm bl st xN wC ci θ qs ks k e ((mmu i (minr u) , n) ∷ pend) base (pushM w m) ex
            (subst (λ h → KidsAt h ci θ wC qs ks) refl (ka-same KA)) (stk-push w S)
        where
          ka-same : ∀ {qs′ ks′} → KidsAt (LocState.heapMem (Mem.loc m)) ci θ wC qs′ ks′ → KidsAt (LocState.heapMem (Mem.loc (pushM w m))) ci θ wC qs′ ks′
          ka-same ka[] = ka[]
          ka-same (ka∷ h K) = ka∷ (trans (Same.s-heap (same-push w m) _) h) (ka-same K)
