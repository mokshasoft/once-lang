-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.Waits — plan 0.159, the other tree walks, map B6: ★ A WRITTEN NODE'S WAITING
-- CHILDREN, EACH IN A BLOCK OF ITS OWN (`Lowering.TreeDown.Apart`: the child loaded into `t`, the branch on its tag, the
-- push block `vpush t ⨾ jmp`, then the next child's test). As `TreeWalk.Pushes.pushes-run` for the in-line pushes: the
-- stack gains the children that are nodes, the last on top (`pushK`), the heap kept, every name but `t` kept
-- (`waits-run`). The code at children read in place (`wts`; a map's, `Cover.CN.CovN.inPl`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_)
import Data.Nat
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.List using (List; []; _∷_; _++_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState; AllocState)

module Once.LinCore.VCode.Arm.TreeWrite.Waits (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Data.List.Membership.Propositional using (_∈_)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (LF)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mmu; minl; minr)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; vblock; VCode; vld; brt; vpush; jmp; _⨾_; module Step; module Machine)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Arm.Recursion.Push
import Once.LinCore.VCode.Arm.TreeWalk.Steps
import Once.LinCore.VCode.Arm.TreeWalk.Pushes
import Once.LinCore.VCode.Arm.TreeWalk.NodeLent
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Trace.Residue
import Once.LinCore.VCode.Arm.Monoid.Trace
import Once.LinCore.VCode.Arm.Recursion.Sunk

module AW {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) {G : LF} where
  open Rel {FS} U wordOf using (W; cellLoc; cellPtr)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; set; pushM)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepS; stepsS; Susp; blockAt; jumpS)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-miss; set-hit)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (ld-step; ldM)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (brt-step; jump-eq; jmp-step; step+)
  open Once.LinCore.VCode.Arm.Recursion.Push.PP fmt ans bw {FS} U ncty wordOf ldConst fr P using (Stk; module Stk; stk-push; Same; same-refl; same-trans)
  open Once.LinCore.VCode.Arm.TreeWalk.Steps.TS fmt ans bw {FS} U ncty wordOf ldConst fr P using (push-step; stk-same)
  open Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (T; treeW; isNil; pushK; stkW; KidsAt; ka[]; ka∷)
  open Once.LinCore.VCode.Arm.TreeWalk.NodeLent.NL fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (tag-tree)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; tr-step; tr-+; steps-+; res-at)
  open Once.LinCore.VCode.Arm.Monoid.Trace.T fmt ans bw {FS} U ncty wordOf ldConst fr P using (load-ok)
  open Once.LinCore.VCode.Arm.Recursion.Sunk.SL fmt ans bw {FS} U ncty wordOf ldConst fr P using (resL)
  open Lowering U ncty using (cellOff)

  -- `x` the node, `t` the child's name, `wC` the cell's width, `K` the code after the last child
  module Wait (frm : ℕ) (bl : List (VBlock ℕ)) (st : List Susp) (x t wC : ℕ) (K : VCode ℕ) where

    -- the waits' code from push block `n`, children read in place
    wts : ℕ → List ℕ → VCode ℕ
    wts n []       = K
    wts n (q ∷ qs) = vld t x (cellOff wC q) ⨾ brt t (suc n) [] n []

    -- each child's push block, then the next child's test
    WB : ℕ → List ℕ → Set
    WB n []       = ⊤
    WB n (q ∷ qs) = (blockAt bl n ≡ just (vblock [] (vpush t ⨾ jmp (suc n) [])))
                  × (blockAt bl (suc n) ≡ just (vblock [] (wts (2 + n) qs))) × WB (2 + n) qs

    record WOut (n : ℕ) (qs : List ℕ) (e : Env) (m : Mem) (a₀ : AllocState {FS}) (M : ℕ → Bool) (θ : Id → ℕ)
                (ks pend : List (MV T × ℕ)) (base : List W) : Set where
      field
        N     : ℕ
        e′    : Env
        m′    : Mem
        run   : stepsS P N (vstate frm bl (wts n qs) e m st) ≡ vstate frm bl K e′ m′ st
        keepE : ∀ y → ¬ y ≡ t → e′ y ≡ e y
        stk   : Stk a₀ M (stkW θ (pushK ks pend) ++ base) m′
        same  : Same m m′
        tr    : Tr N (vstate frm bl (wts n qs) e m st)

    private
      same-ld : ∀ w m i → Same m (ldM m (cellPtr i) w)
      same-ld w m i = record { s-heap = λ _ → refl ; s-log = refl }

      same-push : ∀ w m → Same m (pushM w m)
      same-push w (Step.mem s al) = record { s-heap = λ _ → refl ; s-log = refl }

      ka-same : ∀ {m m′ ci θ qs ks} → Same m m′ → KidsAt (LocState.heapMem (Mem.loc m)) ci θ wC qs ks
              → KidsAt (LocState.heapMem (Mem.loc m′)) ci θ wC qs ks
      ka-same sm ka[] = ka[]
      ka-same sm (ka∷ h K′) = ka∷ (trans (Same.s-heap sm _) h) (ka-same sm K′)

    -- ★★ THE WAITS' RUN
    waits-run : ∀ (n : ℕ) qs → WB n qs → ∀ (ci : Id) θ ks (e : Env) {a₀ M} pend base m → ¬ x ≡ t → e x ≡ just (cellPtr ci)
              → KidsAt (LocState.heapMem (Mem.loc m)) ci θ wC qs ks → Stk a₀ M (stkW θ pend ++ base) m
              → WOut n qs e m a₀ M θ ks pend base
    waits-run n [] _ ci θ [] e pend base m xt ex ka[] S = record
      { N = 0 ; e′ = e ; m′ = m ; run = refl ; keepE = λ _ _ → refl ; stk = S ; same = same-refl m ; tr = λ _ () }
    waits-run n (q ∷ qs) (bn , bs , wb) ci θ ((v , nv) ∷ ks) e {a₀} {M} pend base m xt ex (ka∷ hq KA) S = by v refl
      where
        w : W
        w = treeW θ v
        e₁ : Env
        e₁ = set e t w
        m₁ : Mem
        m₁ = ldM m (cellPtr ci) w
        S₁ : Stk a₀ M (stkW θ pend ++ base) m₁
        S₁ = stk-same S refl (λ _ _ → refl) (Stk.hlt S)
        ex₁ : e₁ x ≡ just (cellPtr ci)
        ex₁ = trans (set-miss e t w x xt) ex
        σ₀ σ₁ : VState
        σ₀ = vstate frm bl (wts n (q ∷ qs)) e m st
        σ₁ = vstate frm bl (brt t (suc n) [] n []) e₁ m₁ st
        L1 : stepS P σ₀ ≡ σ₁
        L1 = ld-step frm bl (brt t (suc n) [] n []) st t x (cellOff wC q) ci e m ex hq (Stk.hlt S)
        T1 : ∀ {N′ τ} → Tr N′ τ → stepS P σ₀ ≡ τ → Tr (suc N′) σ₀
        T1 tr′ q′ = tr-step (λ _ → res-at σ₀ refl (resL {e} {m} {x} {cellOff wC q} (brt t (suc n) [] n []) (load-ok e m x ci (cellOff wC q) ex hq)))
                            (subst (λ τ → Tr _ τ) (sym q′) tr′)
        B1 : stepS P σ₁ ≡ (if isNil v then jumpS σ₁ (suc n) [] else jumpS σ₁ n [])
        B1 = brt-step frm bl st t (suc n) [] n [] e₁ m₁ (set-hit e t w) (tag-tree θ v) (Stk.hlt S₁)
        keep₁ : ∀ y → ¬ y ≡ t → e₁ y ≡ e y
        keep₁ y ne = set-miss e t w y ne
        by : ∀ (u : MV T) → u ≡ v → WOut n (q ∷ qs) e m a₀ M θ ((v , nv) ∷ ks) pend base
        by (mmu i (minl o)) refl = record
          { N = 2 + WOut.N R ; e′ = WOut.e′ R ; m′ = WOut.m′ R
          ; run = step+ (suc (WOut.N R)) σ₀ σ₁ L1 (step+ (WOut.N R) σ₁ σ₂ (trans B1 (jump-eq σ₁ (suc n) [] bs refl)) (WOut.run R))
          ; keepE = λ y ne → trans (WOut.keepE R y ne) (keep₁ y ne)
          ; stk = WOut.stk R
          ; same = same-trans (same-ld w m ci) (WOut.same R)
          ; tr = T1 (tr-step (λ _ → tt) (subst (Tr (WOut.N R)) (sym (trans B1 (jump-eq σ₁ (suc n) [] bs refl))) (WOut.tr R))) L1
          }
          where
            σ₂ = vstate frm bl (wts (2 + n) qs) e₁ m₁ st
            R = waits-run (2 + n) qs wb ci θ ks e₁ pend base m₁ xt ex₁ (ka-same (same-ld w m ci) KA) S₁
        by (mmu i (minr o)) refl = record
          { N = 4 + WOut.N R ; e′ = WOut.e′ R ; m′ = WOut.m′ R
          ; run = step+ (3 + WOut.N R) σ₀ σ₁ L1 (step+ (2 + WOut.N R) σ₁ σ₂ (trans B1 (jump-eq σ₁ n [] bn refl))
                    (step+ (suc (WOut.N R)) σ₂ σ₃ (push-step frm bl (jmp (suc n) []) st t e₁ m₁ (set-hit e t w) (Stk.hlt S₁))
                      (step+ (WOut.N R) σ₃ σ₄ (jmp-step frm bl st (suc n) [] e₁ m₂ bs refl (Stk.hlt S₂)) (WOut.run R))))
          ; keepE = λ y ne → trans (WOut.keepE R y ne) (keep₁ y ne)
          ; stk = WOut.stk R
          ; same = same-trans (same-ld w m ci) (same-trans (same-push w m₁) (WOut.same R))
          ; tr = T1 (tr-step (λ _ → tt) (subst (Tr (2 + WOut.N R)) (sym (trans B1 (jump-eq σ₁ n [] bn refl)))
                     (tr-step (λ _ → tt) (subst (Tr (suc (WOut.N R))) (sym (push-step frm bl (jmp (suc n) []) st t e₁ m₁ (set-hit e t w) (Stk.hlt S₁)))
                       (tr-step (λ _ → tt) (subst (Tr (WOut.N R)) (sym (jmp-step frm bl st (suc n) [] e₁ m₂ bs refl (Stk.hlt S₂))) (WOut.tr R))))))) L1
          }
          where
            m₂ = pushM w m₁
            S₂ : Stk a₀ M (w ∷ stkW θ pend ++ base) m₂
            S₂ = stk-push w S₁
            σ₂ = vstate frm bl (vpush t ⨾ jmp (suc n) []) e₁ m₁ st
            σ₃ = vstate frm bl (jmp (suc n) []) e₁ m₂ st
            σ₄ = vstate frm bl (wts (2 + n) qs) e₁ m₂ st
            R = waits-run (2 + n) qs wb ci θ ks e₁ ((v , nv) ∷ pend) base m₂ xt ex₁
                  (ka-same (same-trans (same-ld w m ci) (same-push w m₁)) KA) S₂
