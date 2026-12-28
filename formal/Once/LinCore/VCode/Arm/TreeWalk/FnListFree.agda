-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWalk.FnListFree — plan 0.159, the drop of an owned list: ★★ THE LIST FREE'S RUN AT ITS
-- NAME (`FnFree.FF.FreeRunAt`, as the tree's `free-run`). Its code facts decided at the list's fields (`covL?`: a flat
-- layer, one child at the link word); called with the list's word, the null list returns at once, a cell walks to the
-- last (`ListFree.LFR.Walk.walk`) and `vfreec` frees the chain met (`Free.FR.freeLnk`): the list's cells freed.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_)
import Data.Nat
import Data.Nat.Properties
open import Data.List using (List; []; _∷_; length; map)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Bool.Base using (Bool; true; false; T; _∧_; if_then_else_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState)
open import Once.CCC.Label using (e-fn)

module Once.LinCore.VCode.Arm.TreeWalk.FnListFree (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; LF; LF∙; μt; Kone; _⊕f_)
open import Once.LinCore.Image.Universe fmt bw using (univ; module ProgramW)
open import Once.LinCore.Core.Values fmt bw using (MV; Id; mmu; minl; minr; wsz)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; vcall; _⨾_; ret; module Step; module Machine)
open import Once.LinCore.Lower fmt bw using (nameOf)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; cellLink; listOf; lastK)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (layIn; kidsOf; flatL)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat; flat-of)
open import Once.LinCore.VCode.Arm.TreeWalk.CoverSum fmt ans bw using (wCT)
open import Once.LinCore.VCode.Arm.TreeWalk.FnRunLent fmt ans bw using (wsz-layIn)
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Arm.Monoid.Function
import Once.LinCore.VCode.Arm.Recursion.Cells
import Once.LinCore.VCode.Arm.TreeWalk.Call
import Once.LinCore.VCode.Arm.TreeWalk.ChainFree
import Once.LinCore.VCode.Arm.TreeWalk.Free
import Once.LinCore.VCode.Arm.TreeWalk.FnFree
import Once.LinCore.VCode.Arm.TreeWalk.ListFree
import Once.LinCore.VCode.Arm.TreeWalk.Pushes
import Once.LinCore.VCode.Arm.TreeWalk.Visited
import Once.LinCore.VCode.Sim.Words
import Once.LinCore.Words
import Once.LinCore.VCode.Arm.TreeWalk.SumSem
import Data.List.Properties
import Once.LinCore.VCode.Trace.Residue
import Once.CCC.Codegen.AllocExpandChain

private
  ∧-split : ∀ a {b} → a ∧ b ≡ true → (a ≡ true) × (b ≡ true)
  ∧-split true  e = refl , e
  ∧-split false ()

  last1 : ∀ ks {w} → lastK ks w ≡ true → Σ ℕ λ p → (ks ≡ p ∷ []) × ((suc p Data.Nat.≡ᵇ w) ≡ true)
  last1 (p ∷ []) e = p , refl , e
  last1 []           ()
  last1 (_ ∷ _ ∷ _) ()

module LFF {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
           (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
           (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
           (Pv : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; set; sets; gets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepS; stepsS; findFn; ∅; susp; enterM; Susp)
  open Once.LinCore.VCode.Sim.Words.VRelW fmt ans bw {FS} U wordOf using (VV; place)
  open Once.LinCore.Words.Rel fmt ans bw {FS} U wordOf using (cellPtr)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv
    using (Freed; Cells; module Kept; kept-freed; kept-refl; freed-nil; cells-eq; brt-step; jump-eq; step+)
  open Once.LinCore.VCode.Arm.Monoid.Function.C fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (cells-enter)
  open Once.LinCore.VCode.Arm.TreeWalk.Call.TWC fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (callNone)
  open Once.LinCore.VCode.Arm.TreeWalk.ChainFree.CF fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (ser-map; cs-tids)
  open Once.LinCore.VCode.Arm.TreeWalk.Free.FR fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (freeLnk)
  open Once.LinCore.VCode.Arm.TreeWalk.FnFree.FF fmt ans bw ds f ldConst fr wordOf Pv using (FreeRunAt)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr Pv using (Tr; tr-step; tr-+)
  open Once.CCC.Codegen.AllocExpandChain {FS} using (Lnk; lnk-frame)
  open Lowering U ncty using (cellOff; listFree)

  -- ★ THE LIST FREE'S CODE FACTS: a flat layer, its one child at the link word
  record CovL (G : LF) : Set where
    field
      fG  : Flat G
      p   : ℕ
      kE  : p ∷ [] ≡ kidsOf G 0
      wE  : (proj₂ (layIn G 0) Data.Nat.≡ᵇ wCT G) ≡ true
      lk  : cellOff (wCT G) p ≡ cellLink

  -- (the lowering's choice, `Lowering.listOf`, is these facts)
  covL : ∀ G → listOf (Kone ⊕f G) ≡ true → CovL G
  covL G l =
    let (ef , r) = ∧-split (flatL G) l
        (lk′ , ew) = ∧-split (lastK (kidsOf G 0) (wCT G)) r
        (p , ke , sp) = last1 (kidsOf G 0) lk′
    in record { fG = flat-of G ef ; p = p ; kE = sym ke ; wE = ew
              ; lk = cong (λ b → if b then cellLink else suc p) sp }

  private
    steps-+ : ∀ n k σ → stepsS Pv (n + k) σ ≡ stepsS Pv k (stepsS Pv n σ)
    steps-+ zero    k σ = refl
    steps-+ (suc n) k σ = steps-+ n k (stepS Pv σ)

  -- ★★ THE LIST FREE'S RUN at the name `nameOf j`: called with the list's word, it returns nothing, the list's cells freed
  lfree-run : ∀ {G : LF} (C : CovL G) j → findFn Pv (e-fn (nameOf j)) ≡ just (listFree j (Kone ⊕f G)) → FreeRunAt (CovL.fG C) (nameOf j)
  lfree-run {G} C j fF frm₀ bl₀ cK st₀ e₀ m₀ as xw θ v eg vvV CE hm =
    callNone Fw (nameOf j) fF frm₀ bl₀ cK st₀ e₀ m₀ as (xw ∷ []) eg hm (byV v refl vvV CE)
    where
      fG = CovL.fG C
      p = CovL.p C
      wC = wCT G
      Fw = listFree j (Kone ⊕f G)
      mE = enterM (fr Fw) m₀
      eP = sets ∅ (0 ∷ []) (xw ∷ [])
      stF = susp frm₀ bl₀ e₀ cK [] ∷ st₀
      hp = LocState.heapMem (Mem.loc m₀)
      nE : proj₂ (layIn G 0) ≡ wC
      nE = Data.Nat.Properties.≡ᵇ⇒≡ (proj₂ (layIn G 0)) wC (subst T (sym (CovL.wE C)) tt)
      wlen : wsz (LF∙ G (μt (Kone ⊕f G))) ≡ wC
      wlen = trans (sym (wsz-layIn {G} fG 0)) nE
      open Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ fmt ans bw {FS} U ncty wordOf ldConst fr Pv {G} using (treeW; kid-word)
      open Once.LinCore.VCode.Arm.TreeWalk.Visited.TCs fmt ans bw fG using (cs)
      open Once.LinCore.VCode.Arm.Recursion.Cells.TC fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG using (tids)
      open Once.LinCore.VCode.Arm.TreeWalk.ListFree.LFR fmt ans bw {FS} U ncty wordOf ldConst fr Pv
      open Walk fG p wC (CovL.kE C) nE wlen (CovL.lk C) (fr Fw) (VFun.blocks Fw) stF refl refl θ hp (Mem.alloc m₀)
      σ₀ : VState
      σ₀ = vstate (fr Fw) (VFun.blocks Fw) (VFun.entry Fw) eP mE stF
      EX : ∀ {w} → xw ∷ [] ≡ w ∷ [] → eP 0 ≡ just w
      EX refl = refl
      Body : MV (μt (Kone ⊕f G)) → Set
      Body u = Σ ℕ λ N → Σ Env λ e′ → Σ Mem λ m′
        → stepsS Pv N σ₀ ≡ vstate (fr Fw) (VFun.blocks Fw) (ret []) e′ m′ stF
        × Freed mE m′ (map (place θ) (tids u)) × Tr N σ₀
      byV : ∀ u → v ≡ u → VV (θ , hp , Mem.alloc m₀) u (xw ∷ []) → Cells wC (Mem.alloc m₀) (map (place θ) (tids u)) → Body u
      -- the null list: on to `ret` at once, nothing freed
      byV (mmu i (minl x)) _ vv _ =
        1 , eP , mE , step+ 0 σ₀ _ S1 refl , freed-nil (kept-refl mE hm) , tr-step (λ _ → tt) (λ _ ())
        where
          S1 = trans (brt-step (fr Fw) (VFun.blocks Fw) stF 0 2 [] 0 (0 ∷ []) eP mE (EX (kid-word vv)) refl hm)
                     (jump-eq σ₀ 2 [] refl refl)
      -- a cell: the walk to the last, then the chain freed
      byV (mmu i (minr pv)) _ vv CEv =
        suc (WOut.N W + 1) , e′ , proj₁ FL
        , step+ (WOut.N W + 1) σ₀ σ₁ S1 (trans (steps-+ (WOut.N W) 1 σ₁) (trans (cong (stepsS Pv 1) (WOut.run W)) (step+ 0 (vstate (fr Fw) (VFun.blocks Fw) (freeC wC) e′ (WOut.m′ W) stF) _ (proj₁ (proj₂ FL)) refl)))
        , subst (Freed mE (proj₁ FL)) (cong (map (place θ)) (sym ids)) (kept-freed (WOut.kept W) (proj₁ (proj₂ (proj₂ FL))))
        , tr-step (λ _ → tt) (subst (Tr (WOut.N W + 1)) (sym S1)
            (tr-+ (WOut.tr W) (subst (Tr 1) (sym (WOut.run W)) (tr-step (λ _ → tt) (λ _ ())))))
        where
          xwC : xw ≡ cellPtr (place θ i)
          xwC = Data.List.Properties.∷-injectiveˡ (kid-word vv)
          e₁ : Env
          e₁ = sets eP (1 ∷ []) (xw ∷ [])
          σ₁ : VState
          σ₁ = vstate (fr Fw) (VFun.blocks Fw) loopC e₁ mE stF
          S1 : stepS Pv σ₀ ≡ σ₁
          S1 = trans (brt-step (fr Fw) (VFun.blocks Fw) stF 0 2 [] 0 (0 ∷ []) eP mE (EX (kid-word vv)) refl hm)
                     (jump-eq σ₀ 0 (0 ∷ []) refl refl)
          W : WOut e₁ mE i (mmu i (minr pv))
          W = walk (Once.LinCore.VCode.Arm.TreeWalk.SumSem.SM.sz fmt ans bw fG (mmu i (minr pv))) i pv 0
                (Data.Nat.Properties.≤-refl) (subst (λ w → VV (θ , hp , Mem.alloc m₀) (mmu i (minr pv)) (w ∷ [])) xwC vv)
                e₁ mE (cong just xwC) (λ _ → refl) hm
          e′ = WOut.e′ W
          ids : tids (mmu i (minr pv)) ≡ i ∷ WOut.rest W
          ids = trans (sym (cs-tids fG (mmu i (minr pv)))) (WOut.ide W)
          CEL : Cells wC (Mem.alloc (WOut.m′ W)) (place θ i ∷ map (place θ) (WOut.rest W))
          CEL = cells-eq (Kept.k-al (WOut.kept W)) (subst (Cells wC (Mem.alloc mE)) (cong (map (place θ)) ids) (cells-enter CEv))
          LNK : Lnk (LocState.heapMem (Mem.loc (WOut.m′ W))) (θ i) (map θ (WOut.rest W)) (θ (WOut.last W))
          LNK = lnk-frame hp _ (θ i) (map θ (WOut.rest W)) (θ (WOut.last W)) (λ y _ → Kept.k-heap (WOut.kept W) _) (WOut.lnk W)
          FL = freeLnk (fr Fw) (VFun.blocks Fw) stF wC 0 4 (ret []) e′ (WOut.m′ W) (place θ i) (map (place θ) (WOut.rest W)) (place θ (WOut.last W))
                 (trans (WOut.ex W) (cong just xwC)) (WOut.el W)
                 (subst (λ zs → Lnk (LocState.heapMem (Mem.loc (WOut.m′ W))) (θ i) zs (θ (WOut.last W))) (sym (ser-map θ (WOut.rest W))) LNK)
                 CEL (Kept.k-hlt (WOut.kept W))
