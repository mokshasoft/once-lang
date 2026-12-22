-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Walk.LoopReuse — plan 0.159 arm 4 (rev) B2(c): ★ THE OWNED REVERSING WALK ON THE MACHINE
-- (`Lowering.AccWalkCode.listReuse` at the step that pushes the node's head onto the accumulator — `stepR` of the build
-- `[v 0, v 2]`: the head its own field, only the link written; bench/cata/hand/list-rev.s's owned loop). From the
-- entry's branch, each cell of the list's segment: its link loaded into `t`, the accumulator stored as its link, the
-- cell the accumulator, `t` the node, the branch again; nil: the `ret` of the accumulator. The heap is the segment
-- relinked onto the accumulator (`relinkH`), only the cells' link words written; nothing else changes but registers.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_)
import Data.Nat
import Data.Nat.Properties
open import Data.List using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
import Data.List.Relation.Unary.AllPairs
open import Data.Maybe.Base using (Maybe; just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary.Negation.Core using (¬_)
open import Data.Unit.Base using (tt)
open import Data.Bool.Base using (false)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState; AllocState; module AllocState; module MemOps)
open import Once.Memory.HeapAddress using (HeapLocation)

module Once.LinCore.VCode.Arm.Walk.LoopReuse
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Data.List.Membership.Propositional using (_∈_)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Values fmt bw using (Id; serial)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; vblock; VCode; VIns; vld; vst; vmov; brt; ret; _⨾_; module Step; module Machine)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (cellLink)
open import Once.CCC.Codegen.AllocExpandRen using (ref-of)
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Trace.Residue

module WR {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; cellLoc; cellPtr)
  open MemOps {FS} using (writeHeapMem)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; set)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepS; stepsS; blockAt; Susp)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-miss; set-hit)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (ldM; ld-step; st-step; stM; inb; wh-miss)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr P
    using (LSeg; nilW; mov-step; jump-eq; brt-step; step+; Cells; module Cells; serials)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; VResR; tr-step; tr-+; steps-+)

  -- ★ the segment relinked onto `y`: each cell's link the one before it, the first's `y`
  relinkH : (HeapLocation → Maybe W) → List Id → W → HeapLocation → Maybe W
  relinkH H []       y = H
  relinkH H (i ∷ is) y = relinkH (writeHeapMem H (cellLoc i cellLink) y) is (cellPtr i)

  -- …and the accumulator at its end: the last cell, or `y`
  lastP : W → List Id → W
  lastP y []       = y
  lastP y (i ∷ is) = lastP (cellPtr i) is

  private
    tr-then : ∀ {N σ σ₁} → stepS P σ ≡ σ₁ → VResR σ → Tr N σ₁ → Tr (suc N) σ
    tr-then {N} e r t = tr-step r (subst (Tr N) (sym e) t)

    -- a write at another cell's link leaves a segment
    lseg-wr : ∀ (H : HeapLocation → Maybe W) i y {x} hs is → All (λ j → ¬ serial i ≡ serial j) is → LSeg H x hs is
            → LSeg (writeHeapMem H (cellLoc i cellLink) y) x hs is
    lseg-wr H i y []       []       []       s = s
    lseg-wr H i y (h ∷ hs) (j ∷ is) (d ∷ ds) (px , hh , n , hn , s) =
        px , trans (wh-miss H (cellLoc i cellLink) y (cellLoc j _) (λ e → d (cong (ref-of {FS}) e))) hh
      , n , trans (wh-miss H (cellLoc i cellLink) y (cellLoc j cellLink) (λ e → d (cong (ref-of {FS}) e))) hn
      , lseg-wr H i y hs is ds s
    lseg-wr H i y []       (_ ∷ _)  _        ()
    lseg-wr H i y (_ ∷ _)  []       _        ()

    -- an id's serial apart from every other's, over the ids
    all-ser : ∀ {i} is → All (λ b → ¬ serial i ≡ b) (serials is) → All (λ j → ¬ serial i ≡ serial j) is
    all-ser []       []       = []
    all-ser {i} (j ∷ is) (d ∷ ds) = d ∷ all-ser {i} is ds

    -- the cells after the first
    cells-tl : ∀ {k al i is} → Cells k al (i ∷ is) → Cells k al is
    cells-tl C = record
      { c-live  = Data.List.Relation.Unary.All.tail (Cells.c-live C)
      ; c-pos   = Cells.c-pos C
      ; c-uniq  = Data.List.Relation.Unary.AllPairs.tail (Cells.c-uniq C)
      ; c-below = Data.List.Relation.Unary.All.tail (Cells.c-below C) }

    -- the first cell's link word in its block
    in-link : ∀ {k al i is} → Cells k al (i ∷ is) → cellLink Data.Nat.< AllocState.block-size al (serial i)
    in-link C = subst (cellLink Data.Nat.<_) (sym (proj₁ (Data.List.Relation.Unary.All.head (Cells.c-live C)))) (Cells.c-pos C)

  -- `x` the node, `t` its link, `acc` the accumulator (distinct where one is written)
  module Loop (frm : ℕ) (bl : List (VBlock ℕ)) (st : List Susp) (x t acc : ℕ)
              (dxt : ¬ x ≡ t) (dax : ¬ acc ≡ x) (dat : ¬ acc ≡ t)
              (b0 : blockAt bl 0 ≡ just (vblock [] (vld t x cellLink ⨾ vst x cellLink acc ⨾ vmov acc x ⨾ vmov x t ⨾ brt x 1 [] 0 [])))
              (b1 : blockAt bl 1 ≡ just (vblock [] (ret (acc ∷ [])))) where
    entC bodyC retC : VCode ℕ
    entC  = brt x 1 [] 0 []
    bodyC = vld t x cellLink ⨾ vst x cellLink acc ⨾ vmov acc x ⨾ vmov x t ⨾ entC
    retC  = ret (acc ∷ [])

    -- ★★ THE LOOP: from the entry's branch to the `ret`, the segment relinked
    run : ∀ hs is (e : Env) m {xw y} → e x ≡ just xw → e acc ≡ just y
        → LSeg (LocState.heapMem (Mem.loc m)) xw hs is → Cells 2 (Mem.alloc m) is
        → LocState.halted (Mem.loc m) ≡ false
        → Σ ℕ λ N → Σ Env λ e′ → Σ Mem λ m′ → stepsS P N (vstate frm bl entC e m st) ≡ vstate frm bl retC e′ m′ st
            × e′ acc ≡ just (lastP y is)
            × (∀ l → LocState.heapMem (Mem.loc m′) l ≡ relinkH (LocState.heapMem (Mem.loc m)) is y l)
            × Mem.alloc m′ ≡ Mem.alloc m × LocState.halted (Mem.loc m′) ≡ false
            × LocState.ev-log (Mem.loc m′) ≡ LocState.ev-log (Mem.loc m)
            × Tr N (vstate frm bl entC e m st)
    run [] [] e m ex ea refl C hm =
      1 , e , m , step+ 0 σE _ B refl , ea , (λ _ → refl) , refl , hm , refl , tr-then B (λ _ → tt) (λ _ ())
      where
        σE = vstate frm bl entC e m st
        B : stepS P σE ≡ vstate frm bl retC e m st
        B = trans (brt-step frm bl st x 1 [] 0 [] e m ex refl hm) (jump-eq σE 1 [] b1 refl)
    run (h ∷ hs) (i ∷ is) e m {y = y} ex ea (refl , hh , n , hn , seg) C hm =
      suc (suc (suc (suc (suc (proj₁ R))))) , proj₁ (proj₂ R) , proj₁ (proj₂ (proj₂ R))
      , step+ (suc (suc (suc (suc (proj₁ R))))) σE σ0 B (step+ (suc (suc (suc (proj₁ R)))) σ0 σ1 L (step+ (suc (suc (proj₁ R))) σ1 σ2 S
          (step+ (suc (proj₁ R)) σ2 σ3 M1 (step+ (proj₁ R) σ3 σ4 M2 (proj₁ (proj₂ (proj₂ (proj₂ R))))))))
      , proj₁ (proj₂ (proj₂ (proj₂ (proj₂ R))))
      , proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ R)))))
      , proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ R))))))
      , proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ R)))))))
      , proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ R))))))))
      , tr-then B (λ _ → tt) (tr-then L (λ _ → tt) (tr-then S (λ _ → tt) (tr-then M1 (λ _ → tt) (tr-then M2 (λ _ → tt)
          (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ R)))))))))))))
      where
        σE = vstate frm bl entC e m st
        σ0 = vstate frm bl bodyC e m st
        B : stepS P σE ≡ σ0
        B = trans (brt-step frm bl st x 1 [] 0 [] e m ex refl hm) (jump-eq σE 0 [] b0 refl)
        e₁ = set e t n
        m₁ = ldM m (cellPtr i) n
        σ1 = vstate frm bl (vst x cellLink acc ⨾ vmov acc x ⨾ vmov x t ⨾ entC) e₁ m₁ st
        L : stepS P σ0 ≡ σ1
        L = ld-step frm bl (vst x cellLink acc ⨾ vmov acc x ⨾ vmov x t ⨾ entC) st t x cellLink i e m ex hn hm
        x₁ : e₁ x ≡ just (cellPtr i)
        x₁ = trans (set-miss e t n x dxt) ex
        a₁ : e₁ acc ≡ just y
        a₁ = trans (set-miss e t n acc dat) ea
        m₂ = stM m₁ (cellPtr i) y (cellLoc i cellLink)
        σ2 = vstate frm bl (vmov acc x ⨾ vmov x t ⨾ entC) e₁ m₂ st
        S : stepS P σ1 ≡ σ2
        S = st-step frm bl (vmov acc x ⨾ vmov x t ⨾ entC) st x cellLink acc i e₁ m₁ x₁ a₁
              (inb (Mem.alloc m) i cellLink (proj₂ (Data.List.Relation.Unary.All.head (Cells.c-live C))) (in-link C)) hm
        e₂ = set e₁ acc (cellPtr i)
        σ3 = vstate frm bl (vmov x t ⨾ entC) e₂ m₂ st
        M1 : stepS P σ2 ≡ σ3
        M1 = mov-step frm bl (vmov x t ⨾ entC) st acc x e₁ m₂ x₁ hm
        t₂ : e₂ t ≡ just n
        t₂ = trans (set-miss e₁ acc (cellPtr i) t (λ q → dat (sym q))) (set-hit e t n)
        e₃ = set e₂ x n
        σ4 = vstate frm bl entC e₃ m₂ st
        M2 : stepS P σ3 ≡ σ4
        M2 = mov-step frm bl entC st x t e₂ m₂ t₂ hm
        R = run hs is e₃ m₂ {n} {cellPtr i} (set-hit e₂ x n)
              (trans (set-miss e₂ x n acc dax) (set-hit e₁ acc (cellPtr i)))
              (lseg-wr (LocState.heapMem (Mem.loc m)) i y hs is (all-ser {i} is (Data.List.Relation.Unary.AllPairs.head (Cells.c-uniq C))) seg)
              (cells-tl C) hm
