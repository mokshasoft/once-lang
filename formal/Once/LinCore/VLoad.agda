-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VLoad — plan 0.159 R2b (D615): ★ A CELL'S WORDS LOADED
-- INTO FRESH NAMES on the VCode machine (`eout`, `xchg`, the cells' opens).
--
-- `vld d p o`, `p` holding a cell's pointer: `d` bound to the heap's word
-- at the cell's offset `o`, the heap, allocator and halting kept (only
-- `Input1`/`Output` change). `ldN p o ds`: one such step per name, the
-- names bound pairwise to the cell's words (`sets`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_)
import Data.Nat
import Data.Nat.Properties
open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.List using (List; []; _∷_; length)
import Data.List
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Maybe using (Maybe; just; nothing; maybe′)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Relation.Nullary using (¬_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Flat using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Locations using (ValueLocation; AtStack; AtDynamic)
open import Once.Memory.HeapAddress using (HeapLocation; heap-loc)

module Once.LinCore.VLoad
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Keys fmt bw using (Univ; cty)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode fmt using (VFun; VCode; VIns; vld; vtag; _⨾_; module Step; module Machine)
open import Once.LinCore.VLower fmt bw using (ldN)
import Once.LinCore.VNames
import Once.LinCore.EmitStop

open import Data.List.Membership.Propositional using (_∈_)
open import Once.LinCore.VLower fmt bw using (module Lowering)

module L {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
         (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; At; cellLoc; cellPtr)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; mem; module Mem; run; withI; withO; named; set; sets; stepI; faultM)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; stepsS)
  open Once.LinCore.VNames.N fmt ans bw {FS} ldConst using (set-miss)
  open Once.LinCore.EmitStop fmt {FS} using (ns-heap; gate-ns; ld-res)
  open ExecFinal {FS} using (exec-load-at-resolved; exec-load-with-value)
  open MemOps {FS} using (writeHeapMem; writeLoc)
  open Lowering U ncty using (seqI)

  -- the machine after `x` in `Input1`, the word in `Output`
  ldM : Mem → W → W → Mem
  ldM m x w = mem (record (Mem.loc m) { regs = writeReg (writeReg (LocState.regs (Mem.loc m)) Input1 x) Output w }) (Mem.alloc m)

  -- ★ the load of a cell's word
  vld-cell : ∀ i j m {w} → LocState.heapMem (Mem.loc m) (cellLoc i j) ≡ just w
           → run (load-at j) (withI (cellPtr i) m) ≡ ldM m (cellPtr i) w
  vld-cell i j (mem s al) {w} h =
    cong (λ L → mem L al)
      (trans (cong (λ G → exec-load-at-resolved j Output G s′) (gate-ns ns-heap al j))
        (trans (ld-res j Output (just (AtDynamic (cellLoc i 0))) s′)
          (cong (λ x → exec-load-with-value Output x s′)
            (trans (cong (λ o → LocState.heapMem s (heap-loc _ o)) (Data.Nat.Properties.+-identityʳ j)) h))))
    where
      s′ = record s { regs = writeReg (LocState.regs s) Input1 (cellPtr i) }

  -- a running machine steps by its instruction
  step-run : ∀ {σ X : VState} → stepS P σ ≡ (if LocState.halted (Mem.loc (VState.vmem σ)) then σ else X)
           → LocState.halted (Mem.loc (VState.vmem σ)) ≡ false → stepS P σ ≡ X
  step-run {σ} {X} e h = trans e (cong (λ b → if b then σ else X) h)

  -- steps compose
  steps-+ : ∀ a b σ → stepsS P (a + b) σ ≡ stepsS P b (stepsS P a σ)
  steps-+ zero    b σ = refl
  steps-+ (suc a) b σ = steps-+ a b (stepS P σ)

  -- ★ one load step
  ld-step : ∀ frm bl c st d p o i (e : Env) m {w} → e p ≡ just (cellPtr i)
          → LocState.heapMem (Mem.loc m) (cellLoc i o) ≡ just w → LocState.halted (Mem.loc m) ≡ false
          → stepS P (vstate frm bl (vld d p o ⨾ c) e m st) ≡ vstate frm bl c (set e d w) (ldM m (cellPtr i) w) st
  ld-step frm bl c st d p o i e m {w} ep hp h =
    trans (step-run refl h)
      (cong (λ r → vstate frm bl c (proj₁ r) (proj₂ r) st)
        (trans (cong (maybe′ (λ x → named d e (run (load-at o) (withI x m))) (e , faultM m)) ep)
               (cong (named d e) (vld-cell i o m hp))))

  -- (D725) a tag literal into `Output`
  tagM : Mem → ℕ → Mem
  tagM m t = mem (record (Mem.loc m) { regs = writeReg (LocState.regs (Mem.loc m)) Output (SV-Tag t) }) (Mem.alloc m)

  tag-run : ∀ t s al → run (instr-load-tag-lit t) (mem s al) ≡ tagM (mem s al) t
  tag-run t s al = refl

  -- ★★ a cell's words, from offset `o`, into the names `ds`
  ldN-run : ∀ frm bl c st p i o ds ws (e : Env) m → e p ≡ just (cellPtr i) → All (λ d → ¬ p ≡ d) ds
          → At (LocState.heapMem (Mem.loc m)) i o ws → length ds ≡ length ws → LocState.halted (Mem.loc m) ≡ false
          → Σ Mem λ m′ → stepsS P (length ds) (vstate frm bl (seqI (ldN p o ds) c) e m st) ≡ vstate frm bl c (sets e ds ws) m′ st
              × LocState.heapMem (Mem.loc m′) ≡ LocState.heapMem (Mem.loc m) × LocState.halted (Mem.loc m′) ≡ false
              × Mem.alloc m′ ≡ Mem.alloc m × LocState.ev-log (Mem.loc m′) ≡ LocState.ev-log (Mem.loc m)
  ldN-run frm bl c st p i o []       []       e m ep nd _        _  h = m , refl , refl , h , refl , refl
  ldN-run frm bl c st p i o (d ∷ ds) (w ∷ ws) e m ep (pd ∷ nd) (hw , at) eq h =
    let r = ldN-run frm bl c st p i (suc o) ds ws (set e d w) (ldM m (cellPtr i) w)
              (trans (set-miss e d w p pd) ep) nd at (Data.Nat.Properties.suc-injective eq) h
    in proj₁ r
       , trans (cong (stepsS P (length ds)) (ld-step frm bl (seqI (ldN p (suc o) ds) c) st d p o i e m ep hw h)) (proj₁ (proj₂ r))
       , proj₂ (proj₂ r)

  -- ★ (D725) one tag step: the name bound to the tag word, only the registers changed
  tag-step : ∀ frm bl c st d t (e : Env) m → LocState.halted (Mem.loc m) ≡ false
           → stepS P (vstate frm bl (vtag d t ⨾ c) e m st) ≡ vstate frm bl c (set e d (SV-Tag t)) (tagM m t) st
  tag-step frm bl c st d t e (mem s al) h = step-run refl h

  -- ★ (D725) names each bound to the tag `t` (a null layer's words)
  tagsN-run : ∀ frm bl c st ds t (e : Env) m → LocState.halted (Mem.loc m) ≡ false
            → Σ Mem λ m′ → stepsS P (length ds) (vstate frm bl (seqI (Data.List.map (λ n → vtag n t) ds) c) e m st)
                             ≡ vstate frm bl c (sets e ds (Data.List.map (λ _ → SV-Tag t) ds)) m′ st
                × LocState.heapMem (Mem.loc m′) ≡ LocState.heapMem (Mem.loc m) × LocState.halted (Mem.loc m′) ≡ false
                × Mem.alloc m′ ≡ Mem.alloc m × LocState.ev-log (Mem.loc m′) ≡ LocState.ev-log (Mem.loc m)
  tagsN-run frm bl c st []       t e m h = m , refl , refl , h , refl , refl
  tagsN-run frm bl c st (d ∷ ds) t e (mem s al) h =
    let r = tagsN-run frm bl c st ds t (set e d (SV-Tag t)) (tagM (mem s al) t) h
    in proj₁ r
       , trans (cong (stepsS P (length ds)) (tag-step frm bl (seqI (Data.List.map (λ n → vtag n t) ds) c) st d t e (mem s al) h)) (proj₁ (proj₂ r))
       , proj₂ (proj₂ r)

  -- ★ (D726) a store into a cell's word: `Input1` the pointer, `Output` the word, the heap written there
  stM : Mem → W → W → HeapLocation → Mem
  stM m x y hl = mem (record (Mem.loc m) { regs = writeReg (writeReg (LocState.regs (Mem.loc m)) Input1 x) Output y
                                         ; heapMem = writeHeapMem (LocState.heapMem (Mem.loc m)) hl y }) (Mem.alloc m)

  writeLoc-dyn : ∀ (s : LocState FS) hl v → writeLoc s (AtDynamic hl) v ≡ record s { heapMem = writeHeapMem (LocState.heapMem s) hl v }
  writeLoc-dyn s hl (SV-Ptr (AtStack f k))  = refl
  writeLoc-dyn s hl (SV-Ptr (AtDynamic v))  = refl
  writeLoc-dyn s hl (SV-Tag t)              = refl
  writeLoc-dyn s hl (SV-Lit p v)            = refl
  writeLoc-dyn s hl (SV-Code c)             = refl

  vst-cell : ∀ i j m y → ExecFinal.in-block? {FS} (ExecFinal.live-size {FS} (Mem.alloc m)) (AtDynamic (cellLoc i (j + 0))) ≡ true
           → run (store-at j) (withO y (withI (cellPtr i) m)) ≡ stM m (cellPtr i) y (cellLoc i (j + 0))
  vst-cell i j (mem s al) y ib =
    cong (λ L → mem L al)
      (trans (cong (λ G → ExecFinal.exec-store-at-resolved {FS} (ExecFinal.live-size {FS} al) j G y s′) (gate-ns ns-heap al j))
             (trans (cong (λ b → ExecFinal.exec-store-in-block {FS} b (AtDynamic (cellLoc i (j + 0))) y s′) ib)
                    (writeLoc-dyn s′ (cellLoc i (j + 0)) y)))
    where
      s′ = record s { regs = writeReg (writeReg (LocState.regs s) Input1 (cellPtr i)) Output y }
