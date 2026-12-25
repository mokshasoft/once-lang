-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Machine.AddrCell — plan 0.159, the other tree walks, map B25: ★ A CELL'S WORD BY ITS ADDRESS.
-- `vaddr d p k` at a cell's pointer leaves in `d` the address of the cell's word `k` (`addrPtr`); a load or a store at
-- offset 0 through it reads or writes that word (`LoadCell.ld-step`, `st-step` at an inner address). The lent tree
-- copy's holes are such addresses (`Lowering.TreeWrite.copyFun`: `pushAddr`, the hole `h`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_)
import Data.Nat
import Data.Nat.Properties
open import Data.Bool using (true; false; if_then_else_)
open import Data.List using (List)
open import Data.Maybe.Base using (Maybe; just; maybe′)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Locations using (AtStack; AtDynamic)
open import Once.Memory.HeapAddress using (HeapLocation; heap-loc)

module Once.LinCore.VCode.Machine.AddrCell (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Values fmt bw using (Id; serial)
import Once.Memory.HeapAddress
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VCode; vld; vst; vaddr; _⨾_; module Step; module Machine)
import Once.LinCore.VCode.Emit.Stop
import Once.LinCore.VCode.Machine.LoadCell
open import Data.List.Membership.Propositional using (_∈_)

module AC {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; cellLoc; cellPtr)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; mem; module Mem; run; withI; withO; named; set; faultM)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepS)
  open Once.LinCore.VCode.Emit.Stop fmt {FS} using (ns-heap; gate-ns; ld-res)
  open ExecFinal {FS} using (exec-load-at-resolved; exec-load-with-value; in-block?; exec-addr-in-block)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (ldM; stM; step-run; writeLoc-dyn)

  -- the address of cell `i`'s word `k`
  addrPtr : Id → ℕ → W
  addrPtr i k = SV-Ptr (AtDynamic (cellLoc i k))

  -- ★ the address taken: `Input1` the cell's pointer, `Output` the address
  vaddr-run : ∀ i k m → in-block? (AllocState.block-size (Mem.alloc m)) (AtDynamic (cellLoc i k)) ≡ true
            → run (addr-at k) (withI (cellPtr i) m) ≡ ldM m (cellPtr i) (addrPtr i k)
  vaddr-run i k (mem s al) ib =
    cong (λ L → mem L al)
      (trans (cong (λ b → exec-addr-in-block Output b (AtDynamic (heap-loc (Once.Memory.HeapAddress.mkHeapRef (serial i)) (k + 0))) s′) ib′)
             (cong (λ o → record s′ { regs = writeReg (LocState.regs s′) Output (SV-Ptr (AtDynamic (heap-loc (Once.Memory.HeapAddress.mkHeapRef (serial i)) o))) }) (Data.Nat.Properties.+-identityʳ k)))
    where
      s′ = record s { regs = writeReg (LocState.regs s) Input1 (cellPtr i) }
      ib′ : in-block? (AllocState.block-size al) (AtDynamic (heap-loc (Once.Memory.HeapAddress.mkHeapRef (serial i)) (k + 0))) ≡ true
      ib′ = subst (λ o → in-block? (AllocState.block-size al) (AtDynamic (heap-loc (Once.Memory.HeapAddress.mkHeapRef (serial i)) o)) ≡ true) (sym (Data.Nat.Properties.+-identityʳ k)) ib

  vaddr-step : ∀ frm bl c st d p i k (e : Env) m → e p ≡ just (cellPtr i)
             → in-block? (AllocState.block-size (Mem.alloc m)) (AtDynamic (cellLoc i k)) ≡ true → LocState.halted (Mem.loc m) ≡ false
             → stepS P (vstate frm bl (vaddr d p k ⨾ c) e m st) ≡ vstate frm bl c (set e d (addrPtr i k)) (ldM m (cellPtr i) (addrPtr i k)) st
  vaddr-step frm bl c st d p i k e m ep ib h =
    trans (step-run refl h)
      (cong (λ r → vstate frm bl c (proj₁ r) (proj₂ r) st)
        (trans (cong (maybe′ (λ x → named d e (run (addr-at k) (withI x m))) (e , faultM m)) ep)
               (cong (named d e) (vaddr-run i k m ib))))

  -- ★ a load through an address: the word there
  vld-addr : ∀ i k m {w} → LocState.heapMem (Mem.loc m) (cellLoc i k) ≡ just w
           → run (load-at 0) (withI (addrPtr i k) m) ≡ ldM m (addrPtr i k) w
  vld-addr i k (mem s al) {w} h =
    cong (λ L → mem L al)
      (trans (cong (λ G → exec-load-at-resolved 0 Output G s′) (gate-ns ns-heap al 0))
        (trans (ld-res 0 Output (just (AtDynamic (cellLoc i k))) s′)
          (cong (λ x → exec-load-with-value Output x s′) h)))
    where
      s′ = record s { regs = writeReg (LocState.regs s) Input1 (addrPtr i k) }

  ld-addr-step : ∀ frm bl c st d p i k (e : Env) m {w} → e p ≡ just (addrPtr i k)
               → LocState.heapMem (Mem.loc m) (cellLoc i k) ≡ just w → LocState.halted (Mem.loc m) ≡ false
               → stepS P (vstate frm bl (vld d p 0 ⨾ c) e m st) ≡ vstate frm bl c (set e d w) (ldM m (addrPtr i k) w) st
  ld-addr-step frm bl c st d p i k e m {w} ep hp h =
    trans (step-run refl h)
      (cong (λ r → vstate frm bl c (proj₁ r) (proj₂ r) st)
        (trans (cong (maybe′ (λ x → named d e (run (load-at 0) (withI x m))) (e , faultM m)) ep)
               (cong (named d e) (vld-addr i k m hp))))

  -- ★ a store through an address: the word there written
  vst-addr : ∀ i k m y → ExecFinal.in-block? {FS} (ExecFinal.live-size {FS} (Mem.alloc m)) (AtDynamic (cellLoc i k)) ≡ true
           → run (store-at 0) (withO y (withI (addrPtr i k) m)) ≡ stM m (addrPtr i k) y (cellLoc i k)
  vst-addr i k (mem s al) y ib =
    cong (λ L → mem L al)
      (trans (cong (λ G → ExecFinal.exec-store-at-resolved {FS} (ExecFinal.live-size {FS} al) 0 G y s′) (gate-ns ns-heap al 0))
             (trans (cong (λ b → ExecFinal.exec-store-in-block {FS} b (AtDynamic (cellLoc i k)) y s′) ib)
                    (writeLoc-dyn s′ (cellLoc i k) y)))
    where
      s′ = record s { regs = writeReg (writeReg (LocState.regs s) Input1 (addrPtr i k)) Output y }

  st-addr-step : ∀ frm bl c st p s i k (e : Env) m {y} → e p ≡ just (addrPtr i k) → e s ≡ just y
               → ExecFinal.in-block? {FS} (ExecFinal.live-size {FS} (Mem.alloc m)) (AtDynamic (cellLoc i k)) ≡ true
               → LocState.halted (Mem.loc m) ≡ false
               → stepS P (vstate frm bl (vst p 0 s ⨾ c) e m st) ≡ vstate frm bl c e (stM m (addrPtr i k) y (cellLoc i k)) st
  st-addr-step frm bl c st p s i k e m {y} ep es ib h =
    trans (step-run refl h)
      (cong (λ r → vstate frm bl c (proj₁ r) (proj₂ r) st)
        (trans (cong (maybe′ (λ x′ → maybe′ (λ y′ → e , run (store-at 0) (withO y′ (withI x′ m))) (e , faultM m) (e s)) (e , faultM m)) ep)
          (trans (cong (maybe′ (λ y′ → e , run (store-at 0) (withO y′ (withI (addrPtr i k) m))) (e , faultM m)) es)
                 (cong (e ,_) (vst-addr i k m y ib)))))
