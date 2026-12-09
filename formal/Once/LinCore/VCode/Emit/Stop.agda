-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.Stop (was `EmitStop`, T4b) — plan 0.159 R4 (e) (D551): ★ NO NAME HOLDS A
-- STACK POINTER, AND A FAULT ENDS BOTH MACHINES ALIKE.
--
-- A load, store or address through a name's word reaches the memory the
-- word points at. The VCode machine and the flat one agree on the heap
-- (`VCode.Emit.Lit.Pub`), not on the stack (the emission's own): so the step is
-- the same on both only if the word is no stack pointer (`NS`, R4's
-- component (e)) — then the frame gate passes a heap location as it is, or
-- faults on a non-pointer, the same on both (`gate-ns`), and the load reads
-- the same word or faults (`ld-res`, `heap-same`).
--
-- `Stop m fs`: both machines halted, with equal observables — where every
-- fault ends (the halted disjunct of R4's relation).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ)
import Data.Nat
open import Data.Bool using (true; false; if_then_else_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Locations using (ValueLocation; AtDynamic)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.Type using (FitsInReg)
open import Once.LinCore.Core.FlatTypes using (Lit)
open import Once.Memory.HeapAddress using (offsetHL)

module Once.LinCore.VCode.Emit.Stop (fmt : TargetNum) {FS : FrameSemantics} where

open import Once.LinCore.VCode.Syntax fmt using (module Step)
open import Once.LinCore.VCode.Emit.Lit fmt {FS} using (Pub)
open FlatMachine {FS} using (FlatState; module FlatState; gate-ok)
open AbstractExec {FS} using (exec-abstract)
open FlatState using (floc; falloc; fpc)
open MemOps {FS} using (readLoc)
open ExecFinal {FS} using (exec-load-with-value; exec-load-at-resolved; frame-gate)

-- ★ a word that is no stack pointer
data NS : StoredValue FS → Set where
  ns-lit  : ∀ {A} {p : FitsInReg A} {v} → NS (SV-Lit p v)
  ns-tag  : ∀ {n} → NS (SV-Tag n)
  ns-code : ∀ {ℓ} → NS (SV-Code ℓ)
  ns-heap : ∀ {hl} → NS (SV-Ptr (AtDynamic hl))

-- the heap location such a word points at
heapOf : StoredValue FS → Maybe (ValueLocation FS)
heapOf (SV-Ptr (AtDynamic hl)) = just (AtDynamic hl)
{-# CATCHALL #-}
heapOf _                       = nothing

-- ★ the frame gate passes it as it is, on any allocator
gate-ns : ∀ {x} → NS x → ∀ al j → frame-gate al j (sv-as-loc x) ≡ heapOf x
gate-ns ns-lit  al j = refl
gate-ns ns-tag  al j = refl
gate-ns ns-code al j = refl
gate-ns ns-heap al j = refl

-- what a resolved load reads: the word at the offset, or nothing (a fault)
ldOut : ℕ → Maybe (ValueLocation FS) → LocState FS → Maybe (StoredValue FS)
ldOut j (just loc) s = readLoc s (offsetLoc loc j)
ldOut j nothing    s = nothing

ld-res : ∀ j dst G s → exec-load-at-resolved j dst G s ≡ exec-load-with-value dst (ldOut j G s) s
ld-res j dst (just loc) s = refl
ld-res j dst nothing    s = refl

-- ★ through such a word, states agreeing on the heap read alike
heap-same : ∀ {x} → NS x → ∀ j s₁ s₂ → (∀ l → Pub l → readLoc s₁ l ≡ readLoc s₂ l) → ldOut j (heapOf x) s₁ ≡ ldOut j (heapOf x) s₂
heap-same ns-lit  j s₁ s₂ a = refl
heap-same ns-tag  j s₁ s₂ a = refl
heap-same ns-code j s₁ s₂ a = refl
heap-same (ns-heap {hl}) j s₁ s₂ a = a (AtDynamic (offsetHL hl j)) tt

------------------------------------------------------------------------
-- ★ D556: NO HEAP WORD IS A STACK POINTER EITHER (R4 (e), the heap's half)
------------------------------------------------------------------------

HeapNS : LocState FS → Set
HeapNS s = ∀ hl w → LocState.heapMem s hl ≡ just w → NS w

-- through such a word, a load that reads reads a heap word
ld-ns : ∀ {x} → NS x → ∀ j s → HeapNS s → ∀ w → ldOut j (heapOf x) s ≡ just w → NS w
ld-ns ns-lit  j s H w ()
ld-ns ns-tag  j s H w ()
ld-ns ns-code j s H w ()
ld-ns (ns-heap {hl}) j s H w e = H (offsetHL hl j) w e

-- a load into a register writes no heap
lw-hns : ∀ dst mv s → HeapNS s → HeapNS (exec-load-with-value dst mv s)
lw-hns dst (just v) s H = H
lw-hns dst nothing  s H = H

-- a load into Output that runs holds the word it read
lw-ns : ∀ mv s → (∀ w → mv ≡ just w → NS w) → LocState.halted (exec-load-with-value Output mv s) ≡ false
      → NS (readReg (LocState.regs (exec-load-with-value Output mv s)) Output)
lw-ns (just v) s k h = k v refl
lw-ns nothing  s k ()

module Words (ldConst : ∀ {b} → Lit b → AbstractInstr) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; mem; module Mem; run; faultM; outOf)

  -- the VCode machine runs an instruction: its gate passes, or it faults
  run-by : ∀ i (P : Mem → Set) s al → P (mem (proj₁ (exec-abstract i s al)) (proj₂ (exec-abstract i s al))) → P (faultM (mem s al))
         → P (run i (mem s al))
  run-by i P s al p q = go (gate-ok i s al)
    where
      go : ∀ b → P (if b then mem (proj₁ (exec-abstract i s al)) (proj₂ (exec-abstract i s al)) else faultM (mem s al))
      go true  = p
      go false = q

  -- running, its Output holds no stack pointer
  OutNS : Mem → Set
  OutNS m = LocState.halted (Mem.loc m) ≡ false → NS (outOf m)

  run-ns : ∀ i s al → OutNS (mem (proj₁ (exec-abstract i s al)) (proj₂ (exec-abstract i s al))) → OutNS (run i (mem s al))
  run-ns i s al n = run-by i OutNS s al n (λ ())

  run-hns : ∀ i s al → HeapNS s → (HeapNS s → HeapNS (proj₁ (exec-abstract i s al))) → HeapNS (Mem.loc (run i (mem s al)))
  run-hns i s al H f = run-by i (λ m′ → HeapNS (Mem.loc m′)) s al (f H) H

------------------------------------------------------------------------
-- ★ BOTH HALTED, ALIKE
------------------------------------------------------------------------

module Stopped (ldConst : ∀ {b} → Lit b → AbstractInstr) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; module Mem)

  record Stop (m : Mem) (fs : FlatState) : Set where
    field
      v-halted : LocState.halted (Mem.loc m) ≡ true
      f-halted : LocState.halted (floc fs) ≡ true
      end-eq   : ending (Mem.loc m) ≡ ending (floc fs)
      log-eq   : LocState.ev-log (Mem.loc m) ≡ LocState.ev-log (floc fs)
