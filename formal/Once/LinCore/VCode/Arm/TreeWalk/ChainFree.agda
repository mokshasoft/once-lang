-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWalk.ChainFree — plan 0.159, the other tree walks W7: ★ THE OWNED WALK'S FREES, AS ITS
-- CALL STATES THEM. The walk meets a tree's cells in its own order (`LoopOwn.Out.Wv`, a reordering of the pre-order
-- `TC.tids`, which `Visited.TCs.cs` is: `cs-tids`); the cells as the free takes them, in that order (`cells-↭`); the
-- free's `Freed` read back over the walk's writes into the cells' links, in the call's order (`freed-walk`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ)
import Data.Nat
open import Data.List using (List; []; _∷_; _++_; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; ↭-sym; ↭-trans; ↭-reflexive)
import Data.List.Properties
import Data.List.Relation.Unary.All
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Once.Memory.HeapAddress using (heap-loc; mkHeapRef)
import Data.List.Relation.Binary.Permutation.Propositional.Properties
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary using (¬_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState; AllocState; module AllocState)
open import Once.CCC.Codegen.AllocExpandRen using (ref-of)

module Once.LinCore.VCode.Arm.TreeWalk.ChainFree (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (LF; LF∙; μt; Kone; _⊕f_)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mmu; minl; minr; mpair)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module Step)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat; f-id; f-one; f-b; f-pair)
open import Once.LinCore.VCode.Arm.Recursion.Cells fmt ans bw using (module TC)
open import Once.LinCore.VCode.Arm.TreeWalk.Visited fmt ans bw using (module TCs; uniq-↭)
import Once.LinCore.VCode.Arm.Monoid.Loop

private
  module PP′ = Data.List.Relation.Binary.Permutation.Propositional.Properties using (All-resp-↭; map⁺; ∈-resp-↭)

module CF {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; module Mem)
  open VRelW {FS} U wordOf using (place)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (Freed; module Freed; Cells; module Cells; serials)

  -- (the cells' blocks)
  ser-map : ∀ (θ : Id → ℕ) xs → serials (map (place θ) xs) ≡ map θ xs
  ser-map θ []       = refl
  ser-map θ (x ∷ xs) = cong (θ x ∷_) (ser-map θ xs)

  -- ★ the walk's cells, the tree's
  module _ {G : LF} (fG : Flat G) where
    open TCs fG using (cs; csL)
    open TC {FS} U ncty wordOf ldConst fr P fG using (tids; tidsL)

    cs-tids : ∀ v → cs v ≡ tids v
    csL-tidsL : ∀ {H} (fH : Flat H) v → csL fH v ≡ tidsL fH v
    cs-tids (mmu i (minl _)) = refl
    cs-tids (mmu i (minr pv)) = cong (i ∷_) (csL-tidsL fG pv)
    csL-tidsL f-id v = cs-tids v
    csL-tidsL f-one v = refl
    csL-tidsL f-b v = refl
    csL-tidsL (f-pair fa fb) (mpair u w) = cong₂ _++_ (csL-tidsL fa u) (csL-tidsL fb w)

  -- ★ the cells, in another order
  cells-↭ : ∀ {k al is js} → Cells k al is → serials is ↭ serials js → Cells k al js
  cells-↭ C p = record
    { c-live = PP′.All-resp-↭ p (Cells.c-live C) ; c-pos = Cells.c-pos C ; c-uniq = uniq-↭ (Cells.c-uniq C) p
    ; c-below = PP′.All-resp-↭ p (Cells.c-below C) }

  -- ★★ the free's frees, from before the walk: the walk wrote only into the cells, kept the allocator and the log
  freed-walk : ∀ {m₀ m₁ m is js} → Freed m₁ m js → serials js ↭ serials is
             → (∀ hl → All (λ b → ¬ ref-of {FS} hl ≡ b) (serials is) → LocState.heapMem (Mem.loc m₁) hl ≡ LocState.heapMem (Mem.loc m₀) hl)
             → Mem.alloc m₁ ≡ Mem.alloc m₀ → LocState.ev-log (Mem.loc m₁) ≡ LocState.ev-log (Mem.loc m₀) → Freed m₀ m is
  freed-walk FD p hw ae le = record
    { f-miss = λ hl nis → trans (Freed.f-miss FD hl (PP′.All-resp-↭ (↭-sym p) nis)) (hw hl nis)
    ; f-hit = λ hl mi → Freed.f-hit FD hl (PP′.∈-resp-↭ (↭-sym p) mi)
    ; f-M = Freed.f-M FD
    ; f-al = trans (Freed.f-al FD) (cong (λ a → record a { freed = Freed.f-M FD }) ae)
    ; f-M-miss = λ x nis → trans (Freed.f-M-miss FD x (PP′.All-resp-↭ (↭-sym p) nis)) (cong (λ a → AllocState.freed a x) ae)
    ; f-hlt = Freed.f-hlt FD
    ; f-log = trans (Freed.f-log FD) le }

  -- ★ the walk's cells, read back as the tree's: in its order (`perm-w`), their blocks apart (`uniq-w`), off them (`off-w`)
  module Walked {G : LF} (fG : Flat G) (θ : Id → ℕ) where
    open TCs fG using (cs)
    open TC {FS} U ncty wordOf ldConst fr P fG using (tids)

    perm-w : ∀ v (Wv : List Id) → Wv ↭ cs v → Wv ++ [] ↭ tids v
    perm-w v Wv p = ↭-trans (↭-reflexive (Data.List.Properties.++-identityʳ Wv)) (↭-trans p (↭-reflexive (cs-tids fG v)))

    uniq-w : ∀ v → Unique (serials (map (place θ) (tids v))) → Unique (map θ (cs v ++ []))
    uniq-w v u = subst Unique (trans (ser-map θ (tids v)) (cong (map θ) (trans (sym (cs-tids fG v)) (sym (Data.List.Properties.++-identityʳ (cs v)))))) u

    off-w : ∀ v (Wv : List Id) → Wv ↭ cs v → ∀ hl → All (λ b → ¬ ref-of {FS} hl ≡ b) (serials (map (place θ) (tids v)))
          → All (λ b → ¬ hl ≡ heap-loc (mkHeapRef b) 0) (map θ (Wv ++ []))
    off-w v Wv p hl a =
      Data.List.Relation.Unary.All.map (λ n q → n (cong (ref-of {FS}) q))
        (PP′.All-resp-↭ (PP′.map⁺ θ (↭-sym (perm-w v Wv p))) (subst (All (λ b → ¬ ref-of {FS} hl ≡ b)) (ser-map θ (tids v)) a))
