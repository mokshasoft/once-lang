-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.CopyHoles — plan 0.159, the other tree walks, map B34: a copy's waits' writes
-- (`CopyWaits.CW.Wait.wrQ`): the walked children in the copy's fields (`ka-wrQ`), every other word kept (`wrQ-missL`,
-- `wrQ-missR`). The holes it pushes, read against its children: `HoleFill` (the prune's too).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≡ᵇ_)
import Data.Nat
import Data.Nat.Properties
import Data.Bool.Base
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.List using (List; []; _∷_; _++_; length; map)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
import Data.List.Relation.Unary.AllPairs
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe.Base using (Maybe; just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; module MemOps)
open import Once.CCC.Codegen.AllocExpandRen using (ref-of)
open import Once.Memory.HeapAddress using (HeapLocation; module HeapLocation)
open import Data.List.Membership.Propositional using (_∈_)

module Once.LinCore.VCode.Arm.TreeWrite.CopyHoles (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (LF)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mmu; minl; minr; serial)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; VCode; module Machine)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Arm.TreeWalk.Pushes
import Once.LinCore.VCode.Arm.TreeWrite.CopyWaits
import Once.LinCore.VCode.Arm.TreeWrite.HoleWaits
import Once.LinCore.VCode.Arm.TreeWrite.HoleFill
import Data.Empty

module CH {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) {G : LF} where
  open Rel {FS} U wordOf using (W; cellLoc)
  open MemOps {FS} using (writeHeapMem)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (Susp)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (wh-hit; wh-miss)
  open Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (T; treeW; pushK; KidsAt; ka[]; ka∷)
  open Once.LinCore.VCode.Arm.TreeWrite.HoleWaits.HW fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (Heap; Pend)
  open Once.LinCore.VCode.Arm.TreeWrite.CopyWaits.CW fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (module Wait)
  open Once.LinCore.VCode.Arm.TreeWrite.HoleFill fmt ans bw using (off-inj)
  open Lowering U ncty using (cellOff)

  module H (frm : ℕ) (bl : List (VBlock ℕ)) (st : List Susp) (x m t wC : ℕ) (K : VCode ℕ) (sr : ℕ → ℕ) (c : Id) where
    open Wait frm bl st x m t wC K sr using (wrQ)

    private
      loc≢ : ∀ {a b} → ¬ a ≡ b → ¬ cellLoc c (cellOff wC a) ≡ cellLoc c (cellOff wC b)
      loc≢ {a} {b} ne e = ne (off-inj {U} {ncty} wC a b (cong HeapLocation.heap-offset e))

      notin : ∀ {q : ℕ} {qs} → Unique (q ∷ qs) → ¬ q ∈ qs
      notin (px Data.List.Relation.Unary.AllPairs.∷ _) m = Data.List.Relation.Unary.All.lookup px m refl

      utl : ∀ {q : ℕ} {qs} → Unique (q ∷ qs) → Unique qs
      utl (_ Data.List.Relation.Unary.AllPairs.∷ u) = u

      ne-of : ∀ {q q′ : ℕ} {qs} → Unique (q ∷ qs) → q′ ∈ qs → ¬ q ≡ q′
      ne-of u m e = notin u (subst (_∈ _) (sym e) m)

    -- the waits' writes miss every other word
    wrQ-missL : ∀ θ qs ks (h : Heap) l → (∀ {q} → q ∈ qs → ¬ cellLoc c (cellOff wC q) ≡ l) → wrQ c θ qs ks h l ≡ h l
    wrQ-missL θ []       ks             h l d = refl
    wrQ-missL θ (q ∷ qs) []             h l d = refl
    wrQ-missL θ (q ∷ qs) ((v , n) ∷ ks) h l d =
      trans (wrQ-missL θ qs ks _ l (λ qm → d (there qm))) (wh-miss h (cellLoc c (cellOff wC q)) (treeW θ v) l (d (here refl)))

    wrQ-missR : ∀ θ qs ks (h : Heap) l → ¬ ref-of {FS} l ≡ serial c → wrQ c θ qs ks h l ≡ h l
    wrQ-missR θ qs ks h l ne = wrQ-missL θ qs ks h l (λ _ e → ne (cong (ref-of {FS}) (sym e)))

    -- ★ the waits' writes: the walked children in the copy's fields
    ka-wrQ : ∀ θ qs ks (h : Heap) → Unique qs → length qs ≡ length ks → KidsAt (wrQ c θ qs ks h) c θ wC qs ks
    ka-wrQ θ []       []             h u l = ka[]
    ka-wrQ θ (q ∷ qs) ((v , n) ∷ ks) h u l =
      ka∷ (trans (wrQ-missL θ qs ks _ (cellLoc c (cellOff wC q)) (λ qm e → loc≢ (ne-of u qm) (sym e))) (wh-hit h (cellLoc c (cellOff wC q)) (treeW θ v)))
          (ka-wrQ θ qs ks _ (utl u) (Data.Nat.Properties.suc-injective l))
