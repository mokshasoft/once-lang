-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Recursion.Seg — plan 0.159 arm 2 B (R4c, assembly A3): ★ A SEGMENT OF A BODY'S RUN, from
-- one state to another: its steps, every step a residue's (`Tr`), the cells it frees (`Freed`), the caller's frames
-- kept (`SK`). Segments compose (`seg-trans`): a body's run is its blocks' segments end to end. The states meet as
-- variables, never compared by reduction (D700).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; _+_)
open import Data.List.Base using (List; []; _++_)
open import Data.Product.Base using (_,_)
open import Data.List.Membership.Propositional using (_∈_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore

module Once.LinCore.VCode.Arm.Recursion.Seg (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Values fmt bw using (Id)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module Machine; module Step)
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Trace.Residue
import Once.LinCore.VCode.Arm.Recursion.NodeRun
import Once.LinCore.VCode.Arm.Recursion.BodyBase
import Data.Nat

module SG {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (Pv : List (VFun ℕ)) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; module Mem)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; stepsS)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (Freed; module Freed)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr Pv using (Tr; tr-+; steps-+)
  open Once.LinCore.VCode.Arm.Recursion.NodeRun.NR fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (SK; cur; sk-trans)
  open Once.LinCore.VCode.Arm.Recursion.BodyBase.BB fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (freed-trans)

  record Seg (σ₀ σ₁ : VState) (m₀ m₁ : Mem) (fs : List Id) : Set where
    field
      N   : ℕ
      run : stepsS Pv N σ₀ ≡ σ₁
      tr  : Tr N σ₀
      fd  : Freed m₀ m₁ fs
      sk  : SK (cur m₀) m₀ m₁

  -- the frees keep the frame
  cur-freed : ∀ {m₀ m₁ fs} → Freed m₀ m₁ fs → cur m₁ ≡ cur m₀
  cur-freed F = cong AllocState.current-frame (Freed.f-al F)

  -- ★ end to end
  seg-trans : ∀ {σ₀ σ₁ σ₂ m₀ m₁ m₂ is js} → Seg σ₀ σ₁ m₀ m₁ is → Seg σ₁ σ₂ m₁ m₂ js → Seg σ₀ σ₂ m₀ m₂ (is ++ js)
  seg-trans {σ₀} {σ₁} {σ₂} {m₀} {m₁} {m₂} A B = record
    { N   = Seg.N A + Seg.N B
    ; run = trans (steps-+ (Seg.N A) (Seg.N B) σ₀) (trans (cong (stepsS Pv (Seg.N B)) (Seg.run A)) (Seg.run B))
    ; tr  = tr-+ {Seg.N A} {Seg.N B} {σ₀} (Seg.tr A) (subst (Tr (Seg.N B)) (sym (Seg.run A)) (Seg.tr B))
    ; fd  = freed-trans (Seg.fd A) (Seg.fd B)
    ; sk  = sk-trans {cur m₀} {m₀} {m₁} {m₂} (Seg.sk A) (subst (λ c → SK c m₁ m₂) (cur-freed (Seg.fd A)) (Seg.sk B)) }
