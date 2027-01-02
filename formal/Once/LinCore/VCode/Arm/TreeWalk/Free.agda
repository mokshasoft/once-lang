-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWalk.Free — plan 0.159, the other tree walks W6: ★ THE OWNED WALK'S CHAIN FREED. The
-- owned walk links each node it meets to the one before (`Lowering.linkK`), so at its end the nodes are a link chain
-- (`AllocExpandChain.Lnk`) from the last met (`l`) to the root (`r`); `vfreec l r wC` frees them all
-- (`Monoid.Loop.chain-run`): `freeLnk`, as `Monoid.Loop.freeRun` for a list's segment.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ)
import Data.Nat
open import Data.List using (List; []; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Bool.Base using (false)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore

module Once.LinCore.VCode.Arm.TreeWalk.Free (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Data.List.Membership.Propositional using (_∈_)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Values fmt bw using (Id; serial)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; VCode; vfreec; _⨾_; module Step; module Machine)
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.CCC.Codegen.ChainFreeOk
import Once.CCC.Codegen.AllocExpandChain

module FR {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; cellPtr)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; mem; module Mem; run; withI; withO)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepS; Susp)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (freec-step; chain-run; Freed; Cells; module Cells; serials)
  open Once.CCC.Codegen.AllocExpandChain {FS} using (Lnk)

  -- ★★ the chain from `l`'s cell to the root's freed, its cells the walk's
  freeLnk : ∀ frm bl st (wC f l : ℕ) (k : VCode ℕ) (e : Env) m (b : Id) is (t : Id) → e f ≡ just (cellPtr b) → e l ≡ just (cellPtr t)
          → Lnk (LocState.heapMem (Mem.loc m)) (serial b) (serials is) (serial t) → Cells wC (Mem.alloc m) (b ∷ is)
          → LocState.halted (Mem.loc m) ≡ false
          → Σ Mem λ m′ → (stepS P (vstate frm bl (vfreec f l wC ⨾ k) e m st) ≡ vstate frm bl k e m′ st) × Freed m m′ (b ∷ is)
            × (∀ g j → LocState.stackMem (Mem.loc m′) g j ≡ LocState.stackMem (Mem.loc m) g j)
  freeLnk frm bl st wC f l k e m b is t ef el lk C hm =
    m₁
    , trans (freec-step frm bl k st f l wC e m ef el hm) (cong (λ q → vstate frm bl k e q st) cr)
    , record { f-miss = λ hl nes → freeAll-miss (serial b ∷ serials is) s′ (Mem.alloc m) hl nes
             ; f-hit = λ hl m′ → freeAll-hit (serial b ∷ serials is) s′ (Mem.alloc m) hl m′
             ; f-M = proj₁ AL ; f-al = proj₂ AL
             ; f-M-miss = λ x nes → trans (sym (cong (λ a → AllocState.freed a x) (proj₂ AL))) (freeAll-mark-miss (serial b ∷ serials is) s′ (Mem.alloc m) x nes)
             ; f-hlt = trans (cong LocState.halted (proj₂ HL)) hm
             ; f-log = cong LocState.ev-log (proj₂ HL) }
    , (λ g j → cong (λ s → LocState.stackMem s g j) (proj₂ HL))
    where
      open Once.CCC.Codegen.ChainFreeOk {FS} using (freeAll; freeAll-loc; freeAll-al; freeAll-miss; freeAll-hit; freeAll-mark-miss)
      s′ = Mem.loc (withI (cellPtr t) (withO (cellPtr b) m))
      FA = freeAll (serial b ∷ serials is) s′ (Mem.alloc m)
      m₁ = mem (proj₁ FA) (proj₂ FA)
      cr : run (instr-free-chain wC Output Input1) (withI (cellPtr t) (withO (cellPtr b) m)) ≡ m₁
      cr = chain-run wC m (serial b) (serials is) (serial t) lk (Cells.c-live C) (Cells.c-pos C) (Cells.c-uniq C) (Cells.c-below C)
      HL = freeAll-loc (serial b ∷ serials is) s′ (Mem.alloc m)
      AL = freeAll-al (serial b ∷ serials is) s′ (Mem.alloc m)
