-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.PruneWay — plan 0.159, the other tree walks, lent prune L3: ★ A PRUNE'S TEST, ON
-- TO ITS SIDE'S BLOCK. The test's run (`PruneTest.PT.Test.test-run`) at its branch `way b g lk lc` (`Lowering`'s:
-- the kept block `lk`, the cut block `lc`, either way round as `b`): on to the kept block where the test's side is `b`
-- (`not (sd xor b)`), else to the cut block. Each prune's loop and root test is one (`way-run`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _+_; _<_; _≤_)
import Data.Nat
open import Data.Bool.Base using (Bool; true; false; if_then_else_; not; _xor_)
open import Data.List using (List; []; _∷_)
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState)

module Once.LinCore.VCode.Arm.TreeWrite.PruneWay (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Data.List.Membership.Propositional using (_∈_)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Values fmt bw using (Id)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (own)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; vblock; VCode; VIns; module Step; module Machine)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Syms; σS)
open import Once.LinCore.VCode.Arm.TreeWrite.PruneSplit fmt ans bw using (AtTag; tag-inl; tag-inr)
open import Once.LinCore.VCode.Arm.TreeWrite.PruneTest fmt ans bw using (sl; sr)
import Once.LinCore.VCode.Arm.TreeWrite.PruneTest
import Once.LinCore.VCode.Arm.TreeWalk.TermRun
import Once.LinCore.VCode.Arm.Recursion.Expr
import Once.LinCore.VCode.Machine.LoadCell

-- the branch's labels, `inl` first
lab₀ lab₁ : Bool → ℕ → ℕ → ℕ
lab₀ true  lk lc = lc
lab₀ false lk lc = lk
lab₁ true  lk lc = lk
lab₁ false lk lc = lc

module WY {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ))
          (lok : Once.LinCore.VCode.Machine.LoadCell.L.LitOK fmt ans bw {FS} U ncty wordOf ldConst fr P)
          (oV : Once.LinCore.VCode.Arm.Recursion.Expr.EX.OpC fmt ans bw {FS} U ncty wordOf ldConst fr P)
          (frm : ℕ) (bl : List (VBlock ℕ)) (st : List (Machine.Susp {FS} {ℕ} Data.Nat._≟_ ldConst fr)) (xN fl wC n : ℕ) (ks : List ℕ)
          (i : Id) (H : ℕ → Rel.W {FS} U wordOf) (xlt : xN < fl) where
  open Rel {FS} U wordOf using (W; cellPtr)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (blockAt)
  open Lowering U ncty using (readsF; envF; svCE)
  open Once.LinCore.VCode.Arm.TreeWalk.TermRun.TM fmt ans bw {FS} U ncty wordOf ldConst fr P using (OwnF)
  open Once.LinCore.VCode.Arm.Recursion.Expr.EX fmt ans bw {FS} U ncty wordOf ldConst fr P using (plainE)
  module TS = Once.LinCore.VCode.Arm.TreeWrite.PruneTest.PT.Test fmt ans bw {FS} U ncty wordOf ldConst fr P
                lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) frm bl st xN fl wC n ks i H xlt
  open TS using (TOut; HeapO; test-run)

  -- ★ the test, on to the kept block where its side is `b`'s, else to the cut block
  way-run : ∀ (ss : Syms) (sym-ok : ∀ {k b h} → (k , (b , h)) ∈ ss → OwnF ks n k → H k ≡ wordOf {b} h)
          → ∀ tst (b : Bool) {sd} → AtTag (σS ss) tst sd → own ks n tst ≡ true → plainE tst ≡ true
          → ∀ c {ts g c′} → svCE tst (envF fl) c ≡ just (ts , g ∷ [] , c′) → fl + n ≤ c
          → ∀ lk lc {Bk Bc} → blockAt bl lk ≡ just (vblock [] Bk) → blockAt bl lc ≡ just (vblock [] Bc)
          → ∀ (e₀ : Env) m → e₀ xN ≡ just (cellPtr i) → HeapO m → LocState.halted (Mem.loc m) ≡ false
          → TOut (readsF tst []) ts g (lab₀ b lk lc) (lab₁ b lk lc) (if not (sd xor b) then Bk else Bc) e₀ m c c′
  way-run ss so tst true  (tag-inr mt) ow pl c tE fl′ lk lc bk bc e₀ m ex hO hm = test-run ss so tst mt sr ow pl c tE fl′ lc lk (sym bc) (sym bk) e₀ m ex hO hm
  way-run ss so tst true  (tag-inl mt) ow pl c tE fl′ lk lc bk bc e₀ m ex hO hm = test-run ss so tst mt sl ow pl c tE fl′ lc lk (sym bc) (sym bk) e₀ m ex hO hm
  way-run ss so tst false (tag-inr mt) ow pl c tE fl′ lk lc bk bc e₀ m ex hO hm = test-run ss so tst mt sr ow pl c tE fl′ lk lc (sym bk) (sym bc) e₀ m ex hO hm
  way-run ss so tst false (tag-inl mt) ow pl c tE fl′ lk lc bk bc e₀ m ex hO hm = test-run ss so tst mt sl ow pl c tE fl′ lk lc (sym bk) (sym bc) e₀ m ex hO hm
