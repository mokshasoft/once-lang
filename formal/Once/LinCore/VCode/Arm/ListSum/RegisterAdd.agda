-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.ListSum.RegisterAdd (was `VApexRSig`, T4b) — plan 0.159 R2b: ★ THE ARM'S ADD IS INLINE on a
-- two-address (x86) or three-address (riscv) arch. `VCode.Apex.OwedInstance.Rx.rx2`'s
-- `rsig` (the frame semantics computes a recognised add on registers,
-- `fs-rsig ≡ true`) holds of every arch whose `fs-rsig` is its chain's
-- `inline?`: an add of the pair's two words (`CoreOpt.IsAdd.isAdd-inv`: either
-- order) is a chain of one `add`, whatever the immediate bound.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Bool.Base using (true)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; trans)
open import Once.Spec.Numerics using (TargetNum)
open import Once.SigOp.Info using (SigOpInfo; SigOpSem; mk-info')
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.Arith.Machine.TwoAddr using (TwoAddrArch; module TwoAddr)
open import Once.Arith.Machine.ThreeAddr using (ThreeAddrArch; module ThreeAddr)

module Once.LinCore.VCode.Arm.ListSum.RegisterAdd (fmt : TargetNum) where

open import Once.LinCore.Core.Syntax fmt using (Sig; sig)
open import Once.LinCore.CoreOpt.Rewrite fmt using (isAdd)
open import Once.LinCore.CoreOpt.IsAdd fmt using (IsAdd; add-01; add-10; isAdd-inv)

private
  two-e : ∀ (A : TwoAddrArch) {X Y} (e : SigOpSem X Y) → IsAdd e → ∀ n bA cB → TwoAddr.inline? A (mk-info' n e bA cB) ≡ true
  two-e A _ add-01 n bA cB = refl
  two-e A _ add-10 n bA cB = refl

  three-e : ∀ (A : ThreeAddrArch) {X Y} (e : SigOpSem X Y) → IsAdd e → ∀ n bA cB → ThreeAddr.inline? A (mk-info' n e bA cB) ≡ true
  three-e A _ add-01 n bA cB = refl
  three-e A _ add-10 n bA cB = refl

-- ★ a recognised add is inline on a two-address arch
two-add : ∀ (A : TwoAddrArch) (s : Sig) → isAdd s ≡ true → TwoAddr.inline? A (Sig.info s) ≡ true
two-add A (sig (mk-info' n e bA cB)) h = two-e A e (isAdd-inv e h) n bA cB

-- ★ and on a three-address arch
three-add : ∀ (A : ThreeAddrArch) (s : Sig) → isAdd s ≡ true → ThreeAddr.inline? A (Sig.info s) ≡ true
three-add A (sig (mk-info' n e bA cB)) h = three-e A e (isAdd-inv e h) n bA cB

-- ★★ `Rx.rx2`'s `rsig`, for a frame semantics whose register SigOps are a two-address arch's chains
rsig-two : ∀ (FS : FrameSemantics) (A : TwoAddrArch)
         → (∀ {X Y} (si : SigOpInfo X Y) → FrameSemantics.fs-rsig FS si ≡ TwoAddr.inline? A si)
         → ∀ (s : Sig) → isAdd s ≡ true → FrameSemantics.fs-rsig FS (Sig.info s) ≡ true
rsig-two FS A eq s h = trans (eq (Sig.info s)) (two-add A s h)

-- ★★ … or a three-address arch's
rsig-three : ∀ (FS : FrameSemantics) (A : ThreeAddrArch)
           → (∀ {X Y} (si : SigOpInfo X Y) → FrameSemantics.fs-rsig FS si ≡ ThreeAddr.inline? A si)
           → ∀ (s : Sig) → isAdd s ≡ true → FrameSemantics.fs-rsig FS (Sig.info s) ≡ true
rsig-three FS A eq s h = trans (eq (Sig.info s)) (three-add A s h)
