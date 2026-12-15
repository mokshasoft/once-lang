-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Monoid.RegisterOp (was `ListSum.RegisterAdd`, `VApexRSig`; T3b S4) — plan 0.159 R2b: ★ A TABLE ENTRY'S OP IS INLINE on a
-- two-address (x86) or three-address (riscv) arch. `VCode.Apex.OwedInstance.Rx.rx2`'s
-- `rsig` (the frame semantics computes an entry's op on registers,
-- `fs-rsig ≡ true`) holds of every arch whose `fs-rsig` is its chain's
-- `inline?`: an add of the pair's two words (`CoreOpt.IsAdd.isAdd-inv`: either
-- order) is a chain of one `add`, whatever the immediate bound.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Bool.Base using (Bool; true; _∨_)
open import Data.Maybe.Base using (Maybe)
open import Data.Nat.Base using (ℕ)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; trans; cong)
open import Once.Spec.Numerics using (TargetNum)
open import Once.LinCore.CoreOpt.Recognise.Entry using (Entry; plus)
open import Once.SigOp.Info using (SigOpInfo; SigOpSem; mk-info')
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.Arith.Machine.TwoAddr using (TwoAddrArch; module TwoAddr)
open import Once.Arith.Machine.ThreeAddr using (ThreeAddrArch; module ThreeAddr)

module Once.LinCore.VCode.Arm.Monoid.RegisterOp (fmt : TargetNum) where

open import Once.LinCore.Core.Syntax fmt using (Sig; sig)
open import Once.LinCore.CoreOpt.Recognise.Table fmt using (isOp; isOp-inv)
open import Once.LinCore.CoreOpt.IsAdd fmt using (IsAdd; add-01; add-10)

private
  two-e : ∀ (A : TwoAddrArch) {X Y} (e : SigOpSem X Y) → IsAdd e → ∀ n bA cB → TwoAddr.inline? A (mk-info' n e bA cB) ≡ true
  two-e A _ add-01 n bA cB = refl
  two-e A _ add-10 n bA cB = refl

  three-e : ∀ (A : ThreeAddrArch) {X Y} (e : SigOpSem X Y) → IsAdd e → ∀ n bA cB → ThreeAddr.inline? A (mk-info' n e bA cB) ≡ true
  three-e A _ add-01 n bA cB = refl
  three-e A _ add-10 n bA cB = refl

-- ★ an entry's op is inline on a two-address arch
two-op : ∀ (A : TwoAddrArch) o (s : Sig) → isOp o s ≡ true → TwoAddr.inline? A (Sig.info s) ≡ true
two-op A plus (sig (mk-info' n e bA cB)) h = two-e A e (isOp-inv plus (sig (mk-info' n e bA cB)) h) n bA cB

-- ★ and on a three-address arch
three-op : ∀ (A : ThreeAddrArch) o (s : Sig) → isOp o s ≡ true → ThreeAddr.inline? A (Sig.info s) ≡ true
three-op A plus (sig (mk-info' n e bA cB)) h = three-e A e (isOp-inv plus (sig (mk-info' n e bA cB)) h) n bA cB

-- ★★ `Rx.rx2`'s `rsig`, for a frame semantics whose register SigOps are a two-address arch's chains
-- (`L`: the arch's decision at known literal operands, `RegOps.inlineL`; a chain inline at any operands is inline at these)
rsig-two : ∀ (FS : FrameSemantics) (A : TwoAddrArch) (L : ∀ {X Y} → SigOpInfo X Y → (ℕ → Maybe ℕ) → Bool)
         → (∀ {X Y} (si : SigOpInfo X Y) ls → FrameSemantics.fs-rsig FS si ls ≡ (TwoAddr.inline? A si ∨ L si ls))
         → ∀ o (s : Sig) → isOp o s ≡ true → ∀ ls → FrameSemantics.fs-rsig FS (Sig.info s) ls ≡ true
rsig-two FS A L eq o s h ls = trans (eq (Sig.info s) ls) (cong (λ b → b ∨ L (Sig.info s) ls) (two-op A o s h))

-- ★★ … or a three-address arch's
rsig-three : ∀ (FS : FrameSemantics) (A : ThreeAddrArch) (L : ∀ {X Y} → SigOpInfo X Y → (ℕ → Maybe ℕ) → Bool)
           → (∀ {X Y} (si : SigOpInfo X Y) ls → FrameSemantics.fs-rsig FS si ls ≡ (ThreeAddr.inline? A si ∨ L si ls))
           → ∀ o (s : Sig) → isOp o s ≡ true → ∀ ls → FrameSemantics.fs-rsig FS (Sig.info s) ls ≡ true
rsig-three FS A L eq o s h ls = trans (eq (Sig.info s) ls) (cong (λ b → b ∨ L (Sig.info s) ls) (three-op A o s h))
