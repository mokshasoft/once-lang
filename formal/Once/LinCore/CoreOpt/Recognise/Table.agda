-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.CoreOpt.Recognise.Table — plan 0.159 T3b S4 (D768): ★ WHICH SIGOPS A TABLE ENTRY IS
-- (`isOp`), and what its recogniser's `true` says (`IsOp`, `isOp-inv`).
------------------------------------------------------------------------

open import Data.Bool.Base using (Bool; true)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.SigOp.Info using (SigOpInfo; SigOpSem)
open import Once.LinCore.CoreOpt.Recognise.Entry using (Entry; plus)

module Once.LinCore.CoreOpt.Recognise.Table (fmt : TargetNum) where

open import Once.LinCore.Core.Syntax fmt using (Sig)
open import Once.LinCore.CoreOpt.Rewrite fmt using (isAdd)
open import Once.LinCore.CoreOpt.IsAdd fmt using (IsAdd; isAdd-inv)

isOp : Entry → Sig → Bool
isOp plus = isAdd

IsOp : Entry → ∀ {A B} → SigOpSem A B → Set
IsOp plus = IsAdd

isOp-inv : ∀ e (s : Sig) → isOp e s ≡ true → IsOp e (SigOpInfo.sem (Sig.info s))
isOp-inv plus s h = isAdd-inv (SigOpInfo.sem (Sig.info s)) h
