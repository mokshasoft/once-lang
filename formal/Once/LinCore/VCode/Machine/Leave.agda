-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Machine.Leave — ★ A RETURN'S GATE (`Machine.leaveM`) passes when the frame in force was entered
-- by a call and is the function's.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (AbstractInstr; module AllocState)
open import Once.LinCore.Core.FlatTypes using (Lit)
open import Once.LinCore.VCode.Syntax using (VFun; module Step; module Machine)
import Data.Nat.Properties

module Once.LinCore.VCode.Machine.Leave (fmt : TargetNum) {FS : FrameSemantics} (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun fmt ℕ → ℕ) where

open import Data.Bool.Base using (true; if_then_else_; _∧_)
open import Data.Bool.Properties using (T-≡)
open import Function.Bundles using (Equivalence)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; cong; cong₂; sym)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open FlatMachine {FS} using (by-call; leave-frame)
open Step fmt {FS} {ℕ} Data.Nat.Properties._≟_ ldConst using (Mem; mem; module Mem; faultM)
open Machine fmt {FS} {ℕ} Data.Nat.Properties._≟_ ldConst fr using (leaveM)

leaveM-ok : ∀ b m → by-call (AllocState.marks (Mem.alloc m)) ≡ true → AllocState.frame-slots (Mem.alloc m) ≡ b
          → leaveM b m ≡ mem (Mem.loc m) (leave-frame (Mem.alloc m))
leaveM-ok b m mk fs = cong (λ t → if t then mem (Mem.loc m) (leave-frame (Mem.alloc m)) else faultM m)
                           (cong₂ _∧_ mk (Equivalence.to T-≡ (Data.Nat.Properties.≡⇒≡ᵇ b _ (sym fs))))
