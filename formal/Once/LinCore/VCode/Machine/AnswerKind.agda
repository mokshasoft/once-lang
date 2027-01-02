-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Machine.AnswerKind — where a SigOp's answer is, by its kind: a register's, a buffer's, or none (moved
-- out of `Emit.Op`, plan 0.159 ana B4: the machine's `Machine.OpRegs` reads it too).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

import Data.Nat
open import Data.Nat using (ℕ)
open import Data.Bool using (true; false)
open import Data.Maybe.Base using (nothing)
open import Data.Empty using (⊥)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (AbstractInstr; in-memory?)
open import Once.LinCore.Core.FlatTypes using (Lit)
open import Once.Type using (fits-in-reg?)
import Once.Spec.Type as ST

module Once.LinCore.VCode.Machine.AnswerKind (fmt : TargetNum) {FS : FrameSemantics} (ldConst : ∀ {b} → Lit b → AbstractInstr) where

open import Once.LinCore.VCode.Syntax fmt using (module Step)

private module V = Step {FS} {ℕ} Data.Nat._≟_ ldConst

-- a register answer: not in memory, and a register's
kind-reg : ∀ {B} (b : ST.Base ST.∅ₖ B) → V.kind b ≡ V.k-reg → (in-memory? B ≡ false) × (fits-in-reg? B ≡ nothing → ⊥)
kind-reg (ST.b-var {i = ()} _)
kind-reg ST.b-Int     _ = refl , λ ()
kind-reg ST.b-Float   _ = refl , λ ()
kind-reg ST.b-Unit    ()
kind-reg ST.b-Void    ()
kind-reg (ST.b-* _ _) ()
kind-reg (ST.b-+ _ _) ()

-- no answer: not in memory
kind-none : ∀ {B} (b : ST.Base ST.∅ₖ B) → V.kind b ≡ V.k-none → in-memory? B ≡ false
kind-none (ST.b-var {i = ()} _)
kind-none ST.b-Unit    _ = refl
kind-none ST.b-Void    _ = refl
kind-none ST.b-Int     ()
kind-none ST.b-Float   ()
kind-none (ST.b-* _ _) ()
kind-none (ST.b-+ _ _) ()

-- a structured answer: in memory
kind-mem : ∀ {B} (b : ST.Base ST.∅ₖ B) → V.kind b ≡ V.k-mem → in-memory? B ≡ true
kind-mem (ST.b-var {i = ()} _)
kind-mem (ST.b-* _ _) _ = refl
kind-mem (ST.b-+ _ _) _ = refl
kind-mem ST.b-Unit    ()
kind-mem ST.b-Void    ()
kind-mem ST.b-Int     ()
kind-mem ST.b-Float   ()

-- …and an answer in memory is structured
mem-kind : ∀ {B} (b : ST.Base ST.∅ₖ B) → in-memory? B ≡ true → V.kind b ≡ V.k-mem
mem-kind (ST.b-var {i = ()} _)
mem-kind (ST.b-* _ _) _ = refl
mem-kind (ST.b-+ _ _) _ = refl
mem-kind ST.b-Unit    ()
mem-kind ST.b-Void    ()
mem-kind ST.b-Int     ()
mem-kind ST.b-Float   ()
