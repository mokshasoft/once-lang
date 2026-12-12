-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.CoreOpt.PipelineSound — plan 0.159 T3b S6b (D768): `CoreOpt.Pipeline` runs as the program
-- (`core-run`, from `Sound.opt-run` and `LentPassSound.lent-run`) and calls no op the program does
-- not (`core-transfer`, from `OpsKept.ops-transfer` and `LentOpsKept.lent-transfer`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base)
open import Data.Nat.Base using (ℕ)

module Once.LinCore.CoreOpt.PipelineSound (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Data.List.Base using (List)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; trans)
open import Once.IR.Semantics.Event using (SigOpEvent)
open import Once.IR.Semantics.Trace using (Interp; run)
open import Once.Denotation.Approx using (approx)
open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.Core.Meaning fmt ans
open Sem using (Lᶜ)
open import Once.LinCore.CoreOpt.Lifted fmt using (opt; optDefs)
open import Once.LinCore.CoreOpt.Pipeline fmt using (coreDefs; coreTm)
open import Once.LinCore.CoreOpt.Sound fmt ans using (opt-run)
open import Once.LinCore.CoreOpt.LentPassSound fmt ans using (lent-run)
open import Once.LinCore.CoreOpt.OpsKept fmt bw using (ops-transfer)
open import Once.LinCore.CoreOpt.LentOpsKept fmt bw using (lent-transfer)
open import Once.LinCore.Image.Universe fmt bw using (module Program; module Univ)

opaque
  unfolding coreDefs coreTm

  -- ★ both passes run as the program: against any interpretation, at every budget, from every history
  core-run : ∀ {Γ} (ds : Defs Γ) (f₀ : LTm Γ One One) (ι : Interp) (k : ℕ) (h : List SigOpEvent)
           → run ι h (approx k (Lᶜ ⟦ coreDefs ds ⟧D (coreTm ds f₀) tt tt)) ≡ run ι h (approx k (Lᶜ ⟦ ds ⟧D f₀ tt tt))
  core-run ds f₀ ι k h = trans (lent-run (optDefs ds) (opt f₀) ι k h) (opt-run ds f₀ ι k h)

  -- ★ whatever holds of every op of the program holds of every op after both passes
  core-transfer : ∀ {Γ} (ds : Defs Γ) (f : LTm Γ One One) {D : Sig → Set}
                → (∀ {s} → s ∈ Univ.ops (Program.U ds f) → D s)
                → ∀ {s} → s ∈ Univ.ops (Program.U (coreDefs ds) (coreTm ds f)) → D s
  core-transfer ds f d = lent-transfer (optDefs ds) (opt f) (ops-transfer ds f d)
