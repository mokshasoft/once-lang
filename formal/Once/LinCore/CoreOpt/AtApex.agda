-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.CoreOpt.AtApex (was `CoreOptObs`, T4b) — plan 0.159, D745: THE PASS AT THE APEX'S
-- STATEMENTS. The two facts `Apex.FlatTheorem.ExprApexL` composes for a lowering of
-- the optimised program (the one `Compile.ImageAndFile` compiles):
--
--   * `decl-opt` (item 1): its ops are declared, from the original's
--     (`ExprApexL.decl`), as `Linked.o-uncut` takes them;
--   * `obs-opt` (item 2): what the machine's interpretation observes of it at
--     a budget (`Apex.FlatTheorem.obsP`) is what it observes of the original, so
--     `ExprApexL.o-bridge` (the original against master's meaning) carries
--     over.
--
-- Both over `CoreOpt.Pipeline` (`CoreOpt.Lifted`, the pass with its choices lifted, then
-- `CoreOpt.LentPass`; plan 0.159 T3b S6b), by `CoreOpt.PipelineSound`.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ)
open import Once.LinCore.Core.FlatTypes using (Base)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi; module FrameSemantics)

module Once.LinCore.CoreOpt.AtApex (Mach : FrameSemantics) (bw : Base → ℕ) where

open import Data.List.Base using ([])
open import Data.List.Membership.Propositional using (_∈_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
import Once.IR.Semantics.Trace as TM
open import Once.SigOp.Info using (module SigOpInfo)
open import Once.Denotation.Program using (Declared-at)
import Once.LinCore.CoreOpt.PipelineSound

private
  fmt = fs-numerics Mach
  ans = fs-ffi Mach
  ι   = FrameSemantics.fs-interp Mach

open import Once.LinCore.Core.Syntax fmt using (Defs; LTm; One; module Sig)
open Sig using (info)
open import Once.LinCore.Apex.FlatTheorem Mach bw using (obsP)
open import Once.LinCore.Image.Universe fmt bw using (module Program; module Univ)
open import Once.LinCore.CoreOpt.Pipeline fmt using (coreDefs; coreTm)

-- ★ item 1: the optimised program's ops are declared, as the original's are
decl-opt : ∀ {Γ} (ds : Defs Γ) (f₀ : LTm Γ One One)
         → (∀ {s} → s ∈ Univ.ops (Program.U ds f₀) → Declared-at (TM.Interp.sig ι) (info s) (SigOpInfo.sem (info s)))
         → ∀ {s} → s ∈ Univ.ops (Program.U (coreDefs ds) (coreTm ds f₀)) → Declared-at (TM.Interp.sig ι) (info s) (SigOpInfo.sem (info s))
decl-opt ds f₀ d = Once.LinCore.CoreOpt.PipelineSound.core-transfer fmt ans bw ds f₀ d

-- ★ item 2: the optimised program shows what the original shows, at every budget
obs-opt : ∀ {Γ} (ds : Defs Γ) (f₀ : LTm Γ One One) (k : ℕ) → obsP (coreDefs ds) (coreTm ds f₀) k ≡ obsP ds f₀ k
obs-opt ds f₀ k = Once.LinCore.CoreOpt.PipelineSound.core-run fmt ans bw ds f₀ ι k []
