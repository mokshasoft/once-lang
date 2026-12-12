-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.CoreOpt.Pipeline — plan 0.159 T3b S6b (D768): THE CORE PASSES, ONE NAME. `CoreOpt.Lifted`
-- (known closures substituted, known tags taken), then `CoreOpt.LentPass` (a lent fold's algebra
-- seen through where an arm fires) over its output. The image is built from `coreDefs ds` and
-- `coreTm ds f`; once wired (S6b), every module that names the optimised program names it through these two, so the
-- program is spelled once (D700: a `refl` over two spellings of a concrete program makes Agda run
-- the passes). Its laws, `CoreOpt.PipelineSound`: it runs the same, and it
-- calls no op the program does not.
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.CoreOpt.Pipeline (fmt : TargetNum) where

open import Once.LinCore.Core.Syntax fmt using (Cx; Defs; LTm; One)
open import Once.LinCore.CoreOpt.Lifted fmt using (opt; optDefs)
open import Once.LinCore.CoreOpt.LentPass fmt using (lentTm; lentDefs)

-- (opaque: a module that names the program compares these names, never their unfolding, which
-- runs the passes over the program's own term; measured, `VCode.Image.Facts` over 600 s without it.
-- Only the laws, `CoreOpt.PipelineSound` and `LentOpsKept.ops-core`, unfold them.)
opaque
  -- the labels' bodies after both passes
  coreDefs : ∀ {Γ} → Defs Γ → Defs Γ
  coreDefs ds = lentDefs (optDefs ds)

  -- the program after both passes, at its labels
  coreTm : ∀ {Γ} → Defs Γ → LTm Γ One One → LTm Γ One One
  coreTm ds f = lentTm (lentDefs (optDefs ds)) (opt f)
