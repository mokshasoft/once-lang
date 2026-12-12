-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.CoreOpt.Recognise.Entry — plan 0.159 T3b S4 (D768; docs/design/t3b/design.md §4.2): ★ THE
-- TABLE OF MONOID OPS a fold is recognised with. An entry is one op on one-word values that every
-- arch computes in registers. What an entry owes, each by a clause per constructor, so a new one
-- does not check until all are given:
--   * the SigOps that are it (`Recognise.Table.isOp`), its unit literal (`unitLit`);
--   * its commutative monoid on the target's words (`VCode.Arm.Monoid.WordOp`);
--   * its value and its register answer, that op (`VCode.Arm.Monoid.ImageValue.cons-val`,
--     `VCode.Arm.Monoid.Op.op-ans`);
--   * each arch's register run (`VCode.Arm.Monoid.RegisterOp`, `VCode.Sim.Step.FoldCall.MonoidArch.rx`).
------------------------------------------------------------------------

module Once.LinCore.CoreOpt.Recognise.Entry where

open import Data.Integer.Base using (ℤ; +_)

data Entry : Set where
  plus : Entry          -- `+` at `Int`, the wrapping word add

-- the unit, as the literal the loop's accumulator starts from
unitLit : Entry → ℤ
unitLit plus = + 0

-- ★ what the cons layer gives the op beside the folded tail: the list's head, or a literal whatever
-- the head (a count's `1`, which no round loads: the arm makes it once, before its loop)
data Gen : Set where
  g-head : Gen
  g-lit  : ℤ → Gen
