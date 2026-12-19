-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Machine.FnCall — A DIRECT CALL, the plain one or (plan 0.159) the one from words pushed, whose room a
-- function's entry has asked for: one machine step (`Flat.do-call-at`), so a fact about a program's direct calls is
-- stated over this view.
------------------------------------------------------------------------

module Once.CCC.Machine.FnCall where

open import Once.Spec.Name using (CanonicalName)
open import Once.CCC.Machine.SMCore using (AbstractInstr; instr-ctrl; c-call-fn; c-call-top)

data FnCall : AbstractInstr → CanonicalName → Set where
  fc-fn  : ∀ {f} → FnCall (instr-ctrl (c-call-fn f)) f
  fc-top : ∀ {f} → FnCall (instr-ctrl (c-call-top f)) f
