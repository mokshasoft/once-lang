-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Compiler — ASSEMBLY POINT
--
-- This module wires together the trusted CPU base (`Once.Adequacy.CPU`) and
-- the per-arch backend correctness (`Once.Adequacy.ArchCorrectness`). The
-- correctness theorem built from them (`once-compiler`, over the Spec) is in
-- `Once.Certified`.
------------------------------------------------------------------------

-- Plan 0.63 (D089): parameterised by the DEFINITION'S identity, which keys its
-- labels. `o` is constant for a whole definition, so it belongs on the module
-- rather than on every lemma — which is what keeps the statements below
-- UNCHANGED: the emitter is imported APPLIED, so each call site reads as before.

module Once.Compiler
  -- (D765, D773: no premise is left.)
  where

-- The driver is where the per-arch CPU semantics are INJECTED (D054
-- wired-not-imported). Importing `Once.Adequacy.CPU` here pulls in the
-- per-arch instance postulates; that is intentional and confined to
-- this assembly point. `Once.Adequacy.Compile.WithCPU` itself stays
-- free of those imports.
open import Once.Adequacy.CPU using ()
import Once.Adequacy.ArchCorrectness
module ArchCorrectness = Once.Adequacy.ArchCorrectness
       using (arch-correctness; core-built)
-- The CLI is extracted from `Once.Extract.Root`; the correctness theorem over
-- what it runs is `Once.Certified` (plan 0.121, D332).
