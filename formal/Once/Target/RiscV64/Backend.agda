-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Target.RiscV64.Backend — plan 0.146 B1.7c (D465): riscv64's code
-- generator (`Target.Backend`): its file (`CCC.Target.RiscV64.File`), the
-- abstract trace lowered (`AbstractToRiscV.compile-trace-cnt`), an arith
-- block's code (`Arith.Backend.RiscV64.Emit.block-payload`).
------------------------------------------------------------------------

module Once.Target.RiscV64.Backend where

open import Data.Maybe using (just; nothing)
open import Data.Bool using (false)
open import Data.List using ([])
open import Data.Product using (proj₂)
open import Once.Target.Backend using (Backend)
open import Once.Compile.Emit using (entry-owner)
import Once.CCC.Target.RiscV64.File as F
import Once.CCC.Target.RiscV64.AbstractToRiscV as L
import Once.Arith.Backend.RiscV64.Emit as A

backend : Backend
backend = record
  { File = F.Image ; print = F.print
  ; Payload = F.Payload ; payload = A.block-payload
  ; file = λ t bs ex → F.mkImage (proj₂ (L.compile-trace-cnt entry-owner 0 t)) (just 0) bs ex
  ; empty = F.mkImage [] nothing [] []
  ; AsmWF = F.AsmWF
  -- D628: none yet (no general registers, `arch-gp = 0`; T4)
  ; reg-ops = record { inline = λ _ → false ; mem-opnd = false }
  }
