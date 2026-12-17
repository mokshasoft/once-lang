-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Target.X86-64.Backend — plan 0.146 B1.7c (D465): x86-64's code
-- generator (`Target.Backend`): its file (`CCC.Target.X86-64.File`), the
-- abstract trace lowered (`AbstractToX86.compile-trace-cnt`), an arith
-- block's code (`Arith.Backend.X86-64.Emit.block-payload`).
------------------------------------------------------------------------

module Once.Target.X86-64.Backend where

open import Data.Maybe.Base using (just; nothing)
open import Data.List.Base using ([])
open import Data.Product.Base using (proj₂)
open import Once.Target.Backend using (Backend)
open import Once.Compile.Emit using (entry-owner)
import Data.List.Base
import Once.CCC.Target.X86-64.File as F
import Once.CCC.Target.X86-64.AbstractToX86 as L
import Once.Arith.Backend.X86-64.Emit as A
import Once.CCC.Target.X86-64.RegSigop as R

backend : Backend
backend = record
  { File = F.Image ; print = F.print
  ; Payload = F.Payload ; payload = A.block-payload
  ; file = λ t bs ex → F.mkImage (proj₂ (L.compile-trace-cnt entry-owner 0 t)) (just 0) bs ex
  ; empty = F.mkImage [] nothing [] []
  ; AsmWF = F.AsmWF
  ; reg-ops = R.reg-ops
  ; code-size = λ i → Data.List.Base.length (L.compile-abstract i)
  }
