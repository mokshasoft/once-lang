-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

-- Once.LinCore.Compile.RegisterOpsAt — an arch's register operations at an allocator mode. A module of its own: each
-- arch's instance names it, and the back end must not reach the front end (`make layer-gate`), as `ImageAndFile` does.
------------------------------------------------------------------------

module Once.LinCore.Compile.RegisterOpsAt where

open import Data.Bool using (Bool; true; false)
open import Once.CCC.Codegen.AllocExpandClasses using (Alloc; alloc-pool; alloc-slab)
open import Once.CCC.Machine.SMCore using (RegOps)
open RegOps

-- (plan 0.159) the arch's register ops at an allocator mode: an allocation may write any register in
-- the inline mode only (`RegOps.alloc-any`; by call the routine answers in Output)
-- (plan 0.159 C3: and whether the allocator has one list)
isPool : Alloc → Bool
isPool alloc-pool = true
isPool alloc-slab = false

opsAt : Bool → Alloc → RegOps → RegOps
opsAt inl a io = record io { alloc-any = inl ; one-list = isPool a }
