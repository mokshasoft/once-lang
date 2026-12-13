-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Target.RiscV64.PhysReg
--
-- The SINGLE RV64 physical-register declaration, shared by the CCC and
-- arith backends (Plan 0.55). `owner` partitions the file so CCC/arith
-- register disjointness is definitional (a `refl`).
--
-- Partition (from the 0.55 audit of CCC's RV64 codegen):
--   * io   — t0 (Input1 / arith block input pointer), a0 (Output / arith
--            result; also the arith block's path-walk scratch).
--   * ccc  — live in CCC across a SigOp call: its address-computation
--            temporaries t1-t4 (CCC emits t1 ~45×), the argument regs
--            a1 a2 a6 a7, the saved regs s1-s4, and sp ra fp (+ zero).
--   * arith— a3 a4: the caller-saved argument registers CCC never emits.
--            (`compile-go` is a 2-register + stack-spill discipline, so the
--            arith reg file `XReg` = {XR0, XR1} maps to just a3/a4.)
------------------------------------------------------------------------

module Once.Target.RiscV64.PhysReg where

open import Data.String using (String)

data Reg : Set where
  zero : Reg
  ra   : Reg
  sp   : Reg
  fp   : Reg
  a0 a1 a2 a3 a4 a5 a6 a7 : Reg
  s1 s2 s3 s4 : Reg
  t0 t1 t2 t3 t4 : Reg

showReg : Reg → String
showReg zero = "zero"
showReg ra   = "ra"
showReg sp   = "sp"
showReg fp   = "fp"
showReg a0   = "a0"
showReg a1   = "a1"
showReg a2   = "a2"
showReg a3   = "a3"
showReg a4   = "a4"
showReg a5   = "a5"
showReg a6   = "a6"
showReg a7   = "a7"
showReg s1   = "s1"
showReg s2   = "s2"
showReg s3   = "s3"
showReg s4   = "s4"
showReg t0   = "t0"
showReg t1   = "t1"
showReg t2   = "t2"
showReg t3   = "t3"
showReg t4   = "t4"

open import Once.Target.RegConvention
  using (RegClass; io; ccc; arith; RegConvention)

owner : Reg → RegClass
owner t0 = io
owner a0 = io
owner a3 = arith
owner a4 = arith
owner a5 = arith
owner zero = ccc
owner ra = ccc
owner sp = ccc
owner fp = ccc
owner a1 = ccc
owner a2 = ccc
owner a6 = ccc
owner a7 = ccc
owner s1 = ccc
owner s2 = ccc
owner s3 = ccc
owner s4 = ccc
owner t1 = ccc
owner t2 = ccc
owner t3 = ccc
owner t4 = ccc

------------------------------------------------------------------------
-- Arith register budget (Plan 0.56).
------------------------------------------------------------------------

open import Data.List using (List; []; _∷_)
open import Once.Target.GpOrder using (GpOrder)
import Data.List.Relation.Unary.All as All
open import Relation.Binary.PropositionalEquality using (refl)

arith-budget : List Reg
arith-budget = a3 ∷ a4 ∷ a5 ∷ []

convention : RegConvention
convention = record
  { Reg = Reg ; showReg = showReg ; owner = owner ; arith-budget = arith-budget
  ; budget-owned = refl All.∷ refl All.∷ refl All.∷ All.[] }

------------------------------------------------------------------------
-- The register lowering's allocatable registers, in allocation order (plan 0.166 step 5, D791;
-- `Once.Target.GpOrder`): the caller-saved block a buffer SigOp may write, then the kept ones.
-- The block: `a3 a4 a5` (the arith blocks write `a3 a4`) and `a1 a2 a6 a7 t4` (an external call's).
-- Kept: `s3 s4` (D637) and `fp` (`s0`, which no code uses as a frame pointer), callee-saved for C.
-- `t1 t2 t3` (the room checks', the closure call's and the inline SigOps' scratch) are not allocatable.
gp-order : GpOrder Reg
gp-order = record { block = a3 ∷ a4 ∷ a5 ∷ a1 ∷ a2 ∷ a6 ∷ a7 ∷ t4 ∷ [] ; kept₀ = s3 ; kept = s4 ∷ fp ∷ [] }
