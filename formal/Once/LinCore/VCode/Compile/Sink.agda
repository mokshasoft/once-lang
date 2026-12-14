-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Compile.Sink — PROTOTYPE (plan 0.159, the build loop): a pure instruction sunk to
-- just before its first use.
--
-- Within a block's straight-line code, a pure instruction (a pure sigop, a literal, a tag, a code word,
-- a flag, an address) moves down past every instruction that neither reads what it defines nor
-- redefines what it reads, and is no call; a load also past no instruction that writes or frees memory.
-- The walk is from the end, so an instruction's operands' definitions follow it down: a literal lands
-- before its sigop (the immediate), a tag before its branch (the literal branch), a compare before its
-- flag and branch (the compare-and-branch). Its point: a value's definition after its operands' last
-- other uses, so it may take an operand's register (the loop's `n - 1` after the cell's stores of `n`,
-- coalesced with the loop's parameter by the allocator's move preference).
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.VCode.Compile.Sink (fmt : TargetNum) where

open import Data.Nat using (ℕ)
open import Data.Bool using (Bool; true; false; not; _∧_; _∨_)
open import Data.List using (List; []; _∷_; map)
open import Data.Bool.ListAction using (any)
open import Once.SigOp.Info using (effect; EffectShape; Pure)
open import Once.LinCore.Core.Syntax fmt using (Sig; module Sig)
open import Once.LinCore.VCode.Syntax fmt
open import Once.LinCore.VCode.Compile.Alloc fmt using (useI; defI; memN)

pureE : ∀ {B} → EffectShape B → Bool
pureE Pure = true
{-# CATCHALL #-}
pureE _    = false

-- what may sink: a pure instruction (`false`), or a load (`true`: it reads memory)
data Kind : Set where
  k-pure k-load k-no : Kind

pureK : Bool → Kind
pureK true  = k-pure
pureK false = k-no

kindI : VIns ℕ → Kind
kindI (vop s as rs)  = pureK (pureE (effect (Sig.info s)))
kindI (vlit d v)     = k-pure
kindI (vtag d t)     = k-pure
kindI (vcode d ℓ)    = k-pure
kindI (vnz d s)      = k-pure
kindI (vaddr d p k)  = k-pure
kindI (vld d p k)    = k-load
{-# CATCHALL #-}
kindI i              = k-no

-- an instruction a sunk one does not pass: a call; for a load also one that writes or frees memory
callI : VIns ℕ → Bool
callI (vcall f as rs)    = true
callI (vcallc c w as rs) = true
{-# CATCHALL #-}
callI i                  = false

memW : VIns ℕ → Bool
memW (vst p k s)    = true
memW (vfree p k)    = true
memW (vfreec f l k) = true
memW (valloc d k)   = true
{-# CATCHALL #-}
memW i              = callI i

anyIn : List ℕ → List ℕ → Bool
anyIn xs ys = any (λ x → memN x ys) xs

passK : Kind → VIns ℕ → VIns ℕ → Bool
passK k-pure i j = not (anyIn (defI i) (useI j)) ∧ not (anyIn (defI j) (useI i)) ∧ not (anyIn (defI j) (defI i)) ∧ not (callI j)
passK k-load i j = passK k-pure i j ∧ not (memW j)
passK k-no   i j = false

-- `i` placed down `c`, before the first instruction it may not pass (or the jump)
place   : VIns ℕ → VCode ℕ → VCode ℕ
placeIf : Bool → VIns ℕ → VIns ℕ → VCode ℕ → VCode ℕ
place i (j ⨾ c) = placeIf (passK (kindI i) i j) i j c
{-# CATCHALL #-}
place i c       = i ⨾ c
placeIf true  i j c = j ⨾ place i c
placeIf false i j c = i ⨾ j ⨾ c

sinkC : VCode ℕ → VCode ℕ
sinkC (i ⨾ c)               = place i (sinkC c)
sinkC (jmp l as)            = jmp l as
sinkC (brt t l₀ a₀ l₁ a₁)   = brt t l₀ a₀ l₁ a₁
sinkC (ret xs)              = ret xs
sinkC leave                 = leave

sinkB : VBlock ℕ → VBlock ℕ
sinkB b = vblock (VBlock.params b) (sinkC (VBlock.body b))

sinkF : VFun ℕ → VFun ℕ
sinkF f = vfun (VFun.name f) (VFun.frame f) (VFun.params f) (sinkC (VFun.entry f)) (map sinkB (VFun.blocks f)) (VFun.retw f)
