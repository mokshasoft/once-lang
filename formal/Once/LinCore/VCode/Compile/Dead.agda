-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Compile.Dead — dead definitions dropped (prototype,
-- plan 0.159 tree rows: a layer's words named in both arms of a case and read
-- in one).
--
-- A pure instruction (a move, a literal, a tag, a code address, an address, a
-- load, a truth word) whose results are not live after it is dropped. Liveness
-- is the allocator's (`Alloc.livesF`: the blocks' live-in names, a jump keeping
-- the environment), walked backward through each code; a few rounds, since a
-- drop can make an earlier definition dead.
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.VCode.Compile.Dead (fmt : TargetNum) where

open import Data.Bool using (Bool; true; false; not; if_then_else_; _∧_)
open import Data.Bool.ListAction using (any)
open import Data.List using (List; []; _∷_; map)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (_×_; _,_; proj₁; proj₂)

open import Once.LinCore.VCode.Syntax fmt
import Once.LinCore.VCode.Compile.Simplify
import Once.LinCore.VCode.Compile.ChainFree
import Once.LinCore.VCode.Compile.TailCall
import Once.LinCore.VCode.Compile.PeelCall
import Once.LinCore.VCode.Compile.KnownBr
import Once.LinCore.VCode.Compile.SameStore
import Once.LinCore.VCode.Compile.SameOp
import Once.LinCore.VCode.Compile.Order
import Once.LinCore.VCode.Compile.LoopHeads
import Once.LinCore.VCode.Compile.LoopNames
open import Once.LinCore.VCode.Compile.Alloc fmt using (memN; unionN; minusN; useI; defI; livesF; lookupL; paramsOf)

-- an instruction with no effect but its results
pure? : VIns ℕ → Bool
pure? (vmov d s)    = true
pure? (vld d p k)   = true
pure? (vaddr d p k) = true
pure? (vlit d v)    = true
pure? (vtag d t)    = true
pure? (vcode d ℓ)   = true
pure? (vnz d s)     = true
pure? (vz d s)      = true
{-# CATCHALL #-}
pure? i             = false

module Walk (LI : ℕ → List ℕ) (P : ℕ → List ℕ) where
  jlive : ℕ → List ℕ → List ℕ
  jlive l as = unionN as (minusN (LI l) (P l))

  -- (the rest's result an argument: computed once)
  stepI : VIns ℕ → VCode ℕ × List ℕ → VCode ℕ × List ℕ
  stepI i (c , out) =
    if pure? i ∧ not (any (λ d → memN d out) (defI i)) then (c , out)
    else (i ⨾ c , unionN (useI i) (minusN out (defI i)))

  dc : VCode ℕ → VCode ℕ × List ℕ
  dc (i ⨾ c)             = stepI i (dc c)
  dc (jmp l as)          = jmp l as , jlive l as
  dc (brt t l₀ a₀ l₁ a₁) = brt t l₀ a₀ l₁ a₁ , unionN (t ∷ []) (unionN (jlive l₀ a₀) (jlive l₁ a₁))
  dc (ret xs)            = ret xs , xs
  dc leave               = leave , []

-- (the live-ins an argument: computed once)
deadAt : VFun ℕ → List (List ℕ) → VFun ℕ
deadAt f lis =
  record f { entry = proj₁ (Walk.dc (lookupL lis) (paramsOf (VFun.blocks f)) (VFun.entry f))
           ; blocks = map (λ b → vblock (VBlock.params b) (proj₁ (Walk.dc (lookupL lis) (paramsOf (VFun.blocks f)) (VBlock.body b))))
                          (VFun.blocks f) }

deadOnce : VFun ℕ → VFun ℕ
deadOnce f = deadAt f (livesF f)

deadF : VFun ℕ → VFun ℕ
deadF f = deadOnce (deadOnce (deadOnce f))

-- a word computed twice computed once, the copies coalesced, then the dead definitions dropped
deadA : VFun ℕ → VFun ℕ
deadA f = deadF (Once.LinCore.VCode.Compile.SameStore.sameF fmt (Once.LinCore.VCode.Compile.ChainFree.chainF fmt (Once.LinCore.VCode.Compile.Simplify.coalF fmt (Once.LinCore.VCode.Compile.Simplify.reuseF fmt (Once.LinCore.VCode.Compile.Simplify.zfuseF fmt (deadOnce (Once.LinCore.VCode.Compile.SameOp.sameOpF fmt f)))))))

-- (plan 0.159 T4/T2 PROTOTYPE) then the leaf arms of the calls peeled (`fs` the program's functions after
-- `deadA`), the tests the path knows decided, the tail calls of itself made jumps, the blocks ordered (the pipeline's last VCode passes)
-- (`cls`: the allocator's list of a size; a loop then holds the heads of its lists, plan 0.159 C3)
-- (`k`: the target's registers; a loop then has its own names for what calls outside it keep in the frame)
deadB : ℕ → (ℕ → ℕ) → List (VFun ℕ) → VFun ℕ → VFun ℕ
deadB k cls fs f = Once.LinCore.VCode.Compile.Order.orderF fmt (Once.LinCore.VCode.Compile.LoopNames.namesF fmt k (Once.LinCore.VCode.Compile.LoopHeads.headsF fmt cls (Once.LinCore.VCode.Compile.TailCall.tailF fmt (Once.LinCore.VCode.Compile.KnownBr.knownF fmt (Once.LinCore.VCode.Compile.PeelCall.peelF fmt fs f)))))

deadC : ℕ → (ℕ → ℕ) → VFun ℕ → VFun ℕ
deadC k cls f = deadB k cls [] (deadA f)
