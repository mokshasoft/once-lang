-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Compile.ListBack — plan 0.159 C13, unproved: AN OWNED LIST'S FOLD, ANY ALGEBRA, ANY ANSWER.
--
-- The right fold's own order, so pure or effectful alike: down, each cell's link turned to the cell before; at the end
-- the algebra at nil; back, each cell read and freed, then the algebra's step, as the lowering gives it, on its words
-- and the answer so far. No stack. A step that makes cells, or calls, finds the cell just freed on the free list; where
-- it does neither the whole chain is freed at once at the end (D633).
-- (bench/cata/hand/list-general.s is this walk at a step read as an expression.)
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.VCode.Compile.ListBack (fmt : TargetNum) where

open import Data.Bool using (Bool; true; false; if_then_else_; _∧_)
open import Data.List using (List; []; _∷_; _++_; length; map; foldr; upTo)
open import Data.Nat using (ℕ; zero; suc; _+_)
open import Data.Product using (_×_; _,_)
open import Once.LinCore.VCode.Syntax fmt
open import Once.LinCore.VCode.Compile.InPlace fmt using (link)

-- a step's code placed in a function: its blocks from label `b` on, what it returns handed to `k`
module Place (b : ℕ) (k : List ℕ → VCode ℕ) where
  code : VCode ℕ → VCode ℕ
  code (i ⨾ c)             = i ⨾ code c
  code (jmp l as)          = jmp (b + l) as
  code (brt t l₀ a₀ l₁ a₁) = brt t (b + l₀) a₀ (b + l₁) a₁
  code (ret xs)            = k xs
  code leave               = leave

  blocks : List (VBlock ℕ) → List (VBlock ℕ)
  blocks = map (λ c → vblock (VBlock.params c) (code (VBlock.body c)))

-- `x` the list, its cells of `suc n` words, read into `c₀ …`; `Ts` the answer so far; `fr` above every name
module Walk (x n c₀ : ℕ) (Ts : List ℕ) (fr : ℕ) (nils cons : VFun ℕ) where
  -- the cell before (then the next to do), the next, the chain's first cell and its last
  m q a z : ℕ
  m = fr ; q = suc fr ; a = 2 + fr ; z = 3 + fr

  plain : VCode ℕ → Bool
  plain (valloc d k ⨾ c)       = false
  plain (vcall f as rs ⨾ c)    = false
  plain (vcallt f as rs ⨾ c)   = false
  plain (vcallc g w as rs ⨾ c) = false
  {-# CATCHALL #-}
  plain (i ⨾ c)                = plain c
  {-# CATCHALL #-}
  plain c                      = true

  whole : Bool
  whole = plain (VFun.entry cons) ∧ foldr (λ b t → plain (VBlock.body b) ∧ t) true (VFun.blocks cons)

  when : Bool → VIns ℕ → VCode ℕ → VCode ℕ
  when true  i c = i ⨾ c
  when false i c = c

  -- 0 nil's answer, 1 down, 2 a round, 3 the end, 4 the end with no cell; nil's blocks, then the step's
  nilB consB : ℕ
  nilB = 5 ; consB = nilB + length (VFun.blocks nils)

  -- (an empty list goes straight to nil's answer, the cell before it null)
  module N = Place nilB (λ zs → when whole (vmov a m) (brt m 4 zs 2 (m ∷ zs)))
  module C = Place consB (λ rs → brt q 3 rs 2 (q ∷ rs))

  loads : VCode ℕ → VCode ℕ
  loads k = foldr (λ i c → vld (c₀ + i) x (suc i) ⨾ c) k (upTo n)

  es : List ℕ
  es = map (λ i → 4 + fr + i) (upTo (length Ts))

  entry : VCode ℕ
  entry = vtag m 0 ⨾ brt x 0 [] 1 []

  blocks : List (VBlock ℕ)
  blocks = vblock [] (N.code (VFun.entry nils))
         ∷ vblock [] (vld q x link ⨾ vst x link m ⨾ vmov m x ⨾ vmov x q ⨾ brt x 0 [] 1 [])
         ∷ vblock (x ∷ Ts) (loads (vld q x link ⨾ (if whole then vmov z x else vfree x (suc n)) ⨾ C.code (VFun.entry cons)))
         ∷ vblock es (when whole (vfreec a z (suc n)) (ret es))
         ∷ vblock es (ret es)
         ∷ N.blocks (VFun.blocks nils) ++ C.blocks (VFun.blocks cons)
