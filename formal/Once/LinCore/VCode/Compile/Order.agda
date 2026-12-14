-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Compile.Order — PROTOTYPE (plan 0.159, cata roadmap: block layout): a function's
-- blocks laid out along their jumps.
--
-- The emitter falls into the block laid out next (a jump to it, or a branch's side, costs nothing). The
-- blocks are ordered greedily from the entry: after each block, its preferred successor not yet placed
-- (a jump's target; a branch's nonzero side, then its zero side), else the first block not yet placed.
-- The labels are renamed to the new positions. Only the order changes: every block, its parameters and
-- its code stay, so the meaning is the same.
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.VCode.Compile.Order (fmt : TargetNum) where

open import Data.Nat using (ℕ; zero; suc; _≡ᵇ_)
open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.List using (List; []; _∷_; _++_; length; reverse; upTo)
open import Data.Maybe using (Maybe; just; nothing; maybe′; _<∣>_)
open import Once.LinCore.VCode.Syntax fmt
open import Once.LinCore.VCode.Compile.Alloc fmt using (memN)
open import Once.LinCore.VCode.Compile.Simplify fmt using (relK; bodyAt)

-- a code's successors, the preferred first
succsK : VCode ℕ → List ℕ
succsK (i ⨾ c)             = succsK c
succsK (jmp l as)          = l ∷ []
succsK (brt t l₀ a₀ l₁ a₁) = l₁ ∷ l₀ ∷ []
succsK (ret xs)            = []
succsK leave               = []

succsAt : List (VBlock ℕ) → ℕ → List ℕ
succsAt bs l = maybe′ (λ b → succsK (VBlock.body b)) [] (bodyAt bs l)

-- the first of `xs` not placed
firstFree : List ℕ → List ℕ → Maybe ℕ
firstFree ps []       = nothing
firstFree ps (x ∷ xs) = if memN x ps then firstFree ps xs else just x

-- the order: `ps` the blocks placed (last first), `cur` the next one
walk : ℕ → List (VBlock ℕ) → List ℕ → Maybe ℕ → List ℕ
walk zero    bs ps cur      = reverse ps
walk (suc k) bs ps nothing  = reverse ps
walk (suc k) bs ps (just c) =
  walk k bs (c ∷ ps) (firstFree (c ∷ ps) (succsAt bs c) <∣> firstFree (c ∷ ps) (upTo (length bs)))

-- a block's new position
posOf : List ℕ → ℕ → ℕ → ℕ
posOf []       i l = l
posOf (o ∷ os) i l = if o ≡ᵇ l then i else posOf os (suc i) l

blocksIn : (ℕ → ℕ) → List (VBlock ℕ) → List ℕ → List (VBlock ℕ)
blocksIn ρ bs []       = []
blocksIn ρ bs (o ∷ os) =
  maybe′ (λ b → vblock (VBlock.params b) (relK ρ (VBlock.body b)) ∷ blocksIn ρ bs os) (blocksIn ρ bs os) (bodyAt bs o)

orderWith : VFun ℕ → List ℕ → VFun ℕ
orderWith f os =
  vfun (VFun.name f) (VFun.frame f) (VFun.params f) (relK (posOf os 0) (VFun.entry f))
       (blocksIn (posOf os 0) (VFun.blocks f) os) (VFun.retw f)

-- ★ the pass
orderF : VFun ℕ → VFun ℕ
orderF f = orderWith f (walk (suc (length (VFun.blocks f))) (VFun.blocks f) []
                             (firstFree [] (succsK (VFun.entry f) ++ upTo (length (VFun.blocks f)))))
