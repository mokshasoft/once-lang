-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Compile.Order — PROTOTYPE (plan 0.159, cata roadmap: block layout): a function's
-- blocks laid out along their jumps.
--
-- The emitter falls into the block laid out next (a jump to it, or a branch's side, costs nothing). The
-- blocks are ordered greedily from the entry: after each block, its preferred successor not yet placed
-- (a jump's target; a branch's nonzero side, then its zero side; but first one that goes on, to a block not yet
-- placed, before one that only returns or jumps back), else the first block not yet placed.
-- Where a block's branch goes back to two blocks `x … y` placed before it, neither can follow it: the run from `x` to
-- it is turned, `y … x …`, so that `y` is reached by the branch alone and `x` by falling through (a tree's walk: the
-- next node by the branch, the last one pushed past it).
-- The labels are renamed to the new positions. Only the order changes: every block, its parameters and
-- its code stay, so the meaning is the same.
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.VCode.Compile.Order (fmt : TargetNum) where

open import Data.Nat using (ℕ; zero; suc; _≡ᵇ_)
open import Data.Bool using (Bool; true; false; _∧_; not; if_then_else_)
open import Data.Bool.ListAction using (any)
open import Data.List using (List; []; _∷_; _++_; length; reverse; upTo; filterᵇ)
open import Data.Maybe using (Maybe; just; nothing; maybe′; _<∣>_; _>>=_)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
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

-- of `xs`, those that go on
goOn : List (VBlock ℕ) → List ℕ → List ℕ → List ℕ
goOn bs ps = filterᵇ (λ x → any (λ y → not (memN y (x ∷ ps))) (succsAt bs x))

nextOf : List (VBlock ℕ) → List ℕ → List ℕ → Maybe ℕ
nextOf bs ps xs = firstFree ps (goOn bs ps xs) <∣> firstFree ps xs

-- the blocks before `x` in `ps`, `x` with them, and those after
cut : ℕ → List ℕ → List ℕ → Maybe (List ℕ × List ℕ)
cut x seen []       = nothing
cut x seen (p ∷ ps) = if p ≡ᵇ x then just (reverse (p ∷ seen) , ps) else cut x (p ∷ seen) ps

-- `ps` (last first) turned about `y`, placed after `x` (`nothing`: it is not)
turn : ℕ → ℕ → List ℕ → Maybe (List ℕ)
turn x y ps = cut y [] ps >>= λ u → cut x [] (proj₂ u) >>= λ v → just (proj₁ v ++ proj₁ u ++ proj₂ v)

-- the last block's two ways back
turned : List ℕ → List ℕ → List ℕ
turned (x ∷ y ∷ []) ps = if memN x ps ∧ memN y ps then maybe′ (λ r → r) ps (turn x y ps <∣> turn y x ps) else ps
{-# CATCHALL #-}
turned ls           ps = ps

-- the order: `ps` the blocks placed (last first), `cur` the next one
walk : ℕ → List (VBlock ℕ) → List ℕ → Maybe ℕ → List ℕ
walk zero    bs ps cur      = reverse ps
walk (suc k) bs ps nothing  = reverse ps
walk (suc k) bs ps (just c) =
  walk k bs (turned (succsAt bs c) (c ∷ ps)) (nextOf bs (c ∷ ps) (succsAt bs c) <∣> firstFree (c ∷ ps) (upTo (length bs)))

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
