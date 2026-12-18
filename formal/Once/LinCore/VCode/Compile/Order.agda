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
-- Where a loop's last block only jumps back, to a block `y` whose branch leaves the loop, the loop is rolled: `y` goes
-- last, so that its branch closes the loop and the way out falls through (the loop is entered by one jump, to `y`).
-- The labels are renamed to the new positions. Only the order changes: every block, its parameters and
-- its code stay, so the meaning is the same.
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.VCode.Compile.Order (fmt : TargetNum) where

open import Data.Nat using (ℕ; zero; suc; _+_; _≡ᵇ_; _<ᵇ_)
open import Data.Bool using (Bool; true; false; _∧_; not; if_then_else_)
open import Data.Bool.ListAction using (any; all)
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

-- whether `x` is reached from one of the blocks `ls` (`seen`: those looked at)
reached : ℕ → List (VBlock ℕ) → ℕ → List ℕ → List ℕ → Bool
reached zero    bs x ls       seen = false
reached (suc n) bs x []       seen = false
reached (suc n) bs x (l ∷ ls) seen =
  if memN l seen then reached n bs x ls seen
  else (if l ≡ᵇ x then true else reached n bs x (succsAt bs l ++ ls) (l ∷ seen))

-- whether the way from `x` to `y` closes a loop
loops : List (VBlock ℕ) → ℕ → ℕ → Bool
loops bs y x = reached (suc (length bs + length bs + length bs)) bs x (y ∷ []) []

-- whether a branch at `y`, placed, has a way not yet placed
leaves : List (VBlock ℕ) → ℕ → List ℕ → Bool
leaves bs y ps = memN y ps ∧ any (λ w → not (memN w ps)) (succsAt bs y)

-- of `xs`, those that jump back to such a block
back : List (VBlock ℕ) → List ℕ → List ℕ → List ℕ
back bs ps = filterᵇ (λ x → jumps x (succsAt bs x))
  where
    jumps : ℕ → List ℕ → Bool
    jumps x (y ∷ []) = leaves bs y ps ∧ loops bs y x
    {-# CATCHALL #-}
    jumps x ls       = false

nextOf : List (VBlock ℕ) → List ℕ → List ℕ → Maybe ℕ
nextOf bs ps xs = firstFree ps (back bs ps xs) <∣> firstFree ps (goOn bs ps xs) <∣> firstFree ps xs

-- the blocks before `x` in `ps`, `x` with them, and those after
cut : ℕ → List ℕ → List ℕ → Maybe (List ℕ × List ℕ)
cut x seen []       = nothing
cut x seen (p ∷ ps) = if p ≡ᵇ x then just (reverse (p ∷ seen) , ps) else cut x (p ∷ seen) ps

-- `ps` (last first) turned about `y`, placed after `x` (`nothing`: it is not)
turn : ℕ → ℕ → List ℕ → Maybe (List ℕ)
turn x y ps = cut y [] ps >>= λ u → cut x [] (proj₂ u) >>= λ v → just (proj₁ v ++ proj₁ u ++ proj₂ v)

-- whether the block placed last of `ps` ends a loop of its own by falling through to `y`: its other way is back
-- (it keeps `y` after it: an inner loop before the one around it)
closes : List (VBlock ℕ) → ℕ → List ℕ → Bool
closes bs y []       = false
closes bs y (z ∷ zs) = memN y (succsAt bs z) ∧ any (λ w → memN w (z ∷ zs)) (succsAt bs z)

turnIf : List (VBlock ℕ) → ℕ → ℕ → List ℕ → Maybe (List ℕ)
turnIf bs x y ps = cut y [] ps >>= λ u → if closes bs y (proj₂ u) then nothing else turn x y ps

-- the last block's two ways back
turned : List (VBlock ℕ) → List ℕ → List ℕ → List ℕ
turned bs (x ∷ y ∷ []) ps = if memN x ps ∧ memN y ps then maybe′ (λ r → r) ps (turnIf bs x y ps <∣> turnIf bs y x ps) else ps
{-# CATCHALL #-}
turned bs ls           ps = ps

-- `ps` (last first, its last, `c`, a jump to `y`) rolled about `y`
rolled : List (VBlock ℕ) → ℕ → List ℕ → List ℕ → List ℕ
rolled bs c (y ∷ []) ps = if leaves bs y ps ∧ loops bs y c then maybe′ (λ u → at (reverse (proj₁ u)) (proj₂ u)) ps (cut y [] ps) else ps
  where
    -- the run from `y` (first first), what is before it
    at : List ℕ → List ℕ → List ℕ
    at (_ ∷ d ∷ ds) zs = if memN d (succsAt bs y) ∧ not (closes bs y zs) then y ∷ reverse (d ∷ ds) ++ zs else ps
    {-# CATCHALL #-}
    at run          zs = ps
{-# CATCHALL #-}
rolled bs c ls       ps = ps

-- the order: `ps` the blocks placed (last first), `cur` the next one
walk : ℕ → List (VBlock ℕ) → List ℕ → Maybe ℕ → List ℕ
walk zero    bs ps cur      = reverse ps
walk (suc k) bs ps nothing  = reverse ps
walk (suc k) bs ps (just c) = on (rolled bs c (succsAt bs c) (turned bs (succsAt bs c) (c ∷ ps)))
  where
    -- (on from the block placed last, `c` or the one rolled after it)
    on : List ℕ → List ℕ
    on []       = []
    on (l ∷ ls) = walk k bs (l ∷ ls) (nextOf bs (l ∷ ls) (succsAt bs l) <∣> firstFree (l ∷ ls) (upTo (length bs)))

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

-- the order the walk finds
orderOf : VFun ℕ → List ℕ
orderOf f = walk (suc (length (VFun.blocks f))) (VFun.blocks f) []
                 (firstFree [] (succsK (VFun.entry f) ++ upTo (length (VFun.blocks f))))

-- ★ (plan 0.159 P1) the check the proof reads (`VCode.Passes.Order`): every position a block's, as many as the blocks,
-- every block placed. So the blocks are permuted and the pass only relabels (`VCode.Passes.Relabel`); where the check
-- fails the function stays as it was
permOK : ℕ → List ℕ → Bool
permOK n os = all (λ o → o <ᵇ n) os ∧ (length os ≡ᵇ n) ∧ all (λ l → memN l os) (upTo n)

orderIf : VFun ℕ → List ℕ → VFun ℕ
orderIf f os = if permOK (length (VFun.blocks f)) os then orderWith f os else f

-- ★ the pass
orderF : VFun ℕ → VFun ℕ
orderF f = orderIf f (orderOf f)
