-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCheck — plan 0.159 R3b (D539): ★ THE ALLOCATION CHECKER.
--
-- The allocator (`VAlloc`: liveness by rounds, a greedy colouring) is not
-- proved; its output is checked here, and only a checked allocation is used
-- (validated allocation). The check, per function:
--
--   * the blocks' live-in sets are a FIXPOINT of the backward walk (each
--     block's body, walked from them, needs no more than its recorded set) —
--     so nothing rests on how many rounds `VAlloc.liveIns` ran;
--   * the colouring separates every conflict (`VAlloc.graphOf`'s edges: a
--     definition and what is live after it, a block's parameters and what is
--     live through its head);
--   * a name live across a call has no register colour (`≥ k`: a callee
--     writes the registers, D534 (3));
--   * every name's colour is below the frame's count.
--
-- Where the check fails, `allocV` falls back to a location per name (each
-- name its own slot, past the registers): correct by construction, slower.
-- `EmitSim`'s proof (R4) reads only `checkF k f col ≡ true`; its soundness
-- (the walk over-approximates what the VCode machine reads) is that proof's
-- lemma, about `Walk.walk` and `pairs` — never the colouring.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≡ᵇ_; _<ᵇ_; _≤ᵇ_)
open import Data.Bool using (Bool; true; false; not; _∧_; if_then_else_)
open import Data.Bool.ListAction using (all)
open import Data.List using (List; []; _∷_)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.VCheck (fmt : TargetNum) where

open import Once.LinCore.VCode fmt using (VFun; module VFun; VBlock; module VBlock)
open import Once.LinCore.VAlloc fmt
  using (memN; Edges; module Walk; lookupL; paramsOf; livesF; graphOf; module Graph; allocF)

-- `xs ⊆ ys`
subN : List ℕ → List ℕ → Bool
subN xs ys = all (λ x → memN x ys) xs

-- ★ the live-in sets a fixpoint: block `l`'s body, walked from them, needs at most block `l`'s set
fixB : (ℕ → List ℕ) → (ℕ → List ℕ) → ℕ → List (VBlock ℕ) → Bool
fixB LI P l []       = true
fixB LI P l (b ∷ bs) = subN (proj₁ (Walk.walk LI P (VBlock.body b))) (LI l) ∧ fixB LI P (suc l) bs

-- ★ the colouring separates the conflicts
apart : (ℕ → ℕ) → Edges → Bool
apart col es = all (λ e → not (col (proj₁ e) ≡ᵇ col (proj₂ e))) es

-- ★ THE CHECK: a function's allocation `col` (of `m` colours) on a target with `k` registers
checkF : ℕ → VFun ℕ → (ℕ → ℕ) → ℕ → Bool
checkF k f col m =
  let bs = VFun.blocks f ; LI = lookupL (livesF f) ; g = graphOf f
  in fixB LI (paramsOf bs) 0 bs
     ∧ apart col (Graph.confl g)
     ∧ all (λ n → k ≤ᵇ col n) (Graph.cross g)
     ∧ all (λ n → col n <ᵇ m) (Graph.names g)

-- the fallback: each name its own location, past the registers
maxN : List ℕ → ℕ
maxN []       = 0
maxN (n ∷ ns) = let r = maxN ns in if n <ᵇ r then r else suc n

fallback : ℕ → VFun ℕ → (ℕ → ℕ) × ℕ
fallback k f = (λ n → k + n) , k + maxN (Graph.names (graphOf f))

-- ★ the allocation used: the allocator's where it checks, the fallback where not
allocV : ℕ → VFun ℕ → (ℕ → ℕ) × ℕ
allocV k f = let a = allocF k f in if checkF k f (proj₁ a) (proj₂ a) then a else fallback k f
