-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Compile.Check (was `VCheck`, T4b) — plan 0.159 R3b (D539): ★ THE ALLOCATION CHECKER.
--
-- The allocator (`VCode.Compile.Alloc`: liveness by rounds, a greedy colouring) is not
-- proved; its output is checked here, and only a checked allocation is used
-- (validated allocation). The check, per function:
--
--   * the blocks' live-in sets are a FIXPOINT of the backward walk (each
--     block's body, walked from them, needs no more than its recorded set) —
--     so nothing rests on how many rounds `VCode.Compile.Alloc.liveIns` ran;
--   * the colouring separates every conflict (`VCode.Compile.Alloc.graphOf`'s edges: a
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

open import Data.Nat using (ℕ; zero; suc; _+_; _⊓_; _≡ᵇ_; _<ᵇ_; _≤ᵇ_)
open import Data.Bool using (Bool; true; false; not; _∧_; if_then_else_)
open import Data.Bool.ListAction using (all)
open import Data.List using (List; []; _∷_)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.VCode.Compile.Check (fmt : TargetNum) where

open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; VBlock; module VBlock; VCode; _⨾_; jmp; brt; ret; leave)
open import Once.LinCore.VCode.Compile.Alloc fmt
  using (memN; unionN; minusN; useI; defI; Edges; Quiet; loud; module Walk; lookupL; paramsOf; livesF; graphOf; Graph; module Graph; allocF)

-- `xs ⊆ ys`
subN : List ℕ → List ℕ → Bool
subN xs ys = all (λ x → memN x ys) xs

-- ★ the live-in sets a fixpoint: block `l`'s body, walked from them, needs at most block `l`'s set
fixB : (ℕ → List ℕ) → (ℕ → List ℕ) → ℕ → List (VBlock ℕ) → Bool
fixB LI P l []       = true
fixB LI P l (b ∷ bs) = subN (proj₁ (Walk.walk loud LI P (VBlock.body b))) (LI l) ∧ fixB LI P (suc l) bs

-- ★ the colouring separates the conflicts
apart : (ℕ → ℕ) → Edges → Bool
apart col es = all (λ e → not (col (proj₁ e) ≡ᵇ col (proj₂ e))) es

-- ★ D540: EVERY NAME DEFINED BEFORE IT IS USED, on every path (the VCode machine faults on an
-- undefined name, the flat machine reads whatever its location holds: `EmitSim` needs them never
-- to differ). The claim at a block's head is the liveness's (its parameters and live-in names);
-- checked: every use is defined, every jump has its target's live-in names (but its parameters).
module Defd (LI P : ℕ → List ℕ) where
  jumpD : List ℕ → ℕ → List ℕ → Bool
  jumpD D l as = subN as D ∧ subN (minusN (LI l) (P l)) D

  codeD : List ℕ → VCode ℕ → Bool
  codeD D (i ⨾ c)             = subN (useI i) D ∧ codeD (unionN (defI i) D) c
  codeD D (jmp l as)          = jumpD D l as
  codeD D (brt t l₀ a₀ l₁ a₁) = memN t D ∧ jumpD D l₀ a₀ ∧ jumpD D l₁ a₁
  codeD D (ret xs)            = subN xs D
  codeD D leave               = true

  blocksD : ℕ → List (VBlock ℕ) → Bool
  blocksD l []       = true
  blocksD l (b ∷ bs) = codeD (unionN (VBlock.params b) (LI l)) (VBlock.body b) ∧ blocksD (suc l) bs

-- (the live-in names and the graph are functions' ARGUMENTS below, each computed once: an Agda `let`
-- is substituted, and MAlonzo evaluates the bound expression again at each use)
definedL : VFun ℕ → (ℕ → List ℕ) → Bool
definedL f LI = Defd.codeD LI (paramsOf (VFun.blocks f)) (VFun.params f) (VFun.entry f) ∧ Defd.blocksD LI (paramsOf (VFun.blocks f)) 0 (VFun.blocks f)

definedF : VFun ℕ → Bool
definedF f = definedL f (lookupL (livesF f))

-- ★ plan 0.166 (D786, D787): `cs`, the colours a SigOp's code may write (`RegOps.sig-clob`, the arch's caller-saved
-- block `[0, cs)`): a name live across a SigOp sits at or above it, or in a slot (`cs ⊓ k`: past the registers a
-- colour is a slot, which no code but the name's own writes)
checkG : ℕ → ℕ → VFun ℕ → (ℕ → ℕ) → ℕ → (ℕ → List ℕ) → Graph → Bool
checkG k cs f col m LI g =
  fixB LI (paramsOf (VFun.blocks f)) 0 (VFun.blocks f)
  ∧ apart col (Graph.confl g)
  ∧ all (λ n → k ≤ᵇ col n) (Graph.cross g)
  ∧ all (λ n → (cs ⊓ k) ≤ᵇ col n) (Graph.xcross g)
  ∧ all (λ n → col n <ᵇ m) (Graph.names g)
  ∧ definedL f LI

-- ★ THE CHECK: a function's allocation `col` (of `m` colours) on a target with `k` registers
-- (`Q`: the ops computed in line where the names lie at `col`)
checkF : ℕ → ℕ → Quiet → VFun ℕ → (ℕ → ℕ) → ℕ → Bool
checkF k cs Q f col m = checkG k cs f col m (lookupL (livesF f)) (graphOf Q f)

-- the fallback: each name its own location, past the registers
maxN : List ℕ → ℕ
maxN []       = 0
maxN (n ∷ ns) = maxStep n (maxN ns)
  where
    maxStep : ℕ → ℕ → ℕ
    maxStep n r = if n <ᵇ r then r else suc n

fallback : ℕ → VFun ℕ → (ℕ → ℕ) × ℕ
fallback k f = (λ n → k + n) , k + maxN (Graph.names (graphOf loud f))

-- ★ the allocation used: the allocator's where it checks, taking the ops the target computes in line (`Q`, at
-- which names are in registers) to write nothing but their result; else its allocation with every op taken for a
-- call of the caller-saved block; else the fallback
allocV : ℕ → ℕ → ((ℕ → Bool) → Quiet) → VFun ℕ → (ℕ → ℕ) × ℕ
allocV k cs Q f = allocQ k cs Q f (allocF k cs (Q (λ _ → true)) f)
  where
    allocL : ℕ → ℕ → VFun ℕ → (ℕ → ℕ) × ℕ → (ℕ → ℕ) × ℕ
    allocL k cs f a = if checkF k cs loud f (proj₁ a) (proj₂ a) then a else fallback k f

    allocQ : ℕ → ℕ → ((ℕ → Bool) → Quiet) → VFun ℕ → (ℕ → ℕ) × ℕ → (ℕ → ℕ) × ℕ
    allocQ k cs Q f a =
      if checkF k cs (Q (λ n → proj₁ a n <ᵇ k)) f (proj₁ a) (proj₂ a) then a else allocL k cs f (allocF k cs loud f)
