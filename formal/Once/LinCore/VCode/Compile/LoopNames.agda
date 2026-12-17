-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Compile.LoopNames — plan 0.159 C11 (unproved): A LOOP HOLDS IN REGISTERS WHAT A CALL OUTSIDE IT
-- WOULD KEEP IN THE FRAME.
--
-- A callee may write every register, so a name live across a call has a frame slot (D537) wherever it is used; a
-- loop that calls nothing then reads and writes the slot each round (a list built in a loop and read after a call).
-- Here such a name has another name inside the loop: copied in where the loop is entered, copied out where it is
-- left and the loop wrote it. Only where the names that the loop uses fit the target's registers (`k`): one that only
-- lives through it waits in the frame where they do not all fit (`Alloc.loopOrder`).
------------------------------------------------------------------------

open import Data.Nat using (ℕ; suc; _+_; _≤ᵇ_)
open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.VCode.Compile.LoopNames (fmt : TargetNum) (k : ℕ) where

open import Data.Bool using (Bool; true; false; not; _∧_; if_then_else_)
open import Data.Bool.ListAction using (any; all)
open import Data.List using (List; []; _∷_; _++_; length; map; foldr; upTo; filterᵇ; null)
open import Data.Product using (_×_; _,_; proj₁)
open import Once.LinCore.VCode.Syntax fmt
open import Once.LinCore.VCode.Compile.Alloc fmt using (memN; unionN; minusN; namesC; defI; livesF; lookupL; paramsOf; Writes; both; module Walk)
open import Once.LinCore.VCode.Compile.Simplify fmt using (renK; defsK; maxF)
open import Once.LinCore.VCode.Compile.LoopHeads fmt (λ c → c) using (New; new; put; reaches; allSuccs; loopOf; codeAt; callsK)

-- the function's loops that call nothing, each once (`seen`: the blocks of those found)
quietLoops : List (VBlock ℕ) → List (List ℕ) → List ℕ → List ℕ → List (List ℕ)
quietLoops bs rs seen []       = []
quietLoops bs rs seen (l ∷ ls) = if memN l seen then quietLoops bs rs seen ls else here (loopOf rs l)
  where
    here : List ℕ → List (List ℕ)
    here []      = quietLoops bs rs seen ls
    here (m ∷ R) = if any (λ j → callsK (codeAt bs j)) (m ∷ R) then quietLoops bs rs (m ∷ R ++ seen) ls
                   else (m ∷ R) ∷ quietLoops bs rs (m ∷ R ++ seen) ls

-- the names of a function live across a call
calls : Writes
calls _ (vcall f as rs ⨾ c)    = 1
calls _ (vcallt f as rs ⨾ c)   = 1
calls _ (vcallc x w as rs ⨾ c) = 1
{-# CATCHALL #-}
calls _ c                      = 0

crossF : (ℕ → List ℕ) → VFun ℕ → List ℕ
crossF LI f = map proj₁ (foldr (λ b acc → both (Walk.cross calls LI (paramsOf (VFun.blocks f)) (VBlock.body b)) acc)
                               (Walk.cross calls LI (paramsOf (VFun.blocks f)) (VFun.entry f)) (VFun.blocks f))

-- one loop `R`: `N` the names renamed, `D` those of them it writes, `M` above every name
module One (LI P : ℕ → List ℕ) (R N D : List ℕ) (M : ℕ) where

  σ : ℕ → ℕ
  σ n = if memN n N then M + n else n

  -- the names of `xs` live at the head of `l` and not given by the jump
  liveAt : List ℕ → ℕ → List ℕ
  liveAt xs l = filterᵇ (λ n → memN n xs) (minusN (LI l) (P l))

  -- the copies an edge to `l` carries: into the loop, out of it
  entering leaving : ℕ → VCode ℕ → VCode ℕ
  entering l c = if memN l R then foldr (λ n c′ → vmov (σ n) n ⨾ c′) c (liveAt N l) else c
  leaving  l c = if memN l R then c else foldr (λ n c′ → vmov n (σ n) ⨾ c′) c (liveAt D l)

  isJmp : VCode ℕ → Bool
  isJmp (jmp l as) = true
  {-# CATCHALL #-}
  isJmp c          = false

  -- an edge's copies: before a jump, in a block of their own on a branch's side
  side : (ℕ → VCode ℕ → VCode ℕ) → ℕ → List ℕ → New → (ℕ × List ℕ) × New
  side pre l as n = if isJmp (pre l (jmp l as)) then (l , as) , n else at (put (vblock [] (pre l (jmp l as))) n)
    where
      at : ℕ × New → (ℕ × List ℕ) × New
      at (g , n) = (g , []) , n

  edges : (ℕ → VCode ℕ → VCode ℕ) → VCode ℕ → New → VCode ℕ × New
  edges pre (i ⨾ c)             n = on (edges pre c n)
    where
      on : VCode ℕ × New → VCode ℕ × New
      on (c , n) = i ⨾ c , n
  edges pre (jmp l as)          n = pre l (jmp l as) , n
  edges pre (brt t l₀ a₀ l₁ a₁) n = first (side pre l₀ a₀ n)
    where
      second : ℕ → List ℕ → (ℕ × List ℕ) × New → VCode ℕ × New
      second l₀ a₀ ((l₁ , a₁) , n) = brt t l₀ a₀ l₁ a₁ , n
      first : (ℕ × List ℕ) × New → VCode ℕ × New
      first ((l₀ , a₀) , n) = second l₀ a₀ (side pre l₁ a₁ n)
  edges pre (ret xs)            n = ret xs , n
  edges pre leave               n = leave , n

  consB : List ℕ → VCode ℕ → List (VBlock ℕ) × New → List (VBlock ℕ) × New
  consB ps c (bs , n) = vblock ps c ∷ bs , n

  blocks : ℕ → List (VBlock ℕ) → New → List (VBlock ℕ) × New
  blocks l []       n = [] , n
  blocks l (b ∷ bs) n =
    if memN l R then step (map σ (VBlock.params b)) (edges leaving (renK σ (VBlock.body b)) n)
    else step (VBlock.params b) (edges entering (VBlock.body b) n)
    where
      step : List ℕ → VCode ℕ × New → List (VBlock ℕ) × New
      step ps (c , n) = consB ps c (blocks (suc l) bs n)

  fn : VFun ℕ → VFun ℕ
  fn f = start (edges entering (VFun.entry f) (new (length (VFun.blocks f)) []))
    where
      done : VCode ℕ → List (VBlock ℕ) × New → VFun ℕ
      done e (bs , n) = record f { entry = e ; blocks = bs ++ New.nbs n }
      start : VCode ℕ × New → VFun ℕ
      start (e , n) = done e (blocks 0 (VFun.blocks f) n)

namesB defsB : List (VBlock ℕ) → (ℕ → List ℕ) → ℕ → List ℕ
namesB bs P l = unionN (P l) (namesC (codeAt bs l))
defsB  bs P l = unionN (P l) (defsK (codeAt bs l))

-- one loop after the other: the labels of the blocks there before stay, and a new block is in no loop found
splitL : List (List ℕ) → VFun ℕ → VFun ℕ
splitL []       f = f
splitL (R ∷ Rs) f = splitL Rs (at (lookupL (livesF f)) (paramsOf (VFun.blocks f)))
  where
    inR : (ℕ → List ℕ) → List ℕ
    inR g = foldr (λ l acc → unionN (g l) acc) [] R

    -- the names at the head of `l` that the loop uses (`U`)
    want : (ℕ → List ℕ) → (ℕ → List ℕ) → List ℕ → ℕ → List ℕ
    want LI P U l = filterᵇ (λ n → memN n U) (unionN (P l) (LI l))

    go : (ℕ → List ℕ) → (ℕ → List ℕ) → List ℕ → VFun ℕ
    go LI P N =
      if not (null N) ∧ all (λ l → length (want LI P (inR (namesB (VFun.blocks f) P)) l) ≤ᵇ k) R
      then One.fn LI P R N (filterᵇ (λ n → memN n (inR (defsB (VFun.blocks f) P))) N) (suc (maxF f)) f else f

    at : (ℕ → List ℕ) → (ℕ → List ℕ) → VFun ℕ
    at LI P = go LI P (filterᵇ (λ n → memN n (crossF LI f)) (inR (namesB (VFun.blocks f) P)))

-- ★ the pass
namesF : VFun ℕ → VFun ℕ
namesF f = splitL (quietLoops (VFun.blocks f) (reaches allSuccs (VFun.blocks f)) [] (upTo (length (VFun.blocks f)))) f
