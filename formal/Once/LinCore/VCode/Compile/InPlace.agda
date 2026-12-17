-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Compile.InPlace — plan 0.159 C12 (the user, 2026-12-17), unproved: AN OWNED LIST'S MAP IN PLACE, FOR
-- ANY ALGEBRA.
--
-- The algebra's step is taken as the code the general lowering gives it (`Lower.lowC`, simplified), not read from a
-- normal form: so it may call, hold a fold, ask any number of tests, or speak to the world. What is asked of that
-- code (`step`): on each of its ways out it makes one cell of the element's own size, links it to the folded tail,
-- touches the tail nowhere else, and returns the cell. Then the element's cell is that cell: neither freed nor
-- allocated, only its changed words written.
--
--   forward  a silent algebra (`CoreOpt.Silent`): one pass, the links left as they are (bench/cata/hand/list-map.s)
--   back     any other: its effects run last element first. Down, the links turned round; back, the step at each cell
--            and its link turned again (bench/cata/hand/list-mape.s)
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.VCode.Compile.InPlace (fmt : TargetNum) where

open import Data.Bool using (Bool; true; false; not; _∧_; _∨_; if_then_else_)
open import Data.List using (List; []; _∷_; _++_; length; map; upTo)
open import Data.Maybe using (Maybe; just; nothing; _>>=_)
import Data.Maybe
open import Data.Nat using (ℕ; zero; suc; _+_; _*_; _≡ᵇ_; _<ᵇ_)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Once.CCC.Machine.SMCore using (free-link)
open import Once.LinCore.VCode.Syntax fmt
open import Once.LinCore.VCode.Compile.Alloc fmt using (useI; defI; memN)
open import Once.LinCore.VCode.Compile.Simplify fmt using (renK; maxF)

-- a list's cell: its link, then its words
link : ℕ
link = 0

meets : List ℕ → List ℕ → Bool
meets []       ys = false
meets (x ∷ xs) ys = memN x ys ∨ meets xs ys

-- the code's labels moved up by `b`
upK : ℕ → VCode ℕ → VCode ℕ
upK b (i ⨾ c)             = i ⨾ upK b c
upK b (jmp l as)          = jmp (b + l) as
upK b (brt t l₀ a₀ l₁ a₁) = brt t (b + l₀) a₀ (b + l₁) a₁
upK b (ret xs)            = ret xs
upK b leave               = leave

------------------------------------------------------------------------
-- 1. ★ The step, in place: `x` the element's cell of `wC` words, `T` the folded tail's name, `c₀` its words' first name
------------------------------------------------------------------------

module InCell (x wC T c₀ : ℕ) where

  -- the name whose cell a way out returns
  root : VCode ℕ → Maybe ℕ
  root (vmov d s ⨾ c) = Data.Maybe.map (λ r → if r ≡ᵇ d then s else r) (root c)
  {-# CATCHALL #-}
  root (i ⨾ c)        = root c
  root (ret (r ∷ [])) = just r
  {-# CATCHALL #-}
  root c              = nothing

  isRoot : Maybe ℕ → ℕ → Bool
  isRoot (just r) d = r ≡ᵇ d
  isRoot nothing  d = false

  -- the element's own word `k`, where it stands
  stays : ℕ → ℕ → Bool
  stays zero    v = false
  stays (suc k) v = (v ≡ᵇ (c₀ + k)) ∧ (suc k <ᵇ wC)

  -- `ts` the tail's names, `rs` the cell's (none before it is made), `lk` whether it is linked; `end` the code after
  go : Maybe ℕ → VCode ℕ → List ℕ → List ℕ → Bool → VCode ℕ → Maybe (VCode ℕ)
  go m end ts rs lk (valloc d k ⨾ c) =
    if isRoot m d then (if k ≡ᵇ wC then go m end ts (d ∷ []) lk c else nothing)
    else (if memN d (ts ++ rs) then nothing else Data.Maybe.map (valloc d k ⨾_) (go m end ts rs lk c))
  go m end ts rs lk (vmov d s ⨾ c) =
    if memN d (ts ++ rs) then nothing
    else (if memN s ts then go m end (d ∷ ts) rs lk c
    else (if memN s rs then go m end ts (d ∷ rs) lk c
    else Data.Maybe.map (vmov d s ⨾_) (go m end ts rs lk c)))
  go m end ts rs lk (vst p k v ⨾ c) =
    if memN v rs then nothing
    else (if memN p rs
          then (if k ≡ᵇ link then (if memN v ts then go m end ts rs true c else nothing)
                else (if memN v ts then nothing
                else (if stays k v then go m end ts rs lk c
                else Data.Maybe.map (vst x k v ⨾_) (go m end ts rs lk c))))
          else (if meets (p ∷ v ∷ []) ts then nothing else Data.Maybe.map (vst p k v ⨾_) (go m end ts rs lk c)))
  {-# CATCHALL #-}
  go m end ts rs lk (i ⨾ c) =
    if meets (useI i ++ defI i) (ts ++ rs) then nothing else Data.Maybe.map (i ⨾_) (go m end ts rs lk c)
  go m end ts rs lk (ret (r ∷ [])) = if memN r rs ∧ lk then just end else nothing
  -- (a block that goes on in another leaves the tail its one name)
  go m end (t ∷ []) [] lk (jmp l as)          = if memN t as then nothing else just (jmp l as)
  go m end (t ∷ []) [] lk (brt b l₀ a₀ l₁ a₁) = if memN t (b ∷ a₀ ++ a₁) then nothing else just (brt b l₀ a₀ l₁ a₁)
  {-# CATCHALL #-}
  go m end ts rs lk c = nothing

  step : VCode ℕ → VCode ℕ → Maybe (VCode ℕ)
  step end c = go (root c) end (T ∷ []) [] false c

  -- does the code end a way out
  outs : VCode ℕ → Bool
  outs (i ⨾ c)  = outs c
  outs (ret xs) = true
  {-# CATCHALL #-}
  outs c        = false

------------------------------------------------------------------------
-- 2. ★ The loops. `nils` the code of the algebra at nil, straight (its answer returned), `cons` at an element: its
-- words `c₀ …`, its folded tail `T`; every name of the two below `fr`
------------------------------------------------------------------------

straight : VFun ℕ → Maybe (VCode ℕ)
straight f = at (VFun.blocks f)
  where
    at : List (VBlock ℕ) → Maybe (VCode ℕ)
    at []       = just (VFun.entry f)
    at (b ∷ bs) = nothing

-- an answer that is the null node (`zs`: the names that hold it)
nullN : List ℕ → VCode ℕ → Bool
nullN zs (vtag t 0 ⨾ c)  = nullN (t ∷ zs) c
nullN zs (vmov d s ⨾ c)  = nullN (if memN s zs then d ∷ zs else zs) c
nullN zs (ret (r ∷ []))  = memN r zs
{-# CATCHALL #-}
nullN zs c               = false

null : VCode ℕ → Bool
null = nullN []

module Loops (x wC T c₀ fr : ℕ) (nils : VCode ℕ) (cons : VFun ℕ) where
  open InCell x wC T c₀

  -- the first cell, the last one so far (or, back, the next to do), and one more name
  r m q : ℕ
  r = fr ; m = suc fr ; q = 2 + fr

  Blocks : Set
  Blocks = List (VBlock ℕ)

  -- nil's answer taken by `k`, under names of copy `i`'s own
  nilK : ℕ → (ℕ → VCode ℕ) → VCode ℕ
  nilK i k = by (renK (λ n → if n <ᵇ c₀ then n else (3 + fr) * suc i + n) nils)
    where
      by : VCode ℕ → VCode ℕ
      by (j ⨾ c)        = j ⨾ by c
      by (ret (z ∷ [])) = k z
      {-# CATCHALL #-}
      by c              = c

  loads : VCode ℕ → VCode ℕ
  loads k = Data.List.foldr (λ i c → vld (c₀ + i) x (suc i) ⨾ c) k (upTo (Data.Nat.pred wC))

  -- the step's blocks from label `b` on, after the code `body` of the first; each way out, `end` to the label of
  -- an exit block of its own standing after it (`exit`), so the last round falls into it
  module Laid (b : ℕ) (end : ℕ → VCode ℕ) (exit : ℕ → VCode ℕ) where

    -- where each of the step's blocks stands: an exit block after each that ends a way out
    place : List (VCode ℕ) → ℕ → ℕ → ℕ
    place []       n       p = p
    place (c ∷ cs) zero    p = p
    place (c ∷ cs) (suc n) p = place cs n (if outs c then 2 + p else suc p)

    lay : (ℕ → ℕ) → List (VBlock ℕ) → ℕ → Maybe Blocks
    lay at []                  p = just []
    lay at (vblock ps c ∷ bs) p =
      step (end (suc p)) c >>= λ c′ →
      Data.Maybe.map (λ q → vblock ps (moved (outs c) c′) ∷ (if outs c then vblock [] (exit (suc p)) ∷ q else q))
                     (lay at bs (if outs c then 2 + p else suc p))
      where
        relabel : VCode ℕ → VCode ℕ
        relabel (i ⨾ c)             = i ⨾ relabel c
        relabel (jmp l as)          = jmp (at l) as
        relabel (brt t l₀ a₀ l₁ a₁) = brt t (at l₀) a₀ (at l₁) a₁
        {-# CATCHALL #-}
        relabel c                   = c
        -- (a way out's own jumps are the loop's)
        moved : Bool → VCode ℕ → VCode ℕ
        moved true  c = c
        moved false c = relabel c

    all′ : Maybe Blocks
    all′ = Data.Maybe.map first (lay (λ l → place cs (suc l) b) (vblock [] (VFun.entry cons) ∷ VFun.blocks cons) b)
      where
        cs : List (VCode ℕ)
        cs = VFun.entry cons ∷ map VBlock.body (VFun.blocks cons)
        first : Blocks → Blocks
        first []                 = []
        first (vblock ps c ∷ bs) = vblock ps (loads c) ∷ bs

  -- ★ forward: 0 the first cell kept, 1 nil alone, then the step
  forward : Maybe (VCode ℕ × Blocks)
  forward = Data.Maybe.map (λ bs → brt x 1 [] 0 [] , vblock [] (vmov r x ⨾ jmp 2 []) ∷ vblock [] (nilK 0 (λ z → ret (z ∷ []))) ∷ bs)
                           (Laid.all′ 2 end exit)
    where
      end exit : ℕ → VCode ℕ
      end l  = if null nils then vld x x link ⨾ brt x l [] 2 [] else vmov m x ⨾ vld x x link ⨾ brt x l [] 2 []
      exit l = if null nils then ret (r ∷ []) else nilK l (λ z → vst m link z ⨾ ret (r ∷ []))

  -- ★ back: 0 the first cell's link turned to null, 1 nil alone, 2 down, 3 the last cell reached, then the step, its
  -- folded tail `T`
  back : Maybe (VCode ℕ × Blocks)
  back = Data.Maybe.map (λ bs → brt x 1 [] 0 []
                              , vblock [] (vtag m 0 ⨾ jmp 2 []) ∷ vblock [] (nilK 0 (λ z → ret (z ∷ [])))
                              ∷ vblock [] (vld q x link ⨾ vst x link m ⨾ vmov m x ⨾ vmov x q ⨾ brt x 3 [] 2 [])
                              ∷ vblock [] (nilK 1 (λ z → vmov T z ⨾ vmov x m ⨾ jmp 4 [])) ∷ bs)
                        (Laid.all′ 4 end exit)
    where
      end exit : ℕ → VCode ℕ
      end l  = vld q x link ⨾ vst x link T ⨾ vmov T x ⨾ vmov x q ⨾ brt x l [] 4 []
      exit l = ret (T ∷ [])

  loop : Bool → Maybe (VCode ℕ × Blocks)
  loop true  = forward
  loop false = back
