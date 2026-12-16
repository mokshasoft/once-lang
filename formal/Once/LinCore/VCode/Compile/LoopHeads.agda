-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Compile.LoopHeads — plan 0.159 C3 (the user, 2026-12-16), unproved: A LOOP THAT ALLOCATES
-- OR FREES HOLDS ITS FREE LIST'S HEAD IN A REGISTER (bench/cata/hand/list-common.s, `ALLOC2`/`FREE2`).
--
-- The head of each list the loop uses is a name `h`: taken from the allocator's record where the loop is
-- entered, given back where it is left. In the loop, over ordinary names:
--
--   d := alloc k      brt h zero:F else:U     U: d := h ; h := [d+link] ; → J     F: d := bump k ; → J     J: …
--   free p k          [p+link] := h ; h := p
--   freec f l k       [l+link] := h ; h := f
--
-- A loop is a strongly connected set of the blocks that call no function: no code but its own then uses the lists
-- while it holds them (a SigOp has no Once cell to free). Such a loop may leave for a call and come back, where it is
-- entered at one place only (an unfold's last step): its heads are given back before the call and taken again where the
-- loop starts anew. Where the call is inside a round, the round comes back in its middle, and the loop holds nothing. Lists are told apart by the
-- allocator's class (`cls`), not by the size: `--alloc=pool` has one list for every size.
------------------------------------------------------------------------

open import Data.Nat using (ℕ; zero; suc; _+_; _≡ᵇ_; _≤ᵇ_)
open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.VCode.Compile.LoopHeads (fmt : TargetNum) (cls : ℕ → ℕ) where

open import Data.Bool using (Bool; true; false; not; _∧_; _∨_; if_then_else_)
open import Data.Bool.ListAction using (any)
open import Data.List using (List; []; _∷_; _++_; length; map; foldr; upTo; filterᵇ)
open import Data.Maybe using (Maybe; just; nothing; maybe′)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Once.CCC.Machine.SMCore using (free-link)
open import Once.LinCore.VCode.Syntax fmt
open import Once.LinCore.VCode.Compile.Alloc fmt using (memN; unionN; succsC)
import Once.LinCore.VCode.Compile.Simplify

------------------------------------------------------------------------
-- What a block does to the heap
------------------------------------------------------------------------

-- the lists a code uses
classesK : VCode ℕ → List ℕ
classesK (valloc d k ⨾ c)   = unionN (cls k ∷ []) (classesK c)
classesK (vfree p k ⨾ c)    = unionN (cls k ∷ []) (classesK c)
classesK (vfreec f l k ⨾ c) = unionN (cls k ∷ []) (classesK c)
{-# CATCHALL #-}
classesK (i ⨾ c)            = classesK c
classesK (jmp l as)          = []
classesK (brt t l₀ a₀ l₁ a₁) = []
classesK (ret xs)            = []
classesK leave               = []

callsK : VCode ℕ → Bool
callsK (vcall g as rs ⨾ c)    = true
callsK (vcallt g as rs ⨾ c)   = true
callsK (vcallc x w as rs ⨾ c) = true
{-# CATCHALL #-}
callsK (i ⨾ c)                = callsK c
callsK (jmp l as)          = false
callsK (brt t l₀ a₀ l₁ a₁) = false
callsK (ret xs)            = false
callsK leave               = false

------------------------------------------------------------------------
-- Loops: the blocks that reach each other
------------------------------------------------------------------------

-- the blocks reached from `r`, the blocks `new` still to be looked at (each once: `n` of them at most)
grow : ℕ → (ℕ → List ℕ) → List ℕ → List ℕ → List ℕ
grow zero    S new      r = r
grow (suc n) S []       r = r
grow (suc n) S (l ∷ ls) r = more (filterᵇ (λ m → not (memN m r)) (unionN (S l) []))
  where
    more : List ℕ → List ℕ
    more ms = grow n S (ls ++ ms) (r ++ ms)

-- where a block goes on to, none from one that calls
quietSuccs : VCode ℕ → List ℕ
quietSuccs c = if callsK c then [] else unionN (succsC c) []

-- where a block goes on to
allSuccs : VCode ℕ → List ℕ
allSuccs c = unionN (succsC c) []

-- every block's reach by the edges `S`, past itself
reaches : (VCode ℕ → List ℕ) → List (VBlock ℕ) → List (List ℕ)
reaches S bs = go (map (λ b → S (VBlock.body b)) bs)
  where
    at : List (List ℕ) → ℕ → List ℕ
    at []       l       = []
    at (r ∷ rs) zero    = r
    at (r ∷ rs) (suc l) = at rs l

    go : List (List ℕ) → List (List ℕ)
    go ss = map (λ r → grow (length bs) (at ss) r r) ss

nthL : List (List ℕ) → ℕ → List ℕ
nthL []       l       = []
nthL (r ∷ rs) zero    = r
nthL (r ∷ rs) (suc l) = nthL rs l

-- block `l`'s loop: the blocks it reaches that reach it (none: it is in no loop)
loopOf : List (List ℕ) → ℕ → List ℕ
loopOf rs l = filterᵇ (λ m → memN l (nthL rs m)) (nthL rs l)

-- a loop and the lists it uses
record Loop : Set where
  constructor loop
  field
    body  : List ℕ
    lists : List ℕ

codeAt : List (VBlock ℕ) → ℕ → VCode ℕ
codeAt bs l = maybe′ VBlock.body leave (Once.LinCore.VCode.Compile.Simplify.bodyAt fmt bs l)

mkLoop : List (VBlock ℕ) → List ℕ → Maybe Loop
mkLoop bs R = mk R (foldr (λ l acc → unionN (classesK (codeAt bs l)) acc) [] R)
  where
    mk : List ℕ → List ℕ → Maybe Loop
    mk R []       = nothing
    mk R (c ∷ cs) = just (loop R (c ∷ cs))

-- where the loop `R` is entered, by the function's entry `e` or a block outside it
entered : VCode ℕ → List (VBlock ℕ) → List ℕ → List ℕ
entered e bs R = foldr (λ l acc → if memN l R then acc else unionN (into (codeAt bs l)) acc) (unionN (into e) []) (upTo (length bs))
  where
    into : VCode ℕ → List ℕ
    into c = filterᵇ (λ m → memN m R) (succsC c)

-- whether the loop `R` may hold its heads: no call in the blocks that reach it and that it reaches (`full`), or entered
-- at one place
holds : List (VBlock ℕ) → List ℕ → List ℕ → Bool
holds bs full en = not (any (λ l → callsK (codeAt bs l)) full) ∨ (length en ≤ᵇ 1)

-- the function's loops to rewrite, each once (`seen`: the blocks of those found; `rs`, `fs`: the blocks' reach through
-- those that call nothing, and through all)
loopsFrom : VCode ℕ → List (VBlock ℕ) → List (List ℕ) → List (List ℕ) → List ℕ → List ℕ → List Loop
loopsFrom e bs rs fs seen []       = []
loopsFrom e bs rs fs seen (l ∷ ls) = if memN l seen then loopsFrom e bs rs fs seen ls else here (loopOf rs l)
  where
    add : List ℕ → Maybe Loop → List Loop
    add R (just lp) = lp ∷ loopsFrom e bs rs fs (R ++ seen) ls
    add R nothing   = loopsFrom e bs rs fs (R ++ seen) ls
    here : List ℕ → List Loop
    here R = add R (if holds bs (loopOf fs l) (entered e bs R) then mkLoop bs R else nothing)

------------------------------------------------------------------------
-- The rewrite of one loop: `h₀ + c` the head of list `c`
------------------------------------------------------------------------

-- new blocks, the first of them at label `nl`
record New : Set where
  constructor new
  field
    nl  : ℕ
    nbs : List (VBlock ℕ)

put : VBlock ℕ → New → ℕ × New
put b (new nl nbs) = nl , new (suc nl) (nbs ++ b ∷ [])

-- (plan 0.159 C4) whether a code pushes: its fresh blocks are then asked of the stack pointer (`vbumpt`), and the frontier
-- of the limit once, where the loop is left (`vfits`)
pushesK : VCode ℕ → Bool
pushesK (vpush s ⨾ c)        = true
pushesK (vkeep s ⨾ c)        = true
pushesK (vpushz p k ⨾ c)     = true
{-# CATCHALL #-}
pushesK (i ⨾ c)              = pushesK c
pushesK (jmp l as)           = false
pushesK (brt t l₀ a₀ l₁ a₁)  = false
pushesK (ret xs)             = false
pushesK leave                = false

-- whether a code allocates
allocsK : VCode ℕ → Bool
allocsK (valloc d k ⨾ c)     = true
{-# CATCHALL #-}
allocsK (i ⨾ c)              = allocsK c
allocsK (jmp l as)           = false
allocsK (brt t l₀ a₀ l₁ a₁)  = false
allocsK (ret xs)             = false
allocsK leave                = false

module One (top : Bool) (h₀ : ℕ) (R : List ℕ) (lists : List ℕ) where

  hd : ℕ → ℕ
  hd k = h₀ + cls k

  takes gives : VCode ℕ → VCode ℕ
  takes c = foldr (λ l c′ → vtake (h₀ + l) l ⨾ c′) c lists
  gives c = foldr (λ l c′ → vgive (h₀ + l) l ⨾ c′) (if top then vfits ⨾ c else c) lists

  fresh : ℕ → ℕ → VIns ℕ
  fresh d k = if top then vbumpt d k else vbump d k

  -- ★ the loop's own code: each allocation and free over the heads; the code after an allocation a block of its own
  inK : VCode ℕ → New → VCode ℕ × New
  inI : VIns ℕ → VCode ℕ × New → VCode ℕ × New
  inI (valloc d k) (c , n) = splitJ (put (vblock [] c) n)
    where
      splitF : ℕ → ℕ × New → VCode ℕ × New
      splitF U (F , n) = brt (hd k) F [] U [] , n
      splitU : ℕ → ℕ × New → VCode ℕ × New
      splitU J (U , n) = splitF U (put (vblock [] (fresh d k ⨾ jmp J [])) n)
      splitJ : ℕ × New → VCode ℕ × New
      splitJ (J , n) = splitU J (put (vblock [] (vmov d (hd k) ⨾ vld (hd k) d free-link ⨾ jmp J [])) n)
  inI (vfree p k)    (c , n) = vst p free-link (hd k) ⨾ vmov (hd k) p ⨾ c , n
  inI (vfreec f l k) (c , n) = vst l free-link (hd k) ⨾ vmov (hd k) f ⨾ c , n
  {-# CATCHALL #-}
  inI i              (c , n) = i ⨾ c , n
  -- (an edge out of the loop gives the heads back, in a block of its own where the code branches)
  outE : ℕ → List ℕ → New → (ℕ × List ℕ) × New
  outE l as n = if memN l R then (l , as) , n else at (put (vblock [] (gives (jmp l as))) n)
    where
      at : ℕ × New → (ℕ × List ℕ) × New
      at (g , n) = (g , []) , n
  outB : ℕ → (ℕ × List ℕ) × New → ℕ → List ℕ → VCode ℕ × New
  outB t ((l₀ , a₀) , n) l₁ a₁ = both (outE l₁ a₁ n)
    where
      both : (ℕ × List ℕ) × New → VCode ℕ × New
      both ((l₁ , a₁) , n) = brt t l₀ a₀ l₁ a₁ , n
  inK (i ⨾ c)             n = inI i (inK c n)
  inK (jmp l as)          n = (if memN l R then jmp l as else gives (jmp l as)) , n
  inK (brt t l₀ a₀ l₁ a₁) n = outB t (outE l₀ a₀ n) l₁ a₁
  inK (ret xs)            n = gives (ret xs) , n
  inK leave               n = leave , n

  -- ★ the code outside: an edge into the loop takes the heads
  toE : ℕ → List ℕ → New → (ℕ × List ℕ) × New
  toE l as n = if memN l R then at (put (vblock [] (takes (jmp l as))) n) else (l , as) , n
    where
      at : ℕ × New → (ℕ × List ℕ) × New
      at (g , n) = (g , []) , n
  toB : ℕ → (ℕ × List ℕ) × New → ℕ → List ℕ → VCode ℕ × New
  toB t ((l₀ , a₀) , n) l₁ a₁ = both (toE l₁ a₁ n)
    where
      both : (ℕ × List ℕ) × New → VCode ℕ × New
      both ((l₁ , a₁) , n) = brt t l₀ a₀ l₁ a₁ , n
  toI : VIns ℕ → VCode ℕ × New → VCode ℕ × New
  toI i (c , n) = i ⨾ c , n
  toK : VCode ℕ → New → VCode ℕ × New
  toK (i ⨾ c)             n = toI i (toK c n)
  toK (jmp l as)          n = (if memN l R then takes (jmp l as) else jmp l as) , n
  toK (brt t l₀ a₀ l₁ a₁) n = toB t (toE l₀ a₀ n) l₁ a₁
  toK (ret xs)            n = ret xs , n
  toK leave               n = leave , n

  consB : List ℕ → List (VBlock ℕ) × New → VCode ℕ → List (VBlock ℕ) × New
  consB ps (bs , n) c = (vblock ps c ∷ bs) , n

  -- every block, `l` the first's label
  blocks : ℕ → List (VBlock ℕ) → New → List (VBlock ℕ) × New
  blocks l []       n = [] , n
  blocks l (b ∷ bs) n = step (if memN l R then inK (VBlock.body b) n else toK (VBlock.body b) n)
    where
      step : VCode ℕ × New → List (VBlock ℕ) × New
      step (c , n) = consB (VBlock.params b) (blocks (suc l) bs n) c

  fn : VFun ℕ → VFun ℕ
  fn f = entry (toK (VFun.entry f) (new (length (VFun.blocks f)) []))
    where
      done : VCode ℕ → List (VBlock ℕ) × New → VFun ℕ
      done e (bs , n) = record f { entry = e ; blocks = bs ++ New.nbs n }
      entry : VCode ℕ × New → VFun ℕ
      entry (e , n) = done e (blocks 0 (VFun.blocks f) n)

-- one loop after the other: the labels of the blocks there before stay, and a new block is in no loop found (the
-- blocks an allocation splits off are only of the loop rewritten)
headsL : List Loop → VFun ℕ → VFun ℕ
headsL []               f = f
headsL (loop R ls ∷ lps) f = headsL lps (One.fn (any (λ l → pushesK (codeAt (VFun.blocks f) l)) R ∧ any (λ l → allocsK (codeAt (VFun.blocks f) l)) R) (suc (Once.LinCore.VCode.Compile.Simplify.maxF fmt f)) R ls f)

-- ★ the pass
headsF : VFun ℕ → VFun ℕ
headsF f = headsL (loopsFrom (VFun.entry f) (VFun.blocks f) (reaches quietSuccs (VFun.blocks f))
                             (reaches allSuccs (VFun.blocks f)) [] (upTo (length (VFun.blocks f)))) f
