-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VAlloc — plan 0.159 R3 (D524 (3)): ★ THE ALLOCATOR (generic,
-- unproved: its output is to be validated by the proved checker, R3).
--
-- Per function: the names live at each point (a backward walk; a block's
-- live-in names by iteration over the blocks), the names a definition may
-- not share a location with (those live after it; a block's parameters
-- and what is live through its head), and a colouring that gives each name
-- a location number, a move's two sides the same one where they may share
-- (a copy `vmov`, a jump's argument and the parameter it binds) — so such a
-- move costs nothing. A target with `k` registers puts colours `< k` in
-- registers and the rest in slots (R4, D537: `--vcode`); a name live across
-- a call is never given a colour `< k` (a callee writes the registers).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _⊔_; _≡ᵇ_)
open import Data.Bool using (Bool; true; false; not; if_then_else_; _∧_)
open import Data.Bool.ListAction using (any)
open import Data.List using (List; []; _∷_; _++_; length; filterᵇ; foldr; map; concatMap; upTo)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Maybe using (Maybe; just; nothing; maybe′)
open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.VAlloc (fmt : TargetNum) where

open import Once.LinCore.VCode fmt

------------------------------------------------------------------------
-- name sets, as lists
------------------------------------------------------------------------

memN : ℕ → List ℕ → Bool
memN x = any (x ≡ᵇ_)

unionN : List ℕ → List ℕ → List ℕ
unionN xs ys = foldr (λ x acc → if memN x acc then acc else x ∷ acc) ys xs

minusN : List ℕ → List ℕ → List ℕ
minusN xs ys = filterᵇ (λ x → not (memN x ys)) xs

------------------------------------------------------------------------
-- what an instruction reads and writes; the copy it is
------------------------------------------------------------------------

useI defI : VIns ℕ → List ℕ
useI (vmov d s)         = s ∷ []
useI (vld d p k)        = p ∷ []
useI (vst p k s)        = p ∷ s ∷ []
useI (vaddr d p k)      = p ∷ []
useI (valloc d k)       = []
useI (vfree p k)        = p ∷ []
useI (vlit d v)         = []
useI (vtag d t)         = []
useI (vcode d ℓ)        = []
useI (vop s as rs)      = as
useI (vnz d s)          = s ∷ []
useI (vcall f as rs)    = as
useI (vcallc c w as rs) = c ∷ as

defI (vmov d s)         = d ∷ []
defI (vld d p k)        = d ∷ []
defI (vst p k s)        = []
defI (vaddr d p k)      = d ∷ []
defI (valloc d k)       = d ∷ []
defI (vfree p k)        = []
defI (vlit d v)         = d ∷ []
defI (vtag d t)         = d ∷ []
defI (vcode d ℓ)        = d ∷ []
defI (vop s as rs)      = rs
defI (vnz d s)          = d ∷ []
defI (vcall f as rs)    = rs
defI (vcallc c w as rs) = rs

-- a copy's source (it may share its destination's location)
copyOf : VIns ℕ → List ℕ
copyOf (vmov d s) = s ∷ []
{-# CATCHALL #-}
copyOf i          = []

------------------------------------------------------------------------
-- ★ LIVENESS AND CONFLICTS, a backward walk: given each block's live-in
-- names and parameters, a code's live-in names and the conflicts in it
------------------------------------------------------------------------

Edges : Set
Edges = List (ℕ × ℕ)

pairs : List ℕ → List ℕ → Edges
pairs xs ys = concatMap (λ x → concatMap (λ y → if x ≡ᵇ y then [] else (x , y) ∷ []) ys) xs

module Walk (LI : ℕ → List ℕ) (P : ℕ → List ℕ) where
  -- a jump's live names: its arguments, and what is live through the target's head
  jlive : ℕ → List ℕ → List ℕ
  jlive l as = unionN as (minusN (LI l) (P l))

  walk : VCode ℕ → List ℕ × Edges
  walk (i ⨾ c) =
    let r = walk c ; out = proj₁ r
    in unionN (useI i) (minusN out (defI i)) , pairs (defI i) (minusN out (copyOf i)) ++ pairs (defI i) (defI i) ++ proj₂ r
  walk (jmp l as)          = jlive l as , []
  walk (brt t l₀ a₀ l₁ a₁) = unionN (t ∷ []) (unionN (jlive l₀ a₀) (jlive l₁ a₁)) , []
  walk (ret xs)            = xs , []
  walk leave               = [] , []

  -- ★ D537: the names live across a call (live after it, not its results). The register file is
  -- global and a callee writes it (D534 (3)), so these stay out of registers
  cross : VCode ℕ → List ℕ
  cross (i ⨾ c) = unionN (atCall i (proj₁ (walk c))) (cross c)
    where
      atCall : VIns ℕ → List ℕ → List ℕ
      atCall (vcall f as rs)    out = minusN out rs
      atCall (vcallc x w as rs) out = minusN out rs
      {-# CATCHALL #-}
      atCall j                  out = []
  cross (jmp l as)          = []
  cross (brt t l₀ a₀ l₁ a₁) = []
  cross (ret xs)            = []
  cross leave               = []

-- a block by index
blockAt : List (VBlock ℕ) → ℕ → Maybe (VBlock ℕ)
blockAt []       l       = nothing
blockAt (b ∷ bs) zero    = just b
blockAt (b ∷ bs) (suc l) = blockAt bs l

lookupL : List (List ℕ) → ℕ → List ℕ
lookupL []       l       = []
lookupL (x ∷ xs) zero    = x
lookupL (x ∷ xs) (suc l) = lookupL xs l

paramsOf : List (VBlock ℕ) → ℕ → List ℕ
paramsOf bs l = maybe′ VBlock.params [] (blockAt bs l)

-- ★ the blocks' live-in names, by rounds over the blocks (each round only adds names; `n` rounds
-- reach the loops' nesting)
liveIns : List (VBlock ℕ) → ℕ → List (List ℕ) → List (List ℕ)
liveIns bs zero    lis = lis
liveIns bs (suc n) lis = liveIns bs n (map (λ b → proj₁ (Walk.walk (lookupL lis) (paramsOf bs) (VBlock.body b))) bs)

------------------------------------------------------------------------
-- ★ A FUNCTION'S CONFLICTS AND MOVES
------------------------------------------------------------------------

-- a copy as a move
copyPair : VIns ℕ → Edges
copyPair (vmov d s) = (d , s) ∷ []
{-# CATCHALL #-}
copyPair i          = []

-- the copies in a code, and a jump's arguments with the parameters they bind
zipP : List ℕ → List ℕ → Edges
zipP (a ∷ as) (p ∷ ps) = (a , p) ∷ zipP as ps
zipP []       ps       = []
zipP (a ∷ as) []       = []

movesC : (ℕ → List ℕ) → VCode ℕ → Edges
movesC P (i ⨾ c)               = copyPair i ++ movesC P c
movesC P (jmp l as)            = zipP as (P l)
movesC P (brt t l₀ a₀ l₁ a₁)   = zipP a₀ (P l₀) ++ zipP a₁ (P l₁)
movesC P (ret xs)              = []
movesC P leave                 = []

namesC : VCode ℕ → List ℕ
namesC (i ⨾ c)             = unionN (useI i) (unionN (defI i) (namesC c))
namesC (jmp l as)          = as
namesC (brt t l₀ a₀ l₁ a₁) = t ∷ a₀ ++ a₁
namesC (ret xs)            = xs
namesC leave               = []

record Graph : Set where
  constructor graph
  field
    names : List ℕ
    confl : Edges
    moves : Edges
    cross : List ℕ     -- D537: live across a call

-- the blocks' conflicts (a block's parameters with what is live at its head), moves, names
blkG : (ℕ → List ℕ) → (ℕ → List ℕ) → ℕ → List (VBlock ℕ) → Edges × Edges × List ℕ
blkG LI P l []       = [] , [] , []
blkG LI P l (b ∷ bs) =
  let w = Walk.walk LI P (VBlock.body b) ; r = blkG LI P (suc l) bs
  in pairs (VBlock.params b) (LI l) ++ proj₂ w ++ proj₁ r
     , movesC P (VBlock.body b) ++ proj₁ (proj₂ r)
     , unionN (VBlock.params b) (unionN (namesC (VBlock.body b)) (proj₂ (proj₂ r)))

-- a function's blocks' live-in names: the rounds' result (`VCheck` checks it is a fixpoint, so nothing
-- rests on the number of rounds)
livesF : VFun ℕ → List (List ℕ)
livesF f = let bs = VFun.blocks f in liveIns bs (suc (suc (length bs + length bs))) (map (λ _ → []) bs)

graphOf : VFun ℕ → Graph
graphOf f =
  let bs  = VFun.blocks f
      lis = livesF f
      LI  = lookupL lis ; P = paramsOf bs
      wE  = Walk.walk LI P (VFun.entry f)
      rb  = blkG LI P 0 bs
  in graph (unionN (VFun.params f) (unionN (namesC (VFun.entry f)) (proj₂ (proj₂ rb))))
           (pairs (VFun.params f) (proj₁ wE) ++ pairs (VFun.params f) (VFun.params f) ++ proj₂ wE ++ proj₁ rb)
           (movesC P (VFun.entry f) ++ proj₁ (proj₂ rb))
           (foldr (λ b acc → unionN (Walk.cross LI P (VBlock.body b)) acc) (Walk.cross LI P (VFun.entry f)) bs)

------------------------------------------------------------------------
-- ★ THE COLOURING: greedy in the names' order, a move's partner's colour first
------------------------------------------------------------------------

Col : Set
Col = List (ℕ × ℕ)

colOf : Col → ℕ → Maybe ℕ
colOf []             n = nothing
colOf ((m , c) ∷ cs) n = if m ≡ᵇ n then just c else colOf cs n

-- the other ends of a node's edges
ends : Edges → ℕ → List ℕ
ends es n = concatMap (λ e → if proj₁ e ≡ᵇ n then proj₂ e ∷ [] else (if proj₂ e ≡ᵇ n then proj₁ e ∷ [] else [])) es

colours : Col → List ℕ → List ℕ
colours cs []       = []
colours cs (n ∷ ns) = maybe′ (λ c → c ∷ colours cs ns) (colours cs ns) (colOf cs n)

leastFree : List ℕ → ℕ
leastFree forb = go 0 (suc (length forb))
  where
    go : ℕ → ℕ → ℕ
    go k zero    = k
    go k (suc f) = if memN k forb then go (suc k) f else k

pick : List ℕ → List ℕ → ℕ
pick forb []       = leastFree forb
pick forb (c ∷ cs) = if memN c forb then pick forb cs else c

-- (D537: a name live across a call is not given a register's colour, `< k`)
colourAll : ℕ → Graph → List ℕ → Col → Col
colourAll k g []       cs = cs
colourAll k g (n ∷ ns) cs =
  let forb = colours cs (ends (Graph.confl g) n) ++ (if memN n (Graph.cross g) then upTo k else [])
      pref = colours cs (ends (Graph.moves g) n)
  in colourAll k g ns ((n , pick forb pref) ∷ cs)

-- ★ a function's allocation on a target with `k` registers: each name's location number (`< k` a
-- register), and how many there are
allocF : ℕ → VFun ℕ → (ℕ → ℕ) × ℕ
allocF k f =
  let g = graphOf f ; cs = colourAll k g (Graph.names g) []
  in (λ n → maybe′ (λ c → c) 0 (colOf cs n)) , foldr (λ p m → suc (proj₂ p) ⊔ m) 0 cs
