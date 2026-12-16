-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Compile.Alloc (was `VAlloc`, T4b) — plan 0.159 R3 (D524 (3)): ★ THE ALLOCATOR (generic,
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

open import Data.Nat using (ℕ; zero; suc; _+_; _⊔_; _⊓_; _≡ᵇ_; _≤ᵇ_; _<ᵇ_)
open import Data.Bool using (Bool; true; false; not; if_then_else_; _∧_; _∨_)
open import Data.Bool.ListAction using (any)
open import Data.List using (List; []; _∷_; _++_; length; filterᵇ; foldr; map; concatMap; upTo)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Maybe using (Maybe; just; nothing; maybe′)
open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.VCode.Compile.Alloc (fmt : TargetNum) where

open import Once.LinCore.VCode.Syntax fmt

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
useI (vfreec f l k)     = f ∷ l ∷ []
useI (vpush s)          = s ∷ []
useI (vpop d)           = []
useI (vpushz p k)       = p ∷ []
useI (vtake d k)        = []
useI (vgive s k)        = s ∷ []
useI (vbump d k)        = []
useI (vbumpt d k)       = []
useI vfits              = []
useI (vroom n)          = []
useI (vkeep s)          = s ∷ []
useI (vcallt f as rs)   = as
useI (vlit d v)         = []
useI (vtag d t)         = []
useI (vcode d ℓ)        = []
useI (vop s as rs)      = as
useI (vnz d s)          = s ∷ []
useI (vz d s)           = s ∷ []
useI (vcall f as rs)    = as
useI (vcallc c w as rs) = c ∷ as

defI (vmov d s)         = d ∷ []
defI (vld d p k)        = d ∷ []
defI (vst p k s)        = []
defI (vaddr d p k)      = d ∷ []
defI (valloc d k)       = d ∷ []
defI (vfree p k)        = []
defI (vfreec f l k)     = []
defI (vpush s)          = []
defI (vpop d)           = d ∷ []
defI (vpushz p k)       = []
defI (vtake d k)        = d ∷ []
defI (vgive s k)        = []
defI (vbump d k)        = d ∷ []
defI (vbumpt d k)       = d ∷ []
defI vfits              = []
defI (vroom n)          = []
defI (vkeep s)          = []
defI (vcallt f as rs)   = rs
defI (vlit d v)         = d ∷ []
defI (vtag d t)         = d ∷ []
defI (vcode d ℓ)        = d ∷ []
defI (vop s as rs)      = rs
defI (vnz d s)          = d ∷ []
defI (vz d s)           = d ∷ []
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

-- ★ whether the op a code starts with is computed in line on every path of the emitter (`Emit.quiet`), given the
-- instruction before it (its literal operand's, where that is the op's immediate): such an op writes its result
-- and nothing else a name can be in, so the names live across it may stay in any register. The rest are the arch
-- blocks and the external calls, which write the caller-saved block
Quiet : Set
Quiet = Maybe (VIns ℕ) → VCode ℕ → Bool

loud : Quiet
loud _ _ = false

module Walk (Q : Quiet) (LI : ℕ → List ℕ) (P : ℕ → List ℕ) where
  -- a jump's live names: its arguments, and what is live through the target's head
  jlive : ℕ → List ℕ → List ℕ
  jlive l as = unionN as (minusN (LI l) (P l))

  -- ★ D537: the names live across a call (live after it, not its results). The register file is
  -- global and a callee writes it (D534 (3)), so these stay out of registers
  atCall : VIns ℕ → List ℕ → List ℕ
  atCall (vcall f as rs)    out = minusN out rs
  atCall (vcallt f as rs)   out = minusN out rs
  atCall (vcallc x w as rs) out = minusN out rs
  {-# CATCHALL #-}
  atCall j                  out = []

  -- ★ plan 0.166 (D785): the names live across a SigOp (live after it, not its results). A SigOp's code (an
  -- arith block, an external call, an inline op) may write the arch's caller-saved block, so these stay above it
  -- (`Check.checkG`'s bound)
  -- (`q`: an op computed in line, which does not)
  atSig : Bool → VIns ℕ → List ℕ → List ℕ
  atSig false (vop s as rs) out = minusN out rs
  {-# CATCHALL #-}
  atSig q     j             out = []

  -- (one backward pass: the live-in names, the conflicts, the names live across a call. The rest's
  -- result is a function's ARGUMENT, so it is computed once: an Agda `let` is substituted, and
  -- MAlonzo then evaluates the walk of the rest at each use, exponential in the code's length)
  walkI : Bool → VIns ℕ → List ℕ × Edges × List ℕ × List ℕ → List ℕ × Edges × List ℕ × List ℕ
  walkI q i (out , es , cr , xr) =
    unionN (useI i) (minusN out (defI i))
    , pairs (defI i) (minusN out (copyOf i)) ++ pairs (defI i) (defI i) ++ es
    , unionN (atCall i out) cr
    , unionN (atSig q i out) xr

  -- (`q`: whether the code's first instruction is an op computed in line)
  walkQ : Bool → VCode ℕ → List ℕ × Edges × List ℕ × List ℕ
  walkQ q (i ⨾ c)             = walkI q i (walkQ (Q (just i) c) c)
  walkQ q (jmp l as)          = jlive l as , [] , [] , []
  walkQ q (brt t l₀ a₀ l₁ a₁) = unionN (t ∷ []) (unionN (jlive l₀ a₀) (jlive l₁ a₁)) , [] , [] , []
  walkQ q (ret xs)            = xs , [] , [] , []
  walkQ q leave               = [] , [] , [] , []

  walk3 : VCode ℕ → List ℕ × Edges × List ℕ × List ℕ
  walk3 c = walkQ (Q nothing c) c

  walk : VCode ℕ → List ℕ × Edges
  walk c = liveOf (walk3 c)
    where
      liveOf : List ℕ × Edges × List ℕ × List ℕ → List ℕ × Edges
      liveOf (lv , es , _) = lv , es

  cross : VCode ℕ → List ℕ
  cross c = proj₁ (proj₂ (proj₂ (walk3 c)))

  xcross : VCode ℕ → List ℕ
  xcross c = proj₂ (proj₂ (proj₂ (walk3 c)))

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

-- two rounds' live-in lists equal (named: the convergence proof, `VCode.Check.LivenessConverges`, reads them)
eqN : List ℕ → List ℕ → Bool
eqN []       []       = true
eqN (x ∷ xs) (y ∷ ys) = (x ≡ᵇ y) ∧ eqN xs ys
eqN []       (_ ∷ _)  = false
eqN (_ ∷ _)  []       = false

eqL : List (List ℕ) → List (List ℕ) → Bool
eqL []       []       = true
eqL (x ∷ xs) (y ∷ ys) = eqN x y ∧ eqL xs ys
eqL []       (_ ∷ _)  = false
eqL (_ ∷ _)  []       = false

-- ★ the blocks' live-in names, by rounds over the blocks (each round only adds names; `n` rounds
-- reach the loops' nesting)
liveIns : List (VBlock ℕ) → ℕ → List (List ℕ) → List (List ℕ)
liveIns bs zero    lis = lis
liveIns bs (suc n) lis = nextOr bs n lis (map (λ b → proj₁ (Walk.walk loud (lookupL lis) (paramsOf bs) (VBlock.body b))) bs)
  where
    -- (a round that changed nothing ends the rounds: the rest would repeat it)
    nextOr : List (VBlock ℕ) → ℕ → List (List ℕ) → List (List ℕ) → List (List ℕ)
    nextOr bs n old new = if eqL old new then new else liveIns bs n new

------------------------------------------------------------------------
-- ★ A FUNCTION'S CONFLICTS AND MOVES
------------------------------------------------------------------------

-- a copy as a move; an op's first operand and its one result too (the target's two-address form writes
-- the result over the first operand: a loop's accumulator stays in its register through the round)
copyPair : VIns ℕ → Edges
copyPair (vmov d s)                    = (d , s) ∷ []
copyPair (vop s (a ∷ as) (r ∷ []))     = (r , a) ∷ []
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
    xcross : List ℕ    -- plan 0.166 (D785): live across a SigOp

-- the blocks' conflicts (a block's parameters with what is live at its head), moves, names
blkG : (ℕ → List ℕ) → (ℕ → List ℕ) → ℕ → List (VBlock ℕ) → Edges × Edges × List ℕ
blkG LI P l []       = [] , [] , []
blkG LI P l (b ∷ bs) = blkStep LI P l b (Walk.walk loud LI P (VBlock.body b)) (blkG LI P (suc l) bs)
  where
    -- (the block's walk and the rest's result as arguments: each computed once)
    blkStep : (ℕ → List ℕ) → (ℕ → List ℕ) → ℕ → VBlock ℕ → List ℕ × Edges → Edges × Edges × List ℕ
            → Edges × Edges × List ℕ
    blkStep LI P l b (_ , ew) (cs , ms , ns) =
      -- (D627: the parameters pairwise too, so a jump's parallel move has distinct targets)
      pairs (VBlock.params b) (LI l) ++ pairs (VBlock.params b) (VBlock.params b) ++ ew ++ cs
      , movesC P (VBlock.body b) ++ ms
      , unionN (VBlock.params b) (unionN (namesC (VBlock.body b)) ns)

-- a function's blocks' live-in names: the rounds' result (`VCode.Compile.Check` checks it is a fixpoint, so nothing
-- rests on the number of rounds)
livesF : VFun ℕ → List (List ℕ)
livesF f = let bs = VFun.blocks f in liveIns bs (suc (suc (length bs + length bs))) (map (λ _ → []) bs)

-- (`Q`: the ops computed in line, which the names live across them do not mind)
graphOf : Quiet → VFun ℕ → Graph
graphOf Q f = graphL f (livesF f)
  where
    -- (each intermediate a function's argument, computed once: see `Walk.walkI`)
    graphW : VFun ℕ → (ℕ → List ℕ) → (ℕ → List ℕ) → List ℕ × Edges → Edges × Edges × List ℕ → Graph
    graphW f LI P (lE , eE) (cs , ms , ns) =
      graph (unionN (VFun.params f) (unionN (namesC (VFun.entry f)) ns))
            (pairs (VFun.params f) lE ++ pairs (VFun.params f) (VFun.params f) ++ eE ++ cs)
            (movesC P (VFun.entry f) ++ ms)
            (foldr (λ b acc → unionN (Walk.cross loud LI P (VBlock.body b)) acc) (Walk.cross loud LI P (VFun.entry f)) (VFun.blocks f))
            (foldr (λ b acc → unionN (Walk.xcross Q LI P (VBlock.body b)) acc) (Walk.xcross Q LI P (VFun.entry f)) (VFun.blocks f))

    graphP : VFun ℕ → (ℕ → List ℕ) → (ℕ → List ℕ) → Graph
    graphP f LI P = graphW f LI P (Walk.walk loud LI P (VFun.entry f)) (blkG LI P 0 (VFun.blocks f))

    graphL : VFun ℕ → List (List ℕ) → Graph
    graphL f lis = graphP f (lookupL lis) (paramsOf (VFun.blocks f))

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

-- (with no partner's colour to take, a name takes the least register (`< k`) that its conflicts' still-uncoloured
-- move partners do not want, `avoid`, so the register stays free for them; only if every register is avoided or
-- forbidden the least free colour. A loop's next cell, coloured before the loop's sum, no longer takes the register
-- the sum's back-edge partner holds)
pickFree : ℕ → List ℕ → List ℕ → ℕ
pickFree k forb avoid = if leastFree (forb ++ avoid) <ᵇ k then leastFree (forb ++ avoid) else leastFree forb

-- (the first of the colours asked for, `cs`, that is not forbidden, and not a slot's while a register is free: a
-- loop's copy of a name that a call keeps in the frame would else go back to that name's slot)
pick : ℕ → List ℕ → List ℕ → List ℕ → ℕ
pick k forb avoid cs = first (filterᵇ (λ c → c <ᵇ k) cs) (free (pickFree k forb avoid))
  where
    first : List ℕ → ℕ → ℕ
    first []       d = d
    first (c ∷ cs) d = if memN c forb then first cs d else c

    free : ℕ → ℕ
    free d = if d <ᵇ k then d else first cs d

-- the colours that a name's uncoloured conflicts among the back edges' arguments (`ba`, D634) want: their move
-- partners' colours (a move left on a back edge costs the loop a jump as well; elsewhere the greedy order stands)
wantM : Col → Graph → List ℕ → ℕ → List ℕ
wantM cs g ba m = if memN m ba then maybe′ (λ _ → []) (colours cs (ends (Graph.moves g) m)) (colOf cs m) else []

wanted : Col → Graph → List ℕ → ℕ → List ℕ
wanted cs g ba n = concatMap (wantM cs g ba) (ends (Graph.confl g) n)

-- ★ (plan 0.159 C11) THE CONVENTION'S REGISTERS AS WISHES: a call's i-th argument and result, a function's i-th
-- parameter and result are in `Gp i`, so a name that is one of them asks for colour `i`; and so does a name whose
-- word flows into such a name (`flows`: a copy, an op's first operand into its answer, a jump's argument)
wishes : ℕ → List ℕ → Edges
wishes i []       = []
wishes i (n ∷ ns) = (n , i) ∷ wishes (suc i) ns

wishI : VIns ℕ → Edges
wishI (vcall f as rs)    = wishes 0 as ++ wishes 0 rs
wishI (vcallt f as rs)   = wishes 0 as ++ wishes 0 rs
wishI (vcallc x w as rs) = wishes 0 as ++ wishes 0 rs
{-# CATCHALL #-}
wishI i                  = []

wishK : VCode ℕ → Edges
wishK (i ⨾ c)             = wishI i ++ wishK c
wishK (jmp l as)          = []
wishK (brt t l₀ a₀ l₁ a₁) = []
wishK (ret xs)            = wishes 0 xs
wishK leave               = []

-- (from, into)
flowK : (ℕ → List ℕ) → VCode ℕ → Edges
flowK P (i ⨾ c)             = map (λ e → proj₂ e , proj₁ e) (copyPair i) ++ flowK P c
flowK P (jmp l as)          = zipP as (P l)
flowK P (brt t l₀ a₀ l₁ a₁) = zipP a₀ (P l₀) ++ zipP a₁ (P l₁)
flowK P (ret xs)            = []
flowK P leave               = []

from : Edges → ℕ → List ℕ
from []             n = []
from ((a , b) ∷ es) n = if a ≡ᵇ n then b ∷ from es n else from es n

-- (`d`: how many steps on)
wishOf : Edges → Edges → ℕ → ℕ → List ℕ
wishOf W F zero    n = from W n
wishOf W F (suc d) n = from W n ++ concatMap (wishOf W F d) (from F n)

wishF : VFun ℕ → ℕ → List ℕ
wishF f = wishOf (wishes 0 (VFun.params f) ++ wishK (VFun.entry f) ++ concatMap (λ b → wishK (VBlock.body b)) (VFun.blocks f))
                 (flowK (paramsOf (VFun.blocks f)) (VFun.entry f) ++ concatMap (λ b → flowK (paramsOf (VFun.blocks f)) (VBlock.body b)) (VFun.blocks f))
                 3

-- (D537: a name live across a call is not given a register's colour, `< k`; plan 0.166 step 4 (D791): one live
-- across a SigOp not the caller-saved block's, `< sc ⊓ k`, so it takes a kept register, else a slot)
-- (its wishes, `W`, come after the colours of its partners among the loops' names, `lp`: a move kept out of a loop
-- before one kept out of a call; the other partners' last)
colourAll : ℕ → ℕ → Graph → (ℕ → List ℕ) → List ℕ → List ℕ → List ℕ → Col → Col
colourAll k sc g W lp ba []       cs = cs
colourAll k sc g W lp ba (n ∷ ns) cs =
  let forb = colours cs (ends (Graph.confl g) n) ++ (if memN n (Graph.cross g) then upTo k else [])
             ++ (if memN n (Graph.xcross g) then upTo (sc ⊓ k) else [])
      pref = colours cs (filterᵇ (λ m → memN m lp) (ends (Graph.moves g) n)) ++ W n ++ colours cs (ends (Graph.moves g) n)
  in colourAll k sc g W lp ba ns ((n , pick k forb (wanted cs g ba n) pref) ∷ cs)

-- ★ D634: the names a loop's BACK EDGE passes (a jump from block `l` to a block `l′ ≤ l`), coloured
-- first: a loop's carried value takes its parameter's location before a copy can take it, since a
-- move left on a back edge costs the loop its branch's jump as well (the conditional branch cannot go
-- straight back), a copy's only itself
-- (a back edge's jump: its target's parameters, then its arguments). A jump ON to a loop's test laid out after
-- its body (`l < l′`, `l′` branching back to `l` or before it) passes the loop's carried values as well
succsC : VCode ℕ → List ℕ
succsC (i ⨾ c)             = succsC c
succsC (jmp l as)          = l ∷ []
succsC (brt t l₀ a₀ l₁ a₁) = l₀ ∷ l₁ ∷ []
succsC (ret xs)            = []
succsC leave               = []

succsOf : List (VBlock ℕ) → ℕ → List ℕ
succsOf bs l = maybe′ (λ b → succsC (VBlock.body b)) [] (blockAt bs l)

-- (a parameter passed on to itself is no carried value unless the loop writes it (`D`, the names written in the
-- loop's blocks): a loop that only hands it on does not read it, plan 0.159 C11)
passed : List ℕ → List ℕ → List ℕ → Edges
passed D ps as = filterᵇ (λ e → not (proj₁ e ≡ᵇ proj₂ e) ∨ memN (proj₁ e) D) (zipP as ps)

defsC : VCode ℕ → List ℕ
defsC (i ⨾ c) = defI i ++ defsC c
{-# CATCHALL #-}
defsC c       = []

-- (`D a b`: the names written in the blocks `a … b`; an edge on to a loop's test is of the loop from the test's
-- branch back)
defsIn : List (VBlock ℕ) → ℕ → ℕ → List ℕ
defsIn bs a b = go 0 bs
  where
    go : ℕ → List (VBlock ℕ) → List ℕ
    go l []       = []
    go l (c ∷ cs) = (if (a ≤ᵇ l) ∧ (l ≤ᵇ b) then defsC (VBlock.body c) else []) ++ go (suc l) cs

backE : (ℕ → ℕ → List ℕ) → (ℕ → List ℕ) → (ℕ → List ℕ) → ℕ → ℕ → List ℕ → List ℕ × List ℕ
backE D S P l l′ as = if l′ ≤ᵇ l then carried (passed (D l′ l) (P l′) as) else onTo (filterᵇ (λ s → s ≤ᵇ l) (S l′))
  where
    carried : Edges → List ℕ × List ℕ
    carried es = map proj₂ es , map proj₁ es

    onTo : List ℕ → List ℕ × List ℕ
    onTo []       = [] , []
    onTo (s ∷ ss) = carried (passed (D (foldr _⊓_ s ss) l′) (P l′) as)

cat2 : List ℕ × List ℕ → List ℕ × List ℕ → List ℕ × List ℕ
cat2 (a , b) (c , d) = a ++ c , b ++ d

backC : (ℕ → ℕ → List ℕ) → (ℕ → List ℕ) → (ℕ → List ℕ) → ℕ → VCode ℕ → List ℕ × List ℕ
backC D S P l (i ⨾ c)             = backC D S P l c
backC D S P l (jmp l′ as)         = backE D S P l l′ as
backC D S P l (brt t l₀ a₀ l₁ a₁) = cat2 (backE D S P l l₀ a₀) (backE D S P l l₁ a₁)
backC D S P l (ret xs)            = [] , []
backC D S P l leave               = [] , []

backF : (ℕ → ℕ → List ℕ) → (ℕ → List ℕ) → (ℕ → List ℕ) → ℕ → List (VBlock ℕ) → List ℕ × List ℕ
backF D S P l []       = [] , []
backF D S P l (b ∷ bs) = cat2 (backC D S P l (VBlock.body b)) (backF D S P (suc l) bs)

-- the back edges' parameters first, then their arguments, the rest in their order
backFirst : List ℕ × List ℕ → List ℕ → List ℕ
backFirst (bp , ba) ns =
  filterᵇ (λ n → memN n bp) ns ++ filterᵇ (λ n → not (memN n bp) ∧ memN n ba) ns
  ++ filterᵇ (λ n → not (memN n bp) ∧ not (memN n ba)) ns

-- ★ (plan 0.159 C11) A LOOP'S OWN NAMES BEFORE THE NAMES THAT ONLY LIVE THROUGH IT: where they do not all have a
-- register, the one that waits in the frame is a name no round reads (the list's head, kept for the loop's end).
-- A loop is a back edge's blocks, `(l′ , l)` in the order they are laid out; the shortest first, so that an inner
-- loop's names come before its outer loop's
backK : ℕ → VCode ℕ → Edges
backK l (i ⨾ c)             = backK l c
backK l (jmp l′ as)         = if l′ ≤ᵇ l then (l′ , l) ∷ [] else []
backK l (brt t l₀ a₀ l₁ a₁) = (if l₀ ≤ᵇ l then (l₀ , l) ∷ [] else []) ++ (if l₁ ≤ᵇ l then (l₁ , l) ∷ [] else [])
backK l (ret xs)            = []
backK l leave               = []

loopsB : ℕ → List (VBlock ℕ) → Edges
loopsB l []       = []
loopsB l (b ∷ bs) = backK l (VBlock.body b) ++ loopsB (suc l) bs

-- (is `(a , b)` at most as long as `(c , d)`: `b - a ≤ d - c`)
shorter : ℕ × ℕ → ℕ × ℕ → Bool
shorter (a , b) (c , d) = (b + c) ≤ᵇ (d + a)

insertR : ℕ × ℕ → Edges → Edges
insertR r []       = r ∷ []
insertR r (q ∷ qs) = if shorter r q then r ∷ q ∷ qs else q ∷ insertR r qs

-- the names a block's code reads or writes while it stays in the blocks `a … b` (`P`: the blocks' parameters)
module Round (P : ℕ → List ℕ) (a b : ℕ) where
  stay : ℕ → List ℕ → List ℕ
  stay l as = if (a ≤ᵇ l) ∧ (l ≤ᵇ b) then concatMap (λ e → proj₁ e ∷ proj₂ e ∷ []) (passed [] (P l) as) else []

  roundK : VCode ℕ → List ℕ
  roundK (i ⨾ c)             = useI i ++ defI i ++ roundK c
  roundK (jmp l as)          = stay l as
  roundK (brt t l₀ a₀ l₁ a₁) = t ∷ stay l₀ a₀ ++ stay l₁ a₁
  roundK (ret xs)            = []
  roundK leave               = []

  roundB : ℕ → List (VBlock ℕ) → List ℕ
  roundB l []       = []
  roundB l (c ∷ cs) = (if (a ≤ᵇ l) ∧ (l ≤ᵇ b) then roundK (VBlock.body c) else []) ++ roundB (suc l) cs

-- the names `ns`, those of the loops `rs` first, loop by loop, each loop's in their order
loopsFirst : List (VBlock ℕ) → Edges → List ℕ → List ℕ
loopsFirst bs []       ns = ns
loopsFirst bs (r ∷ rs) ns = split (Round.roundB (paramsOf bs) (proj₁ r) (proj₂ r) 0 bs)
  where
    split : List ℕ → List ℕ
    split us = filterᵇ (λ n → memN n us) ns ++ loopsFirst bs rs (filterᵇ (λ n → not (memN n us)) ns)

loopOrder : VFun ℕ → List ℕ → List ℕ
loopOrder f = loopsFirst (VFun.blocks f) (foldr insertR [] (loopsB 0 (VFun.blocks f)))

-- ★ (plan 0.159 C11) the literals just before the op that reads them, coloured LAST: such a literal is the op's
-- immediate wherever the target has one (`Emit.seqC`), and no instruction writes its location, so it takes no
-- register from a name that a loop carries. (It keeps its conflicts: where it is no immediate its location is its own)
litsC : VCode ℕ → List ℕ
litsC (vlit d v ⨾ vop s as rs ⨾ c) = if memN d as then d ∷ litsC c else litsC c
{-# CATCHALL #-}
litsC (i ⨾ c)                      = litsC c
{-# CATCHALL #-}
litsC c                            = []

litsF : VFun ℕ → List ℕ
litsF f = litsC (VFun.entry f) ++ concatMap (λ b → litsC (VBlock.body b)) (VFun.blocks f)

lastOf : List ℕ → List ℕ → List ℕ
lastOf ls ns = filterᵇ (λ n → not (memN n ls)) ns ++ filterᵇ (λ n → memN n ls) ns

-- ★ a function's allocation on a target with `k` registers, the first `sc` of them caller-saved
-- (`RegOps.sig-clob`): each name's location number (`< k` a register), and how many there are
allocF : ℕ → ℕ → Quiet → VFun ℕ → (ℕ → ℕ) × ℕ
allocF k sc Q f = allocG (backF (defsIn (VFun.blocks f)) (succsOf (VFun.blocks f)) (paramsOf (VFun.blocks f)) 0 (VFun.blocks f)) (graphOf Q f)
  where
    -- (the graph and the colouring as arguments: computed once, not per name looked up)
    allocC : Col → (ℕ → ℕ) × ℕ
    allocC cs = (λ n → maybe′ (λ c → c) 0 (colOf cs n)) , foldr (λ p m → suc (proj₂ p) ⊔ m) 0 cs

    allocG : List ℕ × List ℕ → Graph → (ℕ → ℕ) × ℕ
    allocG bk g = allocC (colourAll k sc g (wishF f) (proj₁ bk ++ proj₂ bk) (proj₂ bk) (lastOf (litsF f) (backFirst bk (loopOrder f (Graph.names g)))) [])
