-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Compile.AnaLoop — PROTOTYPE (plan 0.159, ana's codegen, the second track; Part A, no proof
-- yet): the function of an ANA, as `bench/cata/hand/build.s`'s loop.
--
-- An ana is the core's `iter` (`Image.Machine.iloop`: `loop {cnt = true}`). Its loop is shaped where it is lowered
-- (`Lower.lowI`'s `loop {cnt = true}`), over the loop's own blocks alone (`anaBlocks`: the head to the round's last
-- block, the exit apart; no other code of the function changes):
--
--   1. a branch on a tag just written is the jump it picks; a block of the loop jumped to from one place is that
--      jump's code (the round one straight code);
--   2. the loop rotated: the head's test copied to the back edge (the test is pure, so its copy keeps the trace);
--   3. the next state written in place (`inPlaceK`): a pure op whose answer's one use is a move into a name, placed
--      at that move and writing the name itself (its operands not written between, the answer read nowhere else),
--      so a state word is updated where it was read last (`n - 1` after the cell's stores: `subq $1, %rcx`), not
--      computed into a fresh name and moved back at the back edge; the emitter's branch then reads the op's flags,
--      the hand's `dec; jnz`. The op's literal (its one use) goes with it, so it stays the op's immediate;
--   4. a block of the loop the head no longer reaches is empty (its label kept);
--   5. a comparison's `Bool` flipped (`flipK`) is the opposite comparison's.
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)
open import Once.LinCore.Core.FlatTypes using (Lit)
open import Data.Nat.Base using (ℕ; suc; zero; _≡ᵇ_; _+_; _*_)

module Once.LinCore.VCode.Compile.AnaLoop (fmt : TargetNum) where

open import Data.Bool.Base using (Bool; true; false; not; _∧_; _∨_; if_then_else_)
open import Data.List.Base using (List; []; _∷_; _++_; map; concatMap)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Once.LinCore.VCode.Syntax fmt
open import Once.LinCore.Core.Syntax fmt using (Sig)
open import Once.LinCore.VCode.Compile.Alloc fmt using (useI; defI; memN; eqL)
import Once.LinCore.VCode.Compile.Simplify
open import Once.CCC.Machine.SMCore using (free-link)
import Data.Bool.ListAction

------------------------------------------------------------------------
-- 3. The next state in place
------------------------------------------------------------------------

usesK : VCode ℕ → List ℕ
usesK = Once.LinCore.VCode.Compile.Simplify.usesK fmt

countN : ℕ → List ℕ → ℕ
countN = Once.LinCore.VCode.Compile.Simplify.countN fmt

pureT : VIns ℕ → Bool
pureT = Once.LinCore.VCode.Compile.Simplify.pureT fmt

anyIn : List ℕ → List ℕ → Bool
anyIn xs ys = Data.List.Base.foldr (λ x b → memN x ys ∨ b) false xs

-- `vop s as [d]` placed at the move `vmov p d` down `c` (the op's answer `d` read there alone), `pre` (its literal) just
-- before it: `just` the code with the op at the move, writing `p`; `nothing` when an instruction before the move writes
-- an operand or reads `d`
preK : List (VIns ℕ) → VCode ℕ → VCode ℕ
preK is c = Data.List.Base.foldr _⨾_ c is

placeAt : List (VIns ℕ) → Sig → List ℕ → ℕ → VCode ℕ → Maybe (VCode ℕ)
placeIn : List (VIns ℕ) → Sig → List ℕ → ℕ → VIns ℕ → VCode ℕ → Maybe (VCode ℕ)
consM   : VIns ℕ → Maybe (VCode ℕ) → Maybe (VCode ℕ)
placeAt pre s as d (i ⨾ c) = placeIn pre s as d i c
{-# CATCHALL #-}
placeAt pre s as d c       = nothing
placeIn pre s as d (vmov p d′) c =
  if d′ ≡ᵇ d then just (preK pre (vop s as (p ∷ []) ⨾ c))
  else (if anyIn (p ∷ []) as ∨ (p ≡ᵇ d) then nothing else consM (vmov p d′) (placeAt pre s as d c))
{-# CATCHALL #-}
placeIn pre s as d i c =
  if anyIn (defI i) as ∨ memN d (useI i) ∨ memN d (defI i) then nothing else consM i (placeAt pre s as d c)
consM i (just c) = just (i ⨾ c)
consM i nothing  = nothing

-- (`us`: every use in the function, so `d`'s one use is the move, the literal's the op)
inPlaceK : List ℕ → VCode ℕ → VCode ℕ
inPlaceV : List ℕ → VIns ℕ → VCode ℕ → VCode ℕ
inPlaceL : ∀ {b} → List ℕ → ℕ → Lit b → VCode ℕ → VCode ℕ
opV      : List ℕ → List (VIns ℕ) → Sig → List ℕ → ℕ → VCode ℕ → VCode ℕ
orK      : List (VIns ℕ) → VIns ℕ → VCode ℕ → Maybe (VCode ℕ) → VCode ℕ
inPlaceK us (i ⨾ c) = inPlaceV us i c
{-# CATCHALL #-}
inPlaceK us c       = c
inPlaceV us (vlit a v) c          = inPlaceL us a v c
inPlaceV us (vop s as (d ∷ [])) c = opV us [] s as d c
{-# CATCHALL #-}
inPlaceV us i c = i ⨾ inPlaceK us c
inPlaceL us a v (vop s as (d ∷ []) ⨾ c) =
  if memN a as ∧ (countN a us ≡ᵇ 1) then opV us (vlit a v ∷ []) s as d c else vlit a v ⨾ opV us [] s as d c
{-# CATCHALL #-}
inPlaceL us a v c = vlit a v ⨾ inPlaceK us c
opV us pre s as d c =
  if pureT (vop s as (d ∷ [])) ∧ (countN d us ≡ᵇ 1)
  then orK pre (vop s as (d ∷ [])) (inPlaceK us c) (placeAt pre s as d (inPlaceK us c))
  else preK pre (vop s as (d ∷ []) ⨾ inPlaceK us c)
orK pre i c (just c′) = c′
orK pre i c nothing   = preK pre (i ⨾ c)

-- 5. a flipped comparison's `Bool` (`Lower.swapL` after `Lower.opCode`: an element `not (i == 0)`): `vnz t a ⨾ vz t′ t`,
-- `t` read there alone, is `vz t′ a` (the zero test of a word's nonzero test is its zero test); the emitter then
-- writes the opposite comparison's tag (`Emit.tagS true`), `cmp; setne; movzbq`, not two compares
flipK : List ℕ → VCode ℕ → VCode ℕ
flipK us (vnz t a ⨾ (vz t′ t″ ⨾ c)) =
  if (t ≡ᵇ t″) ∧ (countN t us ≡ᵇ 1) then vz t′ a ⨾ flipK us c else vnz t a ⨾ flipK us (vz t′ t″ ⨾ c)
{-# CATCHALL #-}
flipK us (i ⨾ c) = i ⨾ flipK us c
{-# CATCHALL #-}
flipK us c       = c

------------------------------------------------------------------------
-- ★ THE LOOP'S OWN BLOCKS (`lowI`'s `loop {cnt = true}`): from the head `h` to the last block the round made, the
-- exit `x` (reserved, not yet filled) apart; labels kept. Each step is over those blocks alone, and changes only those
-- past the head.
------------------------------------------------------------------------

refsK : VCode ℕ → List ℕ
refsK = Once.LinCore.VCode.Compile.Simplify.refsK fmt

bodyAt : List (VBlock ℕ) → ℕ → Maybe (VBlock ℕ)
bodyAt = Once.LinCore.VCode.Compile.Simplify.bodyAt fmt

inR : ℕ → ℕ → ℕ → Bool
inR h x l = (h Data.Nat.Base.≤ᵇ l) ∧ not (l ≡ᵇ x)

-- (the blocks a step may change: past the head — the head is kept as the lowering made it, `Lower.anaSt`; its code
-- still counted, so a block it jumps to stays)
chR : ℕ → ℕ → ℕ → Bool
chR h x l = (h Data.Nat.Base.<ᵇ l) ∧ not (l ≡ᵇ x)

-- `f` at each of the loop's blocks past the head (by label), the rest as they are
mapRi : (ℕ → VBlock ℕ → VBlock ℕ) → ℕ → ℕ → ℕ → List (VBlock ℕ) → List (VBlock ℕ)
mapRi f h x l []       = []
mapRi f h x l (b ∷ bs) = (if chR h x l then f l b else b) ∷ mapRi f h x (suc l) bs

bodiesRi : ℕ → ℕ → ℕ → List (VBlock ℕ) → List (VCode ℕ)
bodiesRi h x l []       = []
bodiesRi h x l (b ∷ bs) = (if inR h x l then VBlock.body b ∷ [] else []) ++ bodiesRi h x (suc l) bs

usesR : ℕ → ℕ → List (VBlock ℕ) → List ℕ
usesR h x bs = concatMap usesK (bodiesRi h x 0 bs)

-- (the entry's jump to the head counted: the head is never inlined)
refsR : ℕ → ℕ → List (VBlock ℕ) → List ℕ
refsR h x bs = h ∷ concatMap refsK (bodiesRi h x 0 bs)

onBody : (VCode ℕ → VCode ℕ) → VBlock ℕ → VBlock ℕ
onBody g b = vblock (VBlock.params b) (g (VBlock.body b))

-- 1. a branch on a tag just written (its one use): the jump it picks
litR : ℕ → ℕ → List (VBlock ℕ) → List (VBlock ℕ)
litR h x bs = mapRi (λ l → onBody (Once.LinCore.VCode.Compile.Simplify.litK fmt (usesR h x bs))) h x 0 bs

-- 1b. a branch on a tag just written, the tag also passed on (`litR` leaves it: not its one use): the jump the tag picks
-- (0 the first), the tag kept only where the jump passes it or the loop reads it elsewhere
pickL : ℕ → ℕ → ℕ → ℕ
pickL c l₀ l₁ = if c ≡ᵇ 0 then l₀ else l₁

pickA : ℕ → List ℕ → List ℕ → List ℕ
pickA c a₀ a₁ = if c ≡ᵇ 0 then a₀ else a₁

tagJ : List ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → VCode ℕ
tagJ us t c l a as =
  if not (memN t a) ∧ (countN t us ≡ᵇ suc (countN t as)) then jmp l a else vtag t c ⨾ jmp l a

pickK : List ℕ → VCode ℕ → VCode ℕ
pickK us (vtag t c ⨾ brt t′ l₀ a₀ l₁ a₁) =
  if t ≡ᵇ t′ then tagJ us t c (pickL c l₀ l₁) (pickA c a₀ a₁) (a₀ ++ a₁) else vtag t c ⨾ brt t′ l₀ a₀ l₁ a₁
{-# CATCHALL #-}
pickK us (i ⨾ c) = i ⨾ pickK us c
{-# CATCHALL #-}
pickK us c       = c

pickR : ℕ → ℕ → List (VBlock ℕ) → List (VBlock ℕ)
pickR h x bs = mapRi (λ l → onBody (pickK (usesR h x bs))) h x 0 bs

-- (4.) a block of the loop the head no longer reaches: empty (its label kept)
reachR : ℕ → List (VBlock ℕ) → List ℕ
reachR h bs = Once.LinCore.VCode.Compile.Simplify.reachN fmt (suc (Data.List.Base.length bs)) bs (h ∷ [])

deadR : ℕ → ℕ → List (VBlock ℕ) → List (VBlock ℕ)
deadR h x bs = let r = reachR h bs in mapRi (λ l b → if memN l r then b else vblock [] leave) h x 0 bs

-- 2. a block of the loop jumped to from one place (not the head, not the exit): its code there, its parameters the
-- jump's arguments (disjoint: the moves' order does not matter)
disjN : List ℕ → List ℕ → Bool
disjN = Once.LinCore.VCode.Compile.Simplify.disjN fmt

movesP : List ℕ → List ℕ → VCode ℕ → VCode ℕ
movesP = Once.LinCore.VCode.Compile.Simplify.movesP fmt

inlJ : ℕ → ℕ → List (VBlock ℕ) → List ℕ → ℕ → ℕ → List ℕ → Maybe (VBlock ℕ) → VCode ℕ
inlJ h x bs rs self l as (just b) =
  if inR h x l ∧ not (l ≡ᵇ h) ∧ not (l ≡ᵇ self) ∧ (countN l rs ≡ᵇ 1) ∧ disjN (VBlock.params b) as
  then movesP (VBlock.params b) as (VBlock.body b) else jmp l as
inlJ h x bs rs self l as nothing = jmp l as

inlK : ℕ → ℕ → List (VBlock ℕ) → List ℕ → ℕ → VCode ℕ → VCode ℕ
inlK h x bs rs self (i ⨾ c)    = i ⨾ inlK h x bs rs self c
inlK h x bs rs self (jmp l as) = inlJ h x bs rs self l as (bodyAt bs l)
{-# CATCHALL #-}
inlK h x bs rs self c          = c

-- (a round inlines over the blocks as they were, those the head no longer reaches emptied first, so their jumps are
-- not counted; the rounds stop when no jump target changes)
targetsR : ℕ → ℕ → List (VBlock ℕ) → List (List ℕ)
targetsR h x bs = map refsK (bodiesRi h x 0 bs)

inlRound : ℕ → ℕ → List (VBlock ℕ) → List (VBlock ℕ)
inlRound h x bs = mapRi (λ l → onBody (inlK h x bs (refsR h x bs) l)) h x 0 bs

inlR : ℕ → ℕ → ℕ → List (VBlock ℕ) → List (VBlock ℕ)
inlNext : ℕ → ℕ → ℕ → List (VBlock ℕ) → List (VBlock ℕ) → List (VBlock ℕ)
inlR zero    h x bs = bs
inlR (suc n) h x bs = inlNext n h x bs (inlRound h x (deadR h x bs))
inlNext n h x bs bs′ =
  if eqL (targetsR h x bs) (targetsR h x bs′) then bs′ else inlR n h x bs′

-- 3. the loop rotated: the head's test (a few pure instructions, then its branch) copied to each back edge, its own
-- names renamed fresh (block `l`'s copy from `fr + l · nd`, `nd` the test's names), so each copy's names are its own
-- (a comparison is fused with its branch only where its answer is read once); the test reads only names and has no events, so its
-- copy keeps the trace
defsK : VCode ℕ → List ℕ
defsK = Once.LinCore.VCode.Compile.Simplify.defsK fmt

testK : ℕ → VCode ℕ → Bool
testK = Once.LinCore.VCode.Compile.Simplify.testK fmt

nd : VCode ℕ → ℕ
nd c = Data.List.Base.length (defsK c)

freshL : ℕ → List ℕ → List ℕ
freshL fr []       = []
freshL fr (d ∷ ds) = fr ∷ freshL (suc fr) ds

renDefs : ℕ → VCode ℕ → VCode ℕ
renDefs fr c =
  Once.LinCore.VCode.Compile.Simplify.renK fmt (Once.LinCore.VCode.Compile.Simplify.zipσ fmt (defsK c) (freshL fr (defsK c))) c

-- (the head's own names read nowhere else in the loop: a jump keeps the environment, so a block could read one)
ownR : List ℕ → VCode ℕ → Bool
ownR us c = Data.List.Base.foldr (λ d b → (countN d us ≡ᵇ countN d (usesK c)) ∧ b) true (defsK c)

backK : ℕ → List ℕ → VCode ℕ → VCode ℕ → VCode ℕ
backK h ps hc (i ⨾ c)    = i ⨾ backK h ps hc c
backK h ps hc (jmp l as) = if (l ≡ᵇ h) ∧ disjN ps as then movesP ps as hc else jmp l as
{-# CATCHALL #-}
backK h ps hc c          = c

rotR : ℕ → ℕ → ℕ → List (VBlock ℕ) → List (VBlock ℕ)
rotH : ℕ → ℕ → ℕ → List (VBlock ℕ) → Maybe (VBlock ℕ) → List (VBlock ℕ)
rotR fr h x bs = rotH fr h x bs (bodyAt bs h)
rotH fr h x bs (just hb) =
  if testK 4 (VBlock.body hb) ∧ ownR (usesR h x bs) (VBlock.body hb)
  then mapRi (λ l → onBody (backK h (VBlock.params hb) (renDefs (fr + l * nd (VBlock.body hb)) (VBlock.body hb)))) h x 0 bs
  else bs
rotH fr h x bs nothing = bs

defsM : Maybe (VBlock ℕ) → List ℕ
defsM (just b) = defsK (VBlock.body b)
defsM nothing  = []

-- ★ the loop's blocks shaped (`fr`: the lowering's next fresh name): the names the copies took, and the blocks
------------------------------------------------------------------------
-- 6. (PROTOTYPE, measured both ways) THE FREE LIST ASKED ONCE: a round that frees nothing and calls nothing leaves an
-- empty free list empty, so its one allocation pops while the list has a block and, at the first empty test, goes on in
-- a copy of the loop whose allocation is the bump alone (`vbump`): gcc's two loops. The copy (the loop's blocks the
-- head reaches) follows the function's blocks, then the allocation's two ways (the bump into the copy, the pop).
------------------------------------------------------------------------

unsafeI : VIns ℕ → Bool
unsafeI (vfree _ _)      = true
unsafeI (vfreec _ _ _)   = true
unsafeI (vgive _ _)      = true
unsafeI (vtake _ _)      = true
unsafeI (vcall _ _ _)    = true
unsafeI (vcallc _ _ _ _) = true
unsafeI (vcallt _ _ _)   = true
{-# CATCHALL #-}
unsafeI _                = false

insK : VCode ℕ → List (VIns ℕ)
insK (i ⨾ c) = i ∷ insK c
{-# CATCHALL #-}
insK c       = []

allocsI : VIns ℕ → List ℕ
allocsI (valloc _ k) = k ∷ []
{-# CATCHALL #-}
allocsI _            = []

bumpK : VCode ℕ → VCode ℕ
bumpK (valloc d k ⨾ c) = vbump d k ⨾ bumpK c
{-# CATCHALL #-}
bumpK (i ⨾ c)          = i ⨾ bumpK c
{-# CATCHALL #-}
bumpK c                = c

-- the allocating block's code: its head taken and tested at the allocation (`m` the bump way, `m + 1` the pop)
splitK : ℕ → VCode ℕ → VCode ℕ
splitK m (valloc d k ⨾ c) = vtake d k ⨾ brt d m [] (suc m) []
{-# CATCHALL #-}
splitK m (i ⨾ c)          = i ⨾ splitK m c
{-# CATCHALL #-}
splitK m c                = c

-- the allocation's name, size and the code after it
afterK : VCode ℕ → Maybe (ℕ × ℕ × VCode ℕ)
afterK (valloc d k ⨾ c) = just (d , k , c)
{-# CATCHALL #-}
afterK (i ⨾ c)          = afterK c
{-# CATCHALL #-}
afterK c                = nothing

-- the loop's block holding the allocation (past the head)
orA : Maybe (ℕ × ℕ × VCode ℕ) → ℕ → Maybe (ℕ × ℕ × ℕ × VCode ℕ) → Maybe (ℕ × ℕ × ℕ × VCode ℕ)
orA (just (d , k , c)) l m = just (l , d , k , c)
orA nothing            l m = m

findA : ℕ → ℕ → ℕ → List (VBlock ℕ) → Maybe (ℕ × ℕ × ℕ × VCode ℕ)
findA h x l []       = nothing
findA h x l (b ∷ bs) = orA (if chR h x l then afterK (VBlock.body b) else nothing) l (findA h x (suc l) bs)

idxN : ℕ → List ℕ → Maybe ℕ
idxN l []       = nothing
idxN l (m ∷ ms) = if l ≡ᵇ m then just 0 else Data.Maybe.Base.map suc (idxN l ms)

-- a label in the copy (`rs`: the copied, from `n` on), any other kept
relabel : ℕ → List ℕ → ℕ → ℕ
relabel n rs l = Data.Maybe.Base.maybe (λ i → n + i) l (idxN l rs)

relK : (ℕ → ℕ) → VCode ℕ → VCode ℕ
relK = Once.LinCore.VCode.Compile.Simplify.relK fmt

-- a duplicated fragment's own temporaries (`ts`: defined once in its block and read only there), renamed from `off`, so
-- each copy's are its own (Emit fuses a literal or a comparison only where its name is read once); the state's names,
-- read past the block (the stop's arm reads them through the environment), are the same in both loops
keepT : List ℕ → VCode ℕ → List ℕ → List ℕ
keepT us c []       = []
keepT us c (d ∷ ds) =
  (if (countN d (defsK c) ≡ᵇ 1) ∧ (countN d us ≡ᵇ countN d (usesK c)) then d ∷ [] else []) ++ keepT us c ds

tempsB : List ℕ → VCode ℕ → List ℕ
tempsB us c = keepT us c (defsK c)

renT : List ℕ → ℕ → VCode ℕ → VCode ℕ
renT ts off c =
  Once.LinCore.VCode.Compile.Simplify.renK fmt (Once.LinCore.VCode.Compile.Simplify.zipσ fmt ts (freshL off ts)) c

copyB : List ℕ → ℕ → ℕ → ℕ → List ℕ → Maybe (VBlock ℕ) → VBlock ℕ
copyB us off n i rs (just b) =
  vblock (VBlock.params b) (relK (relabel n rs) (renT (tempsB us (VBlock.body b)) off (bumpK (VBlock.body b))))
copyB us off n i rs nothing  = vblock [] leave

copies : List ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List (VBlock ℕ) → List (VBlock ℕ)
copies us nN off n rs []       bs = []
copies us nN off n rs (l ∷ ls) bs = copyB us off n l rs (bodyAt bs l) ∷ copies us nN (off + nN) n rs ls bs

twoAt : ℕ → ℕ → ℕ → ℕ → List ℕ → Maybe (ℕ × ℕ × ℕ × VCode ℕ) → List (VBlock ℕ) → ℕ × List (VBlock ℕ)
twoAt nx h x n rs nothing                     bs = nx , bs
twoAt nx h x n rs (just (la , d , k , rest)) bs =
  let m  = n + Data.List.Base.length rs
      us = usesR h x bs
      nN = Data.List.Base.length (concatMap defsK (bodiesRi h x 0 bs))
      tl = tempsB us (preK (valloc d k ∷ []) rest)
      o₀ = suc nx
  in o₀ + suc (Data.List.Base.length rs) * nN
   , mapRi (λ l b → if l ≡ᵇ la then onBody (splitK m) b else b) h x 0 bs
     ++ copies us nN (o₀ + nN) n rs rs bs
     ++ vblock [] (renT tl o₀ (vbump d k ⨾ relK (relabel n rs) rest))
      ∷ vblock [] (vld nx d free-link ⨾ vgive nx k ⨾ rest)
      ∷ []

keepR : ℕ → ℕ → List ℕ → List ℕ
keepR h x []       = []
keepR h x (l ∷ ls) = (if inR h x l then l ∷ [] else []) ++ keepR h x ls

reachFrom : ℕ → List (VBlock ℕ) → List ℕ
reachFrom l bs = Once.LinCore.VCode.Compile.Simplify.reachN fmt (suc (Data.List.Base.length bs)) bs (l ∷ [])

-- the loop's blocks on the allocation's cycle: reached from block `la` and reaching it again (what leaves the loop,
-- the stop's arm, is not copied: the copy jumps there as the original does)
keepC : ℕ → List (VBlock ℕ) → List ℕ → List ℕ
keepC la bs []       = []
keepC la bs (l ∷ ls) = (if memN la (reachFrom l bs) then l ∷ [] else []) ++ keepC la bs ls

bodyM : Maybe (VBlock ℕ) → List (VCode ℕ)
bodyM (just b) = VBlock.body b ∷ []
bodyM nothing  = []

bodiesL : List (VBlock ℕ) → List ℕ → List (VCode ℕ)
bodiesL bs []       = []
bodiesL bs (l ∷ ls) = bodyM (bodyAt bs l) ++ bodiesL bs ls

twoCyc : ℕ → ℕ → ℕ → List (VBlock ℕ) → Maybe (ℕ × ℕ × ℕ × VCode ℕ) → ℕ × List (VBlock ℕ)
twoCyc nx h x bs nothing = nx , bs
twoCyc nx h x bs (just a@(la , _)) =
  let rs = keepC la bs (keepR h x (reachFrom la bs))
      is = concatMap insK (bodiesL bs rs)
  in if not (Data.Bool.ListAction.any unsafeI is) ∧ (Data.List.Base.length (concatMap allocsI is) ≡ᵇ 1)
     then twoAt nx h x (Data.List.Base.length bs) rs (just a) bs
     else nx , bs

twoLoops : ℕ → ℕ → ℕ → List (VBlock ℕ) → ℕ × List (VBlock ℕ)
twoLoops nx h x bs = twoCyc nx h x bs (findA h x 0 bs)

anaBlocks : ℕ → ℕ → ℕ → List (VBlock ℕ) → ℕ × List (VBlock ℕ)
anaBlocks fr h x bs =
  let b₁ = inlR (suc (Data.List.Base.length bs)) h x (litR h x bs)
      b₂ = pickR h x (inlR (suc (Data.List.Base.length bs)) h x (litR h x (rotR fr h x b₁)))
      us = usesR h x b₂
      b₃ = mapRi (λ l → onBody (λ c → flipK us (inPlaceK us c))) h x 0 b₂
  in twoLoops (fr + suc (Data.List.Base.length bs) * Data.List.Base.length (defsM (bodyAt bs h))) h x (deadR h x b₃)
