-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Compile.Simplify — PROTOTYPE (plan 0.159, the build loop): a function's VCode
-- simplified before its allocation.
--
--   1. A branch on a tag just written (its one use) is a jump to the arm the tag picks (L1 at VCode,
--      so the allocator sees the edge that runs; a jump keeps the environment, hence `once`).
--   2. A block jumped to from one place, by a jump (not a branch), from another block, is that jump:
--      its body there, its parameters renamed to the jump's arguments. Rounds, each over the blocks
--      the entry reaches.
--   3. The blocks the entry does not reach are dropped, the labels renumbered in their order (a back
--      edge stays one, D634).
--
-- Its point: a loop's round one straight-line code, so a value may sink past its operands' last
-- other uses (`Sink`) and take an operand's register.
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.VCode.Compile.Simplify (fmt : TargetNum) where

open import Data.Nat using (ℕ; zero; suc; _≡ᵇ_; _<ᵇ_; _+_)
open import Data.Bool using (Bool; true; false; not; _∧_; _∨_; if_then_else_)
open import Data.List using (List; []; _∷_; _++_; map; length; foldr; concatMap)
import Data.Bool.ListAction
open import Data.Maybe using (Maybe; just; nothing; maybe′)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Once.LinCore.VCode.Syntax fmt
open import Once.LinCore.VCode.Compile.Alloc fmt using (useI; defI; memN; eqL)
import Once.LinCore.VCode.Compile.WordSig
open import Once.SigOp.Info using (effect)
open import Once.LinCore.Core.Syntax fmt using (Sig; module Sig)
open import Data.Nat using (_*_; _⊔_)

------------------------------------------------------------------------
-- Names: uses, renaming
------------------------------------------------------------------------

usesK : VCode ℕ → List ℕ
usesK (i ⨾ c)             = useI i ++ usesK c
usesK (jmp l as)          = as
usesK (brt t l₀ a₀ l₁ a₁) = t ∷ a₀ ++ a₁
usesK (ret xs)            = xs
usesK leave               = []

countN : ℕ → List ℕ → ℕ
countN x []       = 0
countN x (y ∷ ys) = (if x ≡ᵇ y then 1 else 0) + countN x ys

renI : (ℕ → ℕ) → VIns ℕ → VIns ℕ
renI σ (vmov d s)         = vmov (σ d) (σ s)
renI σ (vld d p k)        = vld (σ d) (σ p) k
renI σ (vst p k s)        = vst (σ p) k (σ s)
renI σ (vaddr d p k)      = vaddr (σ d) (σ p) k
renI σ (valloc d k)       = valloc (σ d) k
renI σ (vfree p k)        = vfree (σ p) k
renI σ (vlit d v)         = vlit (σ d) v
renI σ (vtag d t)         = vtag (σ d) t
renI σ (vcode d ℓ)        = vcode (σ d) ℓ
renI σ (vop s as rs)      = vop s (map σ as) (map σ rs)
renI σ (vnz d s)          = vnz (σ d) (σ s)
renI σ (vz d s)           = vz (σ d) (σ s)
renI σ (vcall f as rs)    = vcall f (map σ as) (map σ rs)
renI σ (vcallc c w as rs) = vcallc (σ c) w (map σ as) (map σ rs)
renI σ (vfreec f l k)     = vfreec (σ f) (σ l) k
renI σ (vpush s)          = vpush (σ s)
renI σ (vpop d)           = vpop (σ d)
renI σ (vpushz p k)       = vpushz (σ p) k
renI σ (vtake d k)        = vtake (σ d) k
renI σ (vgive s k)        = vgive (σ s) k
renI σ (vbump d k)        = vbump (σ d) k
renI σ (vbumpt d k)       = vbumpt (σ d) k
renI σ vfits              = vfits
renI σ (vroom n)        = vroom n
renI σ (vkeep s)        = vkeep (σ s)
renI σ (vcallt f as rs) = vcallt f (map σ as) (map σ rs)

renK : (ℕ → ℕ) → VCode ℕ → VCode ℕ
renK σ (i ⨾ c)             = renI σ i ⨾ renK σ c
renK σ (jmp l as)          = jmp l (map σ as)
renK σ (brt t l₀ a₀ l₁ a₁) = brt (σ t) l₀ (map σ a₀) l₁ (map σ a₁)
renK σ (ret xs)            = ret (map σ xs)
renK σ leave               = leave

-- parameters to arguments
zipσ : List ℕ → List ℕ → ℕ → ℕ
zipσ (p ∷ ps) (a ∷ as) n = if p ≡ᵇ n then a else zipσ ps as n
zipσ []       as       n = n
zipσ (p ∷ ps) []       n = n

------------------------------------------------------------------------
-- 1. The literal branch
------------------------------------------------------------------------

pickL : ∀ {A : Set} → ℕ → A → A → A
pickL zero    x y = x
pickL (suc _) x y = y

litK  : List ℕ → VCode ℕ → VCode ℕ
litI  : List ℕ → VIns ℕ → VCode ℕ → VCode ℕ
litIf : Bool → VIns ℕ → VCode ℕ → VCode ℕ → VCode ℕ
litK us (i ⨾ c)             = litI us i (litK us c)
litK us (jmp l as)          = jmp l as
litK us (brt t l₀ a₀ l₁ a₁) = brt t l₀ a₀ l₁ a₁
litK us (ret xs)            = ret xs
litK us leave               = leave
litI us (vtag t k) (brt t′ l₀ a₀ l₁ a₁) =
  litIf ((t ≡ᵇ t′) ∧ (countN t us ≡ᵇ 1)) (vtag t k) (brt t′ l₀ a₀ l₁ a₁) (jmp (pickL k l₀ l₁) (pickL k a₀ a₁))
{-# CATCHALL #-}
litI us i c = i ⨾ c
litIf true  i c j = j
litIf false i c j = i ⨾ c

------------------------------------------------------------------------
-- Labels: references, reach
------------------------------------------------------------------------

refsK : VCode ℕ → List ℕ
refsK (i ⨾ c)             = refsK c
refsK (jmp l as)          = l ∷ []
refsK (brt t l₀ a₀ l₁ a₁) = l₀ ∷ l₁ ∷ []
refsK (ret xs)            = []
refsK leave               = []

bodyAt : List (VBlock ℕ) → ℕ → Maybe (VBlock ℕ)
bodyAt []       l       = nothing
bodyAt (b ∷ bs) zero    = just b
bodyAt (b ∷ bs) (suc l) = bodyAt bs l

refsAt : List (VBlock ℕ) → ℕ → List ℕ
refsAt bs l = maybe′ (λ b → refsK (VBlock.body b)) [] (bodyAt bs l)

addNew : List ℕ → List ℕ → List ℕ
addNew []       r = r
addNew (x ∷ xs) r = if memN x r then addNew xs r else addNew xs (x ∷ r)

-- the labels the entry reaches, by `n` rounds (a round that adds none is the last: `addNew` only adds)
reachN : ℕ → List (VBlock ℕ) → List ℕ → List ℕ
reachN zero    bs r = r
reachN (suc n) bs r = more (addNew (concatMap (refsAt bs) r) r)
  where
    more : List ℕ → List ℕ
    more r′ = if length r′ ≡ᵇ length r then r else reachN n bs r′

reach : VCode ℕ → List (VBlock ℕ) → List ℕ
reach e bs = reachN (suc (length bs)) bs (addNew (refsK e) [])

-- every reference from the reached code (with multiplicity)
refsAll : VCode ℕ → List (VBlock ℕ) → List ℕ → List ℕ
refsAll e bs r = refsK e ++ concatMap (refsAt bs) r

------------------------------------------------------------------------
-- 2. A block with one reference, a jump from another block: inlined there
------------------------------------------------------------------------

-- ★ (loop inversion) a TEST block: a few pure instructions, then a branch — copied to every jump to it (a
-- loop's back edge then branches to the body itself; the test reads only names and has no events, so its
-- copy keeps the trace)
pureT : VIns ℕ → Bool
pureT (vlit d v)    = true
pureT (vtag d t)    = true
pureT (vnz d s)     = true
pureT (vz d s)      = true
pureT (vop s as rs) = Once.LinCore.VCode.Compile.WordSig.pureB fmt (effect (Sig.info s))
{-# CATCHALL #-}
pureT i             = false

testK  : ℕ → VCode ℕ → Bool
testK′ : ℕ → VIns ℕ → VCode ℕ → Bool
testK n (i ⨾ c)             = testK′ n i c
testK n (brt t l₀ a₀ l₁ a₁) = true
testK n (jmp l as)          = false
testK n (ret xs)            = false
testK n leave               = false
testK′ zero    i c = false
testK′ (suc n) i c = pureT i ∧ testK n c

defsK : VCode ℕ → List ℕ
defsK (i ⨾ c)             = defI i ++ defsK c
defsK (jmp l as)          = []
defsK (brt t l₀ a₀ l₁ a₁) = []
defsK (ret xs)            = []
defsK leave               = []

-- a test's copy: its parameters the jump's arguments, its own names fresh (from `fr`), so a copy's
-- names are its own (a tag's one use still one)
freshσ : List ℕ → ℕ → List ℕ → List ℕ → ℕ → ℕ
freshσ ds fr ps as n = if memN n ds then n + fr else zipσ ps as n

-- (`M`: above every name of the function; the site's own base `M · (self + 2)`, one jump per block)
-- (a test copied only when its own names are read nowhere else: a jump keeps the environment, so a
-- target could read one, and the copy renames them)
ownK : List ℕ → VCode ℕ → Bool
ownK us c = Data.Bool.ListAction.all (λ d → countN d us ≡ᵇ countN d (usesK c)) (defsK c)

-- the jump's binding of the parameters, as moves before the body (a jump keeps the environment, so the
-- body's successors read the parameters by name; disjoint, so the moves' order does not matter)
movesP : List ℕ → List ℕ → VCode ℕ → VCode ℕ
movesP (p ∷ ps) (a ∷ as) c = vmov p a ⨾ movesP ps as c
movesP []       as       c = c
movesP (p ∷ ps) []       c = c

disjN : List ℕ → List ℕ → Bool
disjN ps as = Data.Bool.ListAction.all (λ a → not (memN a ps)) as

inlJ : ℕ → List ℕ → List (VBlock ℕ) → List ℕ → ℕ → ℕ → List ℕ → Maybe (VBlock ℕ) → VCode ℕ
inlJ M us bs rs self l as (just b) =
  if disjN (VBlock.params b) as ∧ testK 4 (VBlock.body b) ∧ ownK us (VBlock.body b)
  then movesP (VBlock.params b) as (renK (freshσ (defsK (VBlock.body b)) (M * suc (suc self)) [] []) (VBlock.body b))
  else (if disjN (VBlock.params b) as ∧ (countN l rs ≡ᵇ 1) ∧ not (l ≡ᵇ self) then movesP (VBlock.params b) as (VBlock.body b) else jmp l as)
inlJ M us bs rs self l as nothing  = jmp l as

inlK : ℕ → List ℕ → List (VBlock ℕ) → List ℕ → ℕ → VCode ℕ → VCode ℕ
inlK M us bs rs self (i ⨾ c)             = i ⨾ inlK M us bs rs self c
inlK M us bs rs self (jmp l as)          = inlJ M us bs rs self l as (bodyAt bs l)
inlK M us bs rs self (brt t l₀ a₀ l₁ a₁) = brt t l₀ a₀ l₁ a₁
inlK M us bs rs self (ret xs)            = ret xs
inlK M us bs rs self leave               = leave

-- (each reached block inlined into, at its own label; an unreached one kept as it is)
inlBs : ℕ → List ℕ → List (VBlock ℕ) → List ℕ → List ℕ → ℕ → List (VBlock ℕ) → List (VBlock ℕ)
inlBs M us bs rs r l []       = []
inlBs M us bs rs r l (b ∷ cs) =
  (if memN l r then vblock (VBlock.params b) (inlK M us bs rs l (VBlock.body b)) else b) ∷ inlBs M us bs rs r (suc l) cs

-- one round, over the reach and references computed once
roundU : ℕ → VCode ℕ → List (VBlock ℕ) → List ℕ → List ℕ → List ℕ → VCode ℕ × List (VBlock ℕ)
roundU M e bs r rs us = inlK M us bs rs (length bs) e , inlBs M us bs rs r 0 bs

roundRs : ℕ → VCode ℕ → List (VBlock ℕ) → List ℕ → List ℕ → VCode ℕ × List (VBlock ℕ)
roundRs M e bs r rs = roundU M e bs r rs (usesK e ++ concatMap (λ b → usesK (VBlock.body b)) bs)

roundR : ℕ → VCode ℕ → List (VBlock ℕ) → List ℕ → VCode ℕ × List (VBlock ℕ)
roundR M e bs r = roundRs M e bs r (refsAll e bs r)


------------------------------------------------------------------------
-- 2b. Known tags threaded (PROTOTYPE, cata roadmap step 3, M-Tag): a name's zero-ness known from a
-- `vtag` or a move of a known name, or from the edge a branch took (its first label: the tag 0), carried
-- into a block with ONE reference (the edge's facts, its parameters bound to the edge's arguments); a
-- branch on a known name is a jump to the arm it picks. (A jump keeps the environment, so a fact on a name
-- holds in the target until the name is written.)
------------------------------------------------------------------------

Facts : Set
Facts = List (ℕ × Bool)

lookF : ℕ → Facts → Maybe Bool
lookF n []             = nothing
lookF n ((m , z) ∷ fs) = if n ≡ᵇ m then just z else lookF n fs

killF : ℕ → Facts → Facts
killF n []             = []
killF n ((m , z) ∷ fs) = if n ≡ᵇ m then killF n fs else (m , z) ∷ killF n fs

killsF : List ℕ → Facts → Facts
killsF []       fs = fs
killsF (d ∷ ds) fs = killsF ds (killF d fs)

setF : ℕ → Maybe Bool → Facts → Facts
setF d (just z) fs = (d , z) ∷ killF d fs
setF d nothing  fs = killF d fs

stepF : VIns ℕ → Facts → Facts
stepF (vtag d t) fs = setF d (just (t ≡ᵇ 0)) fs
stepF (vmov d s) fs = setF d (lookF s fs) fs
{-# CATCHALL #-}
stepF i          fs = killsF (defI i) fs

-- the parameters bound to the arguments (all at once: the facts read before any is written)
bindF : List ℕ → List ℕ → Facts → Facts → Facts
bindF (p ∷ ps) (a ∷ as) fs0 fs = bindF ps as fs0 (setF p (lookF a fs0) fs)
bindF []       as       fs0 fs = fs
bindF (p ∷ ps) []       fs0 fs = fs

bindAll : List ℕ → List ℕ → Facts → Facts
bindAll ps as fs = bindF ps as fs (killsF ps fs)

-- the facts a code passes along its edge to `l` (whose parameters are `ps`)
edgeF : ℕ → List ℕ → VCode ℕ → Facts → Facts
edgeF l ps (i ⨾ c)             fs = edgeF l ps c (stepF i fs)
edgeF l ps (jmp l′ as)         fs = if l ≡ᵇ l′ then bindAll ps as fs else []
edgeF l ps (brt t l₀ a₀ l₁ a₁) fs =
  if l ≡ᵇ l₀ then bindAll ps a₀ (setF t (just true) fs) else (if l ≡ᵇ l₁ then bindAll ps a₁ (setF t (just false) fs) else [])
edgeF l ps (ret xs)            fs = []
edgeF l ps leave               fs = []

-- the block that refers to `l` (its index), if one does
predIx : ℕ → ℕ → List (VBlock ℕ) → Maybe ℕ
predIx l a []       = nothing
predIx l a (b ∷ bs) = if memN l (refsK (VBlock.body b)) then just a else predIx l (suc a) bs

-- the facts at block `l`'s start (`rs`: every reference from the reached code; by `n` steps back)
factsIn  : ℕ → VCode ℕ → List (VBlock ℕ) → List ℕ → ℕ → Facts
factsAt  : ℕ → VCode ℕ → List (VBlock ℕ) → List ℕ → ℕ → List ℕ → Facts
factsPre : ℕ → VCode ℕ → List (VBlock ℕ) → List ℕ → ℕ → List ℕ → Maybe ℕ → Facts
factsIn zero    e bs rs l = []
factsIn (suc n) e bs rs l =
  if countN l rs ≡ᵇ 1 then factsAt n e bs rs l (maybe′ VBlock.params [] (bodyAt bs l)) else []
factsAt n e bs rs l ps =
  if memN l (refsK e) then edgeF l ps e [] else factsPre n e bs rs l ps (predIx l 0 bs)
factsPre n e bs rs l ps (just a) = maybe′ (λ b → edgeF l ps (VBlock.body b) (factsIn n e bs rs a)) [] (bodyAt bs a)
factsPre n e bs rs l ps nothing  = []

-- a code, its branches on known names jumps
thrK : Facts → VCode ℕ → VCode ℕ
thrB : Maybe Bool → ℕ → ℕ → List ℕ → ℕ → List ℕ → VCode ℕ
thrK fs (i ⨾ c)             = i ⨾ thrK (stepF i fs) c
thrK fs (jmp l as)          = jmp l as
thrK fs (brt t l₀ a₀ l₁ a₁) = thrB (lookF t fs) t l₀ a₀ l₁ a₁
thrK fs (ret xs)            = ret xs
thrK fs leave               = leave
thrB (just true)  t l₀ a₀ l₁ a₁ = jmp l₀ a₀
thrB (just false) t l₀ a₀ l₁ a₁ = jmp l₁ a₁
thrB nothing      t l₀ a₀ l₁ a₁ = brt t l₀ a₀ l₁ a₁

thrBs : VCode ℕ → List (VBlock ℕ) → List ℕ → List ℕ → ℕ → List (VBlock ℕ) → List (VBlock ℕ)
thrBs e bs rs r l []       = []
thrBs e bs rs r l (b ∷ cs) =
  (if memN l r then vblock (VBlock.params b) (thrK (factsIn 4 e bs rs l) (VBlock.body b)) else b) ∷ thrBs e bs rs r (suc l) cs

thrR : VCode ℕ → List (VBlock ℕ) → List ℕ → VCode ℕ × List (VBlock ℕ)
thrR e bs r = thrK [] e , thrBs e bs (refsAll e bs r) r 0 bs

thrEB : VCode ℕ × List (VBlock ℕ) → VCode ℕ × List (VBlock ℕ)
thrEB eb = thrR (proj₁ eb) (proj₂ eb) (reach (proj₁ eb) (proj₂ eb))

-- the rounds: inlining, then threading (each opens the other's chances)
-- (a round changes a code only at its jump, to one with other targets: the round that changes no code's targets
-- changes nothing, and is the last)
targets : VCode ℕ × List (VBlock ℕ) → List (List ℕ)
targets (e , bs) = refsK e ∷ map (λ b → refsK (VBlock.body b)) bs

rounds : ℕ → ℕ → VCode ℕ × List (VBlock ℕ) → VCode ℕ × List (VBlock ℕ)
rounds M zero    eb = eb
rounds M (suc n) eb = next (thrEB (roundR M (proj₁ eb) (proj₂ eb) (reach (proj₁ eb) (proj₂ eb))))
  where
    next : VCode ℕ × List (VBlock ℕ) → VCode ℕ × List (VBlock ℕ)
    next eb′ = if eqL (targets eb) (targets eb′) then eb′ else rounds M n eb′

------------------------------------------------------------------------
-- 2b′. Edges specialised (PROTOTYPE, M-Tag across a join): an edge whose facts decide the test that ends
-- its target (a block of a few pure instructions, loads and moves, then a branch) goes to a copy of the
-- target whose branch is the jump it picks. The copy keeps the target's names (a jump keeps the
-- environment: a name is a variable, its successors read it by name), so the copy is the target on that
-- edge. Once, before the rounds (a copy's own jump is not specialised again).
------------------------------------------------------------------------

specT : VIns ℕ → Bool
specT (vld d p k) = true
specT (vmov d s)  = true
{-# CATCHALL #-}
specT i           = pureT i

specOK : ℕ → VCode ℕ → Bool
specOK n (brt t l₀ a₀ l₁ a₁)     = true
specOK zero    (i ⨾ c)          = false
specOK (suc n) (i ⨾ c)          = specT i ∧ specOK n c
{-# CATCHALL #-}
specOK n c                      = false

-- the target's code with its branch decided by the facts, if they decide it
resolveT : Maybe Bool → ℕ → List ℕ → ℕ → List ℕ → Maybe (VCode ℕ)
resolveT (just true)  l₀ a₀ l₁ a₁ = just (jmp l₀ a₀)
resolveT (just false) l₀ a₀ l₁ a₁ = just (jmp l₁ a₁)
resolveT nothing      l₀ a₀ l₁ a₁ = nothing

resolveB : VIns ℕ → Maybe (VCode ℕ) → Maybe (VCode ℕ)
resolveB i (just c) = just (i ⨾ c)
resolveB i nothing  = nothing

resolveK : Facts → VCode ℕ → Maybe (VCode ℕ)
resolveK fs (i ⨾ c)             = resolveB i (resolveK (stepF i fs) c)
resolveK fs (brt t l₀ a₀ l₁ a₁) = resolveT (lookF t fs) l₀ a₀ l₁ a₁
{-# CATCHALL #-}
resolveK fs c = nothing

specIf : Bool → List ℕ → Maybe (VCode ℕ) → Maybe (VBlock ℕ)
specIf true  ps (just c) = just (vblock ps c)
specIf true  ps nothing  = nothing
specIf false ps m        = nothing

-- the copy of the target `b` on an edge with facts `fs` and arguments `as`, if the facts decide its test
specBlk : Facts → List ℕ → Maybe (VBlock ℕ) → Maybe (VBlock ℕ)
specBlk fs as (just b) = specIf (specOK 6 (VBlock.body b)) (VBlock.params b) (resolveK (bindAll (VBlock.params b) as fs) (VBlock.body b))
specBlk fs as nothing  = nothing

-- an edge to `l`: to the next new label `nl` with the copy appended, or unchanged
SpecS : Set
SpecS = List (VBlock ℕ) × ℕ

specE : Maybe (VBlock ℕ) → ℕ → SpecS → ℕ × SpecS
specE (just b) l (nbs , nl) = nl , (nbs ++ b ∷ [] , suc nl)
specE nothing  l st         = l , st

specI : VIns ℕ → VCode ℕ × SpecS → VCode ℕ × SpecS
specI i (c′ , st′) = (i ⨾ c′) , st′

-- a code's edges specialised (`bs`: the blocks; its facts stepped along)
specK : List (VBlock ℕ) → Facts → VCode ℕ → SpecS → VCode ℕ × SpecS
specBr : List (VBlock ℕ) → ℕ → ℕ × SpecS → List ℕ → Facts → ℕ → List ℕ → VCode ℕ × SpecS
specBr2 : ℕ → ℕ → List ℕ → ℕ × SpecS → List ℕ → VCode ℕ × SpecS
specJ : ℕ × SpecS → List ℕ → VCode ℕ × SpecS
specJ (l′ , st) as = jmp l′ as , st
specK bs fs (i ⨾ c) st = specI i (specK bs (stepF i fs) c st)
specK bs fs (brt t l₀ a₀ l₁ a₁) st =
  specBr bs t (specE (specBlk (setF t (just true) fs) a₀ (bodyAt bs l₀)) l₀ st) a₀ (setF t (just false) fs) l₁ a₁
specK bs fs (jmp l as) st = specJ (specE (specBlk fs as (bodyAt bs l)) l st) as
specK bs fs (ret xs) st = ret xs , st
specK bs fs leave st = leave , st
specBr bs t (l₀′ , st) a₀ fs₁ l₁ a₁ = specBr2 t l₀′ a₀ (specE (specBlk fs₁ a₁ (bodyAt bs l₁)) l₁ st) a₁
specBr2 t l₀′ a₀ (l₁′ , st) a₁ = brt t l₀′ a₀ l₁′ a₁ , st

consB : VBlock ℕ → List (VBlock ℕ) × SpecS → List (VBlock ℕ) × SpecS
consB b (bs′ , st) = (b ∷ bs′) , st

-- every block's edges (the new blocks appended after them, in order)
specBs : List (VBlock ℕ) → List (VBlock ℕ) → SpecS → List (VBlock ℕ) × SpecS
specB1 : List (VBlock ℕ) → List (VBlock ℕ) → List ℕ → VCode ℕ × SpecS → List (VBlock ℕ) × SpecS
specBs bs []       st = [] , st
specBs bs (b ∷ cs) st = specB1 bs cs (VBlock.params b) (specK bs [] (VBlock.body b) st)
specB1 bs cs ps (c , st) = consB (vblock ps c) (specBs bs cs st)

specEB2 : VCode ℕ × SpecS → List (VBlock ℕ) → VCode ℕ × List (VBlock ℕ)
specEB3 : VCode ℕ → List (VBlock ℕ) × SpecS → VCode ℕ × List (VBlock ℕ)
specEB2 (e′ , st) bs = specEB3 e′ (specBs bs bs st)
specEB3 e′ (bs′ , (nbs , nl)) = e′ , (bs′ ++ nbs)

specEB : VCode ℕ × List (VBlock ℕ) → VCode ℕ × List (VBlock ℕ)
specEB (e , bs) = specEB2 (specK bs [] e ([] , length bs)) bs

------------------------------------------------------------------------
-- 2c. Copies coalesced (PROTOTYPE): an instruction's one result `d`, read once, by a move `x := d` with
-- `x` neither read nor written between: the instruction writes `x`, the move goes (an op reads its
-- operands before it writes, so `x := op(x, …)` is the in-place form)
------------------------------------------------------------------------

mentionsI : ℕ → VIns ℕ → Bool
mentionsI n i = memN n (useI i) ∨ memN n (defI i)

-- the first instruction reading `d`, if it is a move `x := d` and the code before it leaves `x` alone: `x`
firstMv  : ℕ → VCode ℕ → Maybe ℕ
firstMvI : ℕ → VIns ℕ → VCode ℕ → Maybe ℕ
firstMv d (i ⨾ c) = firstMvI d i c
{-# CATCHALL #-}
firstMv d c       = nothing
firstMvI d (vmov x s) c = if s ≡ᵇ d then just x else (if memN d (useI (vmov x s)) then nothing else firstMv d c)
{-# CATCHALL #-}
firstMvI d i c          = if memN d (useI i) then nothing else firstMv d c

-- `x` untouched before the move from `d`
cleanTo  : ℕ → ℕ → VCode ℕ → Bool
cleanToI : ℕ → ℕ → VIns ℕ → VCode ℕ → Bool
cleanTo x d (i ⨾ c) = cleanToI x d i c
{-# CATCHALL #-}
cleanTo x d c       = false
cleanToI x d (vmov y s) c = if s ≡ᵇ d then true else (not (mentionsI x (vmov y s)) ∧ cleanTo x d c)
{-# CATCHALL #-}
cleanToI x d i c          = not (mentionsI x i) ∧ cleanTo x d c

-- the move from `d` taken out
rmMv  : ℕ → VCode ℕ → VCode ℕ
rmMvI : ℕ → VIns ℕ → VCode ℕ → VCode ℕ
rmMv d (i ⨾ c) = rmMvI d i c
{-# CATCHALL #-}
rmMv d c       = c
rmMvI d (vmov x s) c = if s ≡ᵇ d then c else vmov x s ⨾ rmMv d c
{-# CATCHALL #-}
rmMvI d i c          = i ⨾ rmMv d c

-- the first move from `d`: its target, the code after it
moveOf  : ℕ → VCode ℕ → Maybe ℕ
afterMv : ℕ → VCode ℕ → VCode ℕ
moveOf d (vmov x s ⨾ c) = if s ≡ᵇ d then just x else moveOf d c
{-# CATCHALL #-}
moveOf d (i ⨾ c)        = moveOf d c
{-# CATCHALL #-}
moveOf d c              = nothing
afterMv d (vmov x s ⨾ c) = if s ≡ᵇ d then c else afterMv d c
{-# CATCHALL #-}
afterMv d (i ⨾ c)        = afterMv d c
{-# CATCHALL #-}
afterMv d c              = c

oneDef : VIns ℕ → Maybe ℕ
oneDef (vop s as (r ∷ [])) = just r
oneDef (vld d p k)         = just d
oneDef (vnz d s)           = just d
oneDef (vz d s)            = just d
{-# CATCHALL #-}
oneDef i                   = nothing

coalK  : List ℕ → VCode ℕ → VCode ℕ
coalI  : List ℕ → VIns ℕ → VCode ℕ → VCode ℕ
coalD  : List ℕ → VIns ℕ → VCode ℕ → Maybe ℕ → VCode ℕ
coalX  : ℕ → VIns ℕ → VCode ℕ → Maybe ℕ → VCode ℕ
coalW  : List ℕ → ℕ → VIns ℕ → VCode ℕ → Maybe ℕ → VCode ℕ
coalK us (i ⨾ c) = coalI us i (coalK us c)
{-# CATCHALL #-}
coalK us c       = c
coalI us i c = coalD us i c (oneDef i)
coalD us i c (just d) = if countN d us ≡ᵇ 1 then coalX d i c (firstMv d c) else coalW us d i c (moveOf d c)
coalD us i c nothing  = i ⨾ c
coalX d i c (just x) = if cleanTo x d c then renI (λ n → if n ≡ᵇ d then x else n) i ⨾ rmMv d c else i ⨾ c
coalX d i c nothing  = i ⨾ c
-- (read before the move too: `d` is `x` up to it, where this block alone reads `d`, and not after the move)
coalW us d i c (just x) =
  if cleanTo x d c ∧ (countN d (usesK (afterMv d c)) ≡ᵇ 0) ∧ (countN d us ≡ᵇ countN d (usesK c)) ∧ not (memN d (defsK c))
  then (λ σ → renI σ i ⨾ renK σ (rmMv d c)) (λ n → if n ≡ᵇ d then x else n) else i ⨾ c
coalW us d i c nothing  = i ⨾ c

coalU : VFun ℕ → List ℕ → VFun ℕ
coalU f us = vfun (VFun.name f) (VFun.frame f) (VFun.params f) (coalK us (VFun.entry f))
                  (map (λ b → vblock (VBlock.params b) (coalK us (VBlock.body b))) (VFun.blocks f)) (VFun.retw f)

coalF : VFun ℕ → VFun ℕ
coalF f = coalU f (usesK (VFun.entry f) ++ concatMap (λ b → usesK (VBlock.body b)) (VFun.blocks f))

------------------------------------------------------------------------
-- 3. The unreached blocks dropped, the labels renumbered
------------------------------------------------------------------------

-- a kept label's new number: how many kept labels are below it
below : List ℕ → ℕ → ℕ
below []       l = 0
below (x ∷ xs) l = (if x <ᵇ l then 1 else 0) + below xs l

relK : (ℕ → ℕ) → VCode ℕ → VCode ℕ
relK ρ (i ⨾ c)             = i ⨾ relK ρ c
relK ρ (jmp l as)          = jmp (ρ l) as
relK ρ (brt t l₀ a₀ l₁ a₁) = brt t (ρ l₀) a₀ (ρ l₁) a₁
relK ρ (ret xs)            = ret xs
relK ρ leave               = leave

keepBs : (ℕ → ℕ) → List ℕ → ℕ → List (VBlock ℕ) → List (VBlock ℕ)
keepBs ρ r l []       = []
keepBs ρ r l (b ∷ bs) =
  if memN l r then vblock (VBlock.params b) (relK ρ (VBlock.body b)) ∷ keepBs ρ r (suc l) bs else keepBs ρ r (suc l) bs

dropR : VCode ℕ → List (VBlock ℕ) → List ℕ → VCode ℕ × List (VBlock ℕ)
dropR e bs r = relK (below r) e , keepBs (below r) r 0 bs

------------------------------------------------------------------------
-- The pass
------------------------------------------------------------------------

simpEB : VCode ℕ × List (VBlock ℕ) → VCode ℕ × List (VBlock ℕ)
simpEB eb = dropR (proj₁ eb) (proj₂ eb) (reach (proj₁ eb) (proj₂ eb))

litFs : VFun ℕ → List ℕ → VFun ℕ
litFs f us = vfun (VFun.name f) (VFun.frame f) (VFun.params f) (litK us (VFun.entry f))
                  (map (λ b → vblock (VBlock.params b) (litK us (VBlock.body b))) (VFun.blocks f)) (VFun.retw f)

litF : VFun ℕ → VFun ℕ
litF f = litFs f (usesK (VFun.entry f) ++ concatMap (λ b → usesK (VBlock.body b)) (VFun.blocks f))

simpH : VFun ℕ → VCode ℕ × List (VBlock ℕ) → VFun ℕ
simpH f eb = vfun (VFun.name f) (VFun.frame f) (VFun.params f) (proj₁ eb) (proj₂ eb) (VFun.retw f)

-- above every name of the function (its parameters, every block's, every use and definition)
maxL : List ℕ → ℕ
maxL = foldr _⊔_ 0

maxK : VCode ℕ → ℕ
maxK c = maxL (usesK c) ⊔ maxL (defsK c)

maxF : VFun ℕ → ℕ
maxF f = maxL (VFun.params f) ⊔ maxK (VFun.entry f)
         ⊔ foldr (λ b m → maxL (VBlock.params b) ⊔ maxK (VBlock.body b) ⊔ m) 0 (VFun.blocks f)

simpG : VFun ℕ → VFun ℕ
simpG f = simpH f (simpEB (rounds (suc (maxF f)) (suc (length (VFun.blocks f)))
            (specEB (simpEB (rounds (suc (maxF f)) (suc (length (VFun.blocks f))) (VFun.entry f , VFun.blocks f))))))

------------------------------------------------------------------------
-- ★ (prototype, M-Reuse) A FREED CELL REUSED: `vfree p k` and, later in the same code, `valloc d k` of the
-- same size become `d := p` (no free, no allocation). Only plain instructions that do not name `p` lie
-- between (loads, stores, literals, moves, pure ops); anything else, a call, another heap event, a branch,
-- keeps both. Run after Sink (`Dead.deadC`), which brings a free and an allocation together. The heap's events change (a free and an allocation become nothing): a user decision before
-- the proof (plan 0.159, reuse in place).
------------------------------------------------------------------------

plainR : VIns ℕ → Bool
plainR (vld d q k)  = true
plainR (vst q k s)  = true
plainR (vmov d s)   = true
{-# CATCHALL #-}
plainR i            = pureT i

skipR : ℕ → VIns ℕ → Bool
skipR p i = plainR i ∧ not (memN p (useI i)) ∧ not (memN p (defI i))

consR : VIns ℕ → Maybe (VCode ℕ) → Maybe (VCode ℕ)
consR i (just c) = just (i ⨾ c)
consR i nothing  = nothing

-- `d`'s reads those of `p`, whose word it holds, until either is written: the cell keeps one name through the
-- round, so a store of what its slot already holds is seen as one (`SameStore`)
readsI : (ℕ → ℕ) → VIns ℕ → VIns ℕ
readsI σ (vmov d s)         = vmov d (σ s)
readsI σ (vld d p k)        = vld d (σ p) k
readsI σ (vst p k s)        = vst (σ p) k (σ s)
readsI σ (vnz d s)          = vnz d (σ s)
readsI σ (vz d s)           = vz d (σ s)
readsI σ (vop s as rs)      = vop s (map σ as) rs
{-# CATCHALL #-}
readsI σ i                  = i

-- (an instruction `readsI` leaves alone ends it, where it names `d`: the copy is still there)
readAs : ℕ → ℕ → VCode ℕ → VCode ℕ
readAs d p (i ⨾ c) =
  if memN d (defI i) ∨ memN p (defI i) then readsI (λ n → if n ≡ᵇ d then p else n) i ⨾ c
  else readsI (λ n → if n ≡ᵇ d then p else n) i ⨾ readAs d p c
readAs d p (jmp l as)          = jmp l (map (λ n → if n ≡ᵇ d then p else n) as)
readAs d p (brt t l₀ a₀ l₁ a₁) =
  let σ = λ n → if n ≡ᵇ d then p else n in brt (σ t) l₀ (map σ a₀) l₁ (map σ a₁)
readAs d p (ret xs)            = ret (map (λ n → if n ≡ᵇ d then p else n) xs)
readAs d p leave               = leave

-- the allocation of size `k` after the free of `p`, its result `p`'s cell; `nothing` if a barrier comes first
allocR : ℕ → ℕ → VCode ℕ → Maybe (VCode ℕ)
allocR p k (valloc d k′ ⨾ c)       = if k ≡ᵇ k′ then just (vmov d p ⨾ readAs d p c) else nothing
{-# CATCHALL #-}
allocR p k (i ⨾ c)                 = if skipR p i then consR i (allocR p k c) else nothing
allocR p k (jmp l as)              = nothing
allocR p k (brt t l₀ a₀ l₁ a₁)     = nothing
allocR p k (ret xs)                = nothing
allocR p k leave                   = nothing

-- (fuel: the code's length; a rewrite keeps it, so one per instruction is enough)
lenK : VCode ℕ → ℕ
lenK (i ⨾ c) = suc (lenK c)
{-# CATCHALL #-}
lenK c       = zero

reuseN : ℕ → VCode ℕ → VCode ℕ
reuseF1 : ℕ → ℕ → ℕ → VCode ℕ → Maybe (VCode ℕ) → VCode ℕ
reuseN zero    c                 = c
reuseN (suc n) (vfree p k ⨾ c)   = reuseF1 n p k c (allocR p k c)
{-# CATCHALL #-}
reuseN (suc n) (i ⨾ c)           = i ⨾ reuseN n c
reuseN (suc n) (jmp l as)          = jmp l as
reuseN (suc n) (brt t l₀ a₀ l₁ a₁) = brt t l₀ a₀ l₁ a₁
reuseN (suc n) (ret xs)            = ret xs
reuseN (suc n) leave               = leave
reuseF1 n p k c (just c′) = reuseN n c′
reuseF1 n p k c nothing   = vfree p k ⨾ reuseN n c

reuseK : VCode ℕ → VCode ℕ
reuseK c = reuseN (suc (lenK c)) c

reuseF : VFun ℕ → VFun ℕ
reuseF f = vfun (VFun.name f) (VFun.frame f) (VFun.params f) (reuseK (VFun.entry f))
                (map (λ b → vblock (VBlock.params b) (reuseK (VBlock.body b))) (VFun.blocks f)) (VFun.retw f)

------------------------------------------------------------------------
-- (plan 0.159 bool L1 PROTOTYPE) A FLIPPED TAG READ THROUGH: `z (nz a) = z a` (a word's truth flipped is
-- its zero test), and a branch on a flipped tag is the branch on the tag with its targets swapped. The
-- flip itself stays (`Dead` drops it when nothing else reads it).
------------------------------------------------------------------------

zfuseK : VCode ℕ → VCode ℕ
zfuseK (vnz t a ⨾ (vz u t′ ⨾ c)) =
  if t ≡ᵇ t′ then vnz t a ⨾ (vz u a ⨾ zfuseK c) else vnz t a ⨾ zfuseK (vz u t′ ⨾ c)
zfuseK (vz u t ⨾ brt u′ l₀ a₀ l₁ a₁) =
  if u ≡ᵇ u′ then vz u t ⨾ brt t l₁ a₁ l₀ a₀ else vz u t ⨾ brt u′ l₀ a₀ l₁ a₁
{-# CATCHALL #-}
zfuseK (i ⨾ c)             = i ⨾ zfuseK c
zfuseK (jmp l as)          = jmp l as
zfuseK (brt t l₀ a₀ l₁ a₁) = brt t l₀ a₀ l₁ a₁
zfuseK (ret xs)            = ret xs
zfuseK leave               = leave

zfuseF : VFun ℕ → VFun ℕ
zfuseF f = vfun (VFun.name f) (VFun.frame f) (VFun.params f) (zfuseK (VFun.entry f))
                (map (λ b → vblock (VBlock.params b) (zfuseK (VBlock.body b))) (VFun.blocks f)) (VFun.retw f)

simpF : VFun ℕ → VFun ℕ
simpF f = simpG (litF f)

