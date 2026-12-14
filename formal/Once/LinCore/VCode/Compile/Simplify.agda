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
open import Once.LinCore.VCode.Compile.Alloc fmt using (useI; defI; memN)
import Once.LinCore.VCode.Compile.Sink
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
renI σ (vcall f as rs)    = vcall f (map σ as) (map σ rs)
renI σ (vcallc c w as rs) = vcallc (σ c) w (map σ as) (map σ rs)
renI σ (vfreec f l k)     = vfreec (σ f) (σ l) k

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

-- the labels the entry reaches, by `n` rounds
reachN : ℕ → List (VBlock ℕ) → List ℕ → List ℕ
reachN zero    bs r = r
reachN (suc n) bs r = reachN n bs (addNew (concatMap (refsAt bs) r) r)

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
pureT (vop s as rs) = Once.LinCore.VCode.Compile.Sink.pureE fmt (effect (Sig.info s))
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

rounds : ℕ → ℕ → VCode ℕ × List (VBlock ℕ) → VCode ℕ × List (VBlock ℕ)
rounds M zero    eb = eb
rounds M (suc n) eb = rounds M n (roundR M (proj₁ eb) (proj₂ eb) (reach (proj₁ eb) (proj₂ eb)))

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
simpG f = simpH f (simpEB (rounds (suc (maxF f)) (suc (length (VFun.blocks f))) (VFun.entry f , VFun.blocks f)))

simpF : VFun ℕ → VFun ℕ
simpF f = simpG (litF f)

