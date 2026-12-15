-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Compile.PeelCall — plan 0.159 tree T4, PROTOTYPE (unproved): A CALL'S LEAF ARM
-- INLINED AT THE CALL. A function whose entry branches on a parameter, one arm a LEAF (a few pure
-- instructions and a return: a fold's, a copy's or a free's nil arm), is called through that test:
--
--   rs := call f(as) ; c      ↦   brt a Z C        (a: the argument at the tested parameter)
--     Z: the leaf, f's names renamed (parameters to `as`, the rest fresh); jmp K(xs)
--     C: rs := call f(as) ; jmp K(rs)
--     K(rs): c
--
-- (a call's meaning is its callee's code on its arguments, and the callee's first step is that test).
-- A tree's traversal recurses on a nil child as often as on a node: the leaf call (call, frame, test,
-- the leaf, return, the room check before it) becomes a test. The callee is read before any peel, so
-- the arm inlined is never itself peeled; the C block's call stays a call (TailCall may make it a jump).
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.VCode.Compile.PeelCall (fmt : TargetNum) where

open import Data.Nat using (ℕ; zero; suc; _+_; _⊔_; _≡ᵇ_)
open import Data.Bool using (Bool; true; false; _∧_; if_then_else_)
open import Data.List using (List; []; _∷_; _++_; length; map; foldr; zipWith)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (_×_; _,_)
open import Once.Spec.Name using (CanonicalName)
open import Once.CCC.Label using (e-fn)
open import Once.LinCore.VCode.Syntax fmt
open import Once.LinCore.VCode.Compile.Alloc fmt using (blockAt; useI; defI)
open import Once.LinCore.VCode.Compile.FreeFunctions fmt using (eqName)
open import Once.LinCore.VCode.Compile.Simplify fmt using (renI)

------------------------------------------------------------------------
-- names: the largest, a position, a lookup

mxL : List ℕ → ℕ
mxL = foldr _⊔_ 0

mxC : VCode ℕ → ℕ
mxC (i ⨾ c)             = mxL (useI i) ⊔ (mxL (defI i) ⊔ mxC c)
mxC (jmp l xs)          = mxL xs
mxC (brt t l₀ a₀ l₁ a₁) = t ⊔ (mxL a₀ ⊔ mxL a₁)
mxC (ret xs)            = mxL xs
mxC leave               = 0

mxF : VFun ℕ → ℕ
mxF fn = mxL (VFun.params fn) ⊔ (mxC (VFun.entry fn)
         ⊔ foldr (λ b m → mxL (VBlock.params b) ⊔ (mxC (VBlock.body b) ⊔ m)) 0 (VFun.blocks fn))

sucM : Maybe ℕ → Maybe ℕ
sucM (just k) = just (suc k)
sucM nothing  = nothing

idx : List ℕ → ℕ → Maybe ℕ
idx []       x = nothing
idx (y ∷ ys) x = if y ≡ᵇ x then just 0 else sucM (idx ys x)

nth : List ℕ → ℕ → Maybe ℕ
nth []       k       = nothing
nth (y ∷ ys) zero    = just y
nth (y ∷ ys) (suc k) = nth ys k

------------------------------------------------------------------------
-- the callee's view: its entry a test of a parameter, one arm a leaf

-- an instruction a leaf may hold (no heap, no call, no sigop)
pureL : VIns ℕ → Bool
pureL (vmov d s) = true
pureL (vlit d v) = true
pureL (vtag d t) = true
pureL (vnz d s)  = true
pureL (vz d s)   = true
{-# CATCHALL #-}
pureL i          = false

consI : VIns ℕ → Maybe (List (VIns ℕ) × List ℕ) → Maybe (List (VIns ℕ) × List ℕ)
consI i (just (is , xs)) = just (i ∷ is , xs)
consI i nothing          = nothing

-- a leaf: at most `n` pure instructions, then a return
leafB : VCode ℕ → ℕ → Maybe (List (VIns ℕ) × List ℕ)
leafB (ret xs) n       = just ([] , xs)
leafB (i ⨾ c)  (suc n) = if pureL i then consI i (leafB c n) else nothing
{-# CATCHALL #-}
leafB c        n       = nothing

record Peel : Set where
  constructor pl
  field
    ix   : ℕ               -- the tested parameter's position
    zb   : Bool            -- the leaf is the zero arm
    prm  : List ℕ          -- the callee's parameters
    bps  : List ℕ          -- the leaf block's parameters
    bas  : List ℕ          -- the test's arguments to it
    body : List (VIns ℕ)
    res  : List ℕ
    mx   : ℕ               -- the callee's largest name

mkP : ℕ → Bool → List ℕ → ℕ → List ℕ → List ℕ → Maybe (List (VIns ℕ) × List ℕ) → Maybe Peel
mkP i z ps m as bps (just (is , xs)) = just (pl i z ps bps as is xs m)
mkP i z ps m as bps nothing          = nothing

sideP : ℕ → Bool → List ℕ → ℕ → List ℕ → Maybe (VBlock ℕ) → Maybe Peel
sideP i z ps m as (just (vblock bps c)) = mkP i z ps m as bps (leafB c 4)
sideP i z ps m as nothing               = nothing

orP : Maybe Peel → Maybe Peel → Maybe Peel
orP (just p) q = just p
orP nothing  q = q

ixP : List ℕ → ℕ → List ℕ → List ℕ → Maybe (VBlock ℕ) → Maybe (VBlock ℕ) → Maybe ℕ → Maybe Peel
ixP ps m a₀ a₁ b₀ b₁ (just i) = orP (sideP i true ps m a₀ b₀) (sideP i false ps m a₁ b₁)
ixP ps m a₀ a₁ b₀ b₁ nothing  = nothing

brtP : List ℕ → List (VBlock ℕ) → ℕ → VCode ℕ → Maybe Peel
brtP ps bs m (brt t l₀ a₀ l₁ a₁) = ixP ps m a₀ a₁ (blockAt bs l₀) (blockAt bs l₁) (idx ps t)
{-# CATCHALL #-}
brtP ps bs m c                   = nothing

-- the calls of `f` in a code
selfC : CanonicalName → VCode ℕ → ℕ
selfC g (vcall h as rs ⨾ c) = if eqName (e-fn g) (e-fn h) then suc (selfC g c) else selfC g c
{-# CATCHALL #-}
selfC g (i ⨾ c)             = selfC g c
selfC g (jmp l xs)          = 0
selfC g (brt t l₀ a₀ l₁ a₁) = 0
selfC g (ret xs)            = 0
selfC g leave               = 0

selfF : CanonicalName → VFun ℕ → ℕ
selfF g fn = selfC g (VFun.entry fn) + foldr (λ b m → selfC g (VBlock.body b) + m) 0 (VFun.blocks fn)

twice : ℕ → Bool
twice (suc (suc n)) = true
{-# CATCHALL #-}
twice n             = false

-- (the callee calls itself twice or more: its activations are a tree with more leaves than inner ones,
-- so the leaf arm is the common case and its test, two instructions, beats its call; a callee calling
-- itself once, a list's recursion, reaches the leaf once per chain, and a peel would add a test a step)
peelOf : CanonicalName → Maybe (VFun ℕ) → Maybe Peel
peelOf g (just fn) = if twice (selfF g fn) then brtP (VFun.params fn) (VFun.blocks fn) (mxF fn) (VFun.entry fn) else nothing
peelOf g nothing   = nothing

findF : List (VFun ℕ) → CanonicalName → Maybe (VFun ℕ)
findF []        g = nothing
findF (fn ∷ fs) g = if eqName (VFun.name fn) (e-fn g) then just fn else findF fs g

------------------------------------------------------------------------
-- the rewrite

-- the callee's names at the call: a parameter is its argument, any other name moves past `b`
renM : ℕ → ℕ → Maybe ℕ → ℕ
renM b n (just a) = a
renM b n nothing  = b + n

argAt : List ℕ → Maybe ℕ → Maybe ℕ
argAt as (just k) = nth as k
argAt as nothing  = nothing

ren : List ℕ → List ℕ → ℕ → ℕ → ℕ
ren ps as b n = renM b n (argAt as (idx ps n))

pre : List (VIns ℕ) → VCode ℕ → VCode ℕ
pre []       c = c
pre (i ∷ is) c = i ⨾ pre is c

-- the state: the next fresh name, the function's block count, the blocks added
record St : Set where
  constructor st
  field
    nx : ℕ
    n0 : ℕ
    ex : List (VBlock ℕ)

keep : CanonicalName → List ℕ → List ℕ → St × VCode ℕ → St × VCode ℕ
keep g as rs (s , c′) = s , (vcall g as rs ⨾ c′)

siteA : CanonicalName → List ℕ → List ℕ → St → VCode ℕ → Peel → Maybe ℕ → St × VCode ℕ
siteA g as rs s c′ p nothing = s , (vcall g as rs ⨾ c′)
siteA g as rs (st nx n0 ex) c′ p (just a) =
  let k  = n0 + length ex
      σ  = ren (Peel.prm p) as nx
      mv = zipWith (λ q x → vmov (σ q) (σ x)) (Peel.bps p) (Peel.bas p)
      bK = vblock rs c′
      bC = vblock [] (vcall g as rs ⨾ jmp k rs)
      bZ = vblock [] (pre (mv ++ map (renI σ) (Peel.body p)) (jmp k (map σ (Peel.res p))))
      cd = if Peel.zb p then brt a (suc (suc k)) [] (suc k) [] else brt a (suc k) [] (suc (suc k)) []
  in st (nx + suc (Peel.mx p)) n0 (ex ++ bK ∷ bC ∷ bZ ∷ []) , cd

site : CanonicalName → List ℕ → List ℕ → St × VCode ℕ → Maybe Peel → St × VCode ℕ
site g as rs sc       nothing  = keep g as rs sc
site g as rs (s , c′) (just p) =
  if (length (Peel.prm p) ≡ᵇ length as) ∧ (length (Peel.res p) ≡ᵇ length rs)
     ∧ (length (Peel.bps p) ≡ᵇ length (Peel.bas p))
  then siteA g as rs s c′ p (nth as (Peel.ix p)) else (s , (vcall g as rs ⨾ c′))

consC : VIns ℕ → St × VCode ℕ → St × VCode ℕ
consC i (s , c′) = s , (i ⨾ c′)

pc : List (VFun ℕ) → St → VCode ℕ → St × VCode ℕ
pc fs s (vcall g as rs ⨾ c) = site g as rs (pc fs s c) (peelOf g (findF fs g))
{-# CATCHALL #-}
pc fs s (i ⨾ c)             = consC i (pc fs s c)
pc fs s (jmp l xs)          = s , jmp l xs
pc fs s (brt t l₀ a₀ l₁ a₁) = s , brt t l₀ a₀ l₁ a₁
pc fs s (ret xs)            = s , ret xs
pc fs s leave               = s , leave

consB : VBlock ℕ → St × List (VBlock ℕ) → St × List (VBlock ℕ)
consB b (s , bs) = s , (b ∷ bs)

pbs  : List (VFun ℕ) → St → List (VBlock ℕ) → St × List (VBlock ℕ)
pbsK : List (VFun ℕ) → List ℕ → St × VCode ℕ → List (VBlock ℕ) → St × List (VBlock ℕ)
pbs fs s []                 = s , []
pbs fs s (vblock ps c ∷ bs) = pbsK fs ps (pc fs s c) bs
pbsK fs ps (s , c′) bs = consB (vblock ps c′) (pbs fs s bs)

finF : VFun ℕ → VCode ℕ → St × List (VBlock ℕ) → VFun ℕ
finF fn e′ (s , bs′) = vfun (VFun.name fn) (VFun.frame fn) (VFun.params fn) e′ (bs′ ++ St.ex s) (VFun.retw fn)

entF : List (VFun ℕ) → VFun ℕ → St × VCode ℕ → VFun ℕ
entF fs fn (s , e′) = finF fn e′ (pbs fs s (VFun.blocks fn))

-- ★ the pass: `fs` the program's functions as they were before it
peelF : List (VFun ℕ) → VFun ℕ → VFun ℕ
peelF fs fn = entF fs fn (pc fs (st (suc (mxF fn)) (length (VFun.blocks fn)) []) (VFun.entry fn))
