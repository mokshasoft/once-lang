-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Compile.ChainFree — plan 0.159, PROTOTYPE (unproved): A LOOP THAT FREES EACH CELL
-- OF A LIST AS IT WALKS IT FREES THE CHAIN ONCE, AT ITS EXIT (D633's splice, `vfreec`).
--
-- The shape (names are variables, so the loop's pointer `c` is one name before the loop, in the header and in
-- the body; the loop anywhere in the function, its one way in a block `P` or the entry):
--
--   P:  … brt c zero:X() else:B()          B:  … n := [c+link] … free c k … jmp H(… n …)
--   H(… c …):  brt c zero:X() else:B()
--
-- The cells the loop frees, in order, are linked already (each one's link the next one walked), so each
-- free becomes `l := c` (the last cell walked), `P` keeps the first (`f := c`), and the loop's exit splices:
-- `H: brt c zero:S() …`, `S: freec f l k; jmp X()`. An empty list goes from `P` to `X` as before. This is the
-- hand loop (bench/cata/hand/list-foldl.s): one move per cell, one splice. Conditions: the body allocates
-- nothing and calls nothing (so no allocation could have reused a freed cell: the peak is unchanged), frees
-- only `c`, and the header and the body are entered only along the loop (so `f` and `l` are defined at the
-- splice). The heap's events change (k frees become one splice; D803).
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.VCode.Compile.ChainFree (fmt : TargetNum) where

open import Data.Nat using (ℕ; zero; suc; _≡ᵇ_; _+_)
open import Data.Bool using (Bool; true; false; not; _∧_; _∨_; if_then_else_)
open import Data.List using (List; []; _∷_; _++_; length; map; concatMap)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (_×_; _,_)
open import Once.CCC.Machine.SMCore using (free-link)
open import Once.LinCore.VCode.Syntax fmt
open import Once.LinCore.VCode.Compile.Alloc fmt using (blockAt; memN; useI; defI)
import Once.LinCore.VCode.Compile.Simplify

-- the frees in a code
freesK : VCode ℕ → List (ℕ × ℕ)
freesK (vfree p k ⨾ c) = (p , k) ∷ freesK c
{-# CATCHALL #-}
freesK (i ⨾ c)         = freesK c
freesK (jmp l as)          = []
freesK (brt t l₀ a₀ l₁ a₁) = []
freesK (ret xs)            = []
freesK leave               = []

-- an allocation, a call or a splice in a code
badK : VCode ℕ → Bool
badK (valloc d k ⨾ c)       = true
badK (vcall g as rs ⨾ c)    = true
badK (vcallt g as rs ⨾ c)   = true
badK (vcallc x w as rs ⨾ c) = true
badK (vfreec f l k ⨾ c)     = true
{-# CATCHALL #-}
badK (i ⨾ c)                = badK c
badK (jmp l as)             = false
badK (brt t l₀ a₀ l₁ a₁)    = false
badK (ret xs)               = false
badK leave                  = false

-- the name loaded from `c`'s link
loadOf : ℕ → VCode ℕ → Maybe ℕ
loadOf c (vld d p k ⨾ r) = if (p ≡ᵇ c) ∧ (k ≡ᵇ free-link) then just d else loadOf c r
{-# CATCHALL #-}
loadOf c (i ⨾ r)         = loadOf c r
loadOf c (jmp l as)          = nothing
loadOf c (brt t l₀ a₀ l₁ a₁) = nothing
loadOf c (ret xs)            = nothing
loadOf c leave               = nothing

-- a code's final jump
jmpOf : VCode ℕ → Maybe (ℕ × List ℕ)
jmpOf (i ⨾ c)             = jmpOf c
jmpOf (jmp l as)          = just (l , as)
jmpOf (brt t l₀ a₀ l₁ a₁) = nothing
jmpOf (ret xs)            = nothing
jmpOf leave               = nothing

-- a code's final branch: its test, its zero target and arguments, its other target
data Br : Set where
  br : ℕ → ℕ → List ℕ → ℕ → List ℕ → Br

brtOf : VCode ℕ → Maybe Br
brtOf (i ⨾ c)             = brtOf c
brtOf (brt t l₀ a₀ l₁ a₁) = just (br t l₀ a₀ l₁ a₁)
brtOf (jmp l as)          = nothing
brtOf (ret xs)            = nothing
brtOf leave               = nothing

-- the argument at the position of the parameter `c`
argAt : List ℕ → List ℕ → ℕ → Maybe ℕ
argAt (p ∷ ps) (a ∷ as) c = if p ≡ᵇ c then just a else argAt ps as c
argAt []       as       c = nothing
argAt (p ∷ ps) []       c = nothing

-- references to a block
refsC : VCode ℕ → List ℕ
refsC (i ⨾ c)             = refsC c
refsC (jmp l as)          = l ∷ []
refsC (brt t l₀ a₀ l₁ a₁) = l₀ ∷ l₁ ∷ []
refsC (ret xs)            = []
refsC leave               = []

countL : ℕ → List ℕ → ℕ
countL x []       = zero
countL x (y ∷ ys) = if x ≡ᵇ y then suc (countL x ys) else countL x ys

refsTo : ℕ → VCode ℕ → List (VBlock ℕ) → ℕ
refsTo x e bs = countL x (refsC e ++ concatMap (λ b → refsC (VBlock.body b)) bs)

------------------------------------------------------------------------
-- the rewrite
------------------------------------------------------------------------

preI : List (VIns ℕ) → VCode ℕ → VCode ℕ
preI []       c = c
preI (i ∷ is) c = i ⨾ preI is c

-- the final branch's zero target redirected to `g`
redir : ℕ → VCode ℕ → VCode ℕ
redir g (i ⨾ c)             = i ⨾ redir g c
redir g (brt t l₀ a₀ l₁ a₁) = brt t g a₀ l₁ a₁
redir g (jmp l as)          = jmp l as
redir g (ret xs)            = ret xs
redir g leave               = leave

updAt : ℕ → (VBlock ℕ → VBlock ℕ) → List (VBlock ℕ) → List (VBlock ℕ)
updAt i g []             = []
updAt zero    g (b ∷ bs) = g b ∷ bs
updAt (suc i) g (b ∷ bs) = b ∷ updAt i g bs

onBody : (VCode ℕ → VCode ℕ) → VBlock ℕ → VBlock ℕ
onBody g b = vblock (VBlock.params b) (g (VBlock.body b))

-- the free of `c` the last cell kept instead: `l := c`
keepL : ℕ → ℕ → VCode ℕ → VCode ℕ
keepL l c (vfree p k ⨾ r) = if p ≡ᵇ c then vmov l c ⨾ keepL l c r else (vfree p k ⨾ keepL l c r)
{-# CATCHALL #-}
keepL l c (i ⨾ r)         = i ⨾ keepL l c r
keepL l c (jmp x as)          = jmp x as
keepL l c (brt t l₀ a₀ l₁ a₁) = brt t l₀ a₀ l₁ a₁
keepL l c (ret xs)            = ret xs
keepL l c leave               = leave

-- ★ the round's loads where they are read, as by hand: a field used by an op is loaded just before it (the op's
-- memory operand), the next cell last, so it takes the pointer's own register. A free had to come after every
-- load of its cell; with the cells kept to the end nothing in the round writes memory, and a load may be read
-- as late as its name is
sinkI : ℕ → ℕ → VIns ℕ → Bool
sinkI d p i = Once.LinCore.VCode.Compile.Simplify.specT fmt i
                 ∧ not (memN d (useI i) ∨ memN d (defI i) ∨ memN p (defI i))

sinkL : ℕ → ℕ → ℕ → VCode ℕ → VCode ℕ
sinkL d p k (i ⨾ c) = if sinkI d p i then i ⨾ sinkL d p k c else vld d p k ⨾ (i ⨾ c)
{-# CATCHALL #-}
sinkL d p k c       = vld d p k ⨾ c

-- (the rest first, so a later load does not stop an earlier one)
sinkLs : VCode ℕ → VCode ℕ
sinkLs (vld d p k ⨾ c) = sinkL d p k (sinkLs c)
{-# CATCHALL #-}
sinkLs (i ⨾ c)         = i ⨾ sinkLs c
sinkLs (jmp x as)          = jmp x as
sinkLs (brt t l₀ a₀ l₁ a₁) = brt t l₀ a₀ l₁ a₁
sinkLs (ret xs)            = ret xs
sinkLs leave               = leave

-- instructions before a code's end
atEnd : List (VIns ℕ) → VCode ℕ → VCode ℕ
atEnd is (i ⨾ c) = i ⨾ atEnd is c
{-# CATCHALL #-}
atEnd is c       = preI is c

-- where the loop is entered from: the entry, or a block
data Way : Set where
  entryW : Way
  blockW : ℕ → Way

atWay : Way → (VCode ℕ → VCode ℕ) → VFun ℕ → VFun ℕ
atWay entryW     g fn = record fn { entry = g (VFun.entry fn) }
atWay (blockW i) g fn = record fn { blocks = updAt i (onBody g) (VFun.blocks fn) }

rewrite′ : VFun ℕ → Way → ℕ → ℕ → ℕ → ℕ → ℕ → VFun ℕ
rewrite′ fn w b h c k x =
  let f = suc (Once.LinCore.VCode.Compile.Simplify.maxF fmt fn) ; l = suc f
      bs = VFun.blocks fn ; s = length bs
      bs′ = updAt h (onBody (redir s)) (updAt b (onBody (λ B → sinkLs (keepL l c B))) bs) ++ vblock [] (vfreec f l k ⨾ jmp x []) ∷ []
  in atWay w (atEnd (vmov f c ∷ [])) (record fn { blocks = bs′ })

------------------------------------------------------------------------
-- the checks, one candidate body at a time
------------------------------------------------------------------------

-- (an argument passed for `c`, where `c` is a parameter, is `c`)
passes : ℕ → Maybe ℕ → Bool
passes c (just a) = a ≡ᵇ c
passes c nothing  = true

-- (a way in: a branch on `c`, zero to `x` with no arguments, else to the body `b`, of parameters `ps`)
wayOK : ℕ → ℕ → ℕ → List ℕ → Maybe Br → Bool
wayOK c x b ps (just (br t x′ [] b′ a₁)) = (t ≡ᵇ c) ∧ (x′ ≡ᵇ x) ∧ (b′ ≡ᵇ b) ∧ passes c (argAt ps a₁ c)
{-# CATCHALL #-}
wayOK c x b ps m = false

-- (the first block but the header that is one)
wayIn : ℕ → ℕ → ℕ → ℕ → List ℕ → ℕ → List (VBlock ℕ) → Maybe Way
wayIn h c x b ps i []         = nothing
wayIn h c x b ps i (bk ∷ bks) =
  if not (i ≡ᵇ h) ∧ wayOK c x b ps (brtOf (VBlock.body bk)) then just (blockW i) else wayIn h c x b ps (suc i) bks

way : VFun ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Maybe Way
way fn h c x b ps = if wayOK c x b ps (brtOf (VFun.entry fn)) then just entryW else wayIn h c x b ps 0 (VFun.blocks fn)

rewriteW : VFun ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Maybe Way → Maybe (VFun ℕ)
rewriteW fn b h c k x (just w) = just (rewrite′ fn w b h c k x)
rewriteW fn b h c k x nothing  = nothing

psOf : Maybe (VBlock ℕ) → List ℕ
psOf (just b) = VBlock.params b
psOf nothing  = []

-- (the header: its code that branch alone; two ways into the body: the header's and the one from outside)
hdr : ℕ → ℕ → VFun ℕ → ℕ → ℕ → ℕ → List ℕ → VCode ℕ → Maybe (VFun ℕ)
hdr b h fn c k x ps (brt t x′ a₀ b′ a₁) =
  if wayOK c x b ps (just (br t x′ a₀ b′ a₁))
     ∧ (refsTo h (VFun.entry fn) (VFun.blocks fn) ≡ᵇ 1) ∧ (refsTo b (VFun.entry fn) (VFun.blocks fn) ≡ᵇ 2)
  then rewriteW fn b h c k x (way fn h c x b ps) else nothing
{-# CATCHALL #-}
hdr b h fn c k x ps hc = nothing

hdrX : ℕ → ℕ → VFun ℕ → ℕ → ℕ → ℕ → VCode ℕ → Maybe (VFun ℕ)
hdrX b h fn c k n (brt t x a₀ b′ a₁) = hdr b h fn c k x (psOf (blockAt (VFun.blocks fn) b)) (brt t x a₀ b′ a₁)
{-# CATCHALL #-}
hdrX b h fn c k n hc = nothing

argOK : ℕ → Maybe ℕ → Bool
argOK n (just a) = a ≡ᵇ n
argOK n nothing  = false

-- (the jump back: to `h`, `n` at `c`'s place)
back : ℕ → VFun ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Maybe (VBlock ℕ) → Maybe (VFun ℕ)
back b fn c k n h as (just hb) = if argOK n (argAt (VBlock.params hb) as c) then hdrX b h fn c k n (VBlock.body hb) else nothing
back b fn c k n h as nothing = nothing

cand3 : VFun ℕ → ℕ → ℕ → ℕ → ℕ → Maybe (ℕ × List ℕ) → Maybe (VFun ℕ)
cand3 fn b c k n (just (h , as)) = back b fn c k n h as (blockAt (VFun.blocks fn) h)
cand3 fn b c k n nothing         = nothing

cand2 : VFun ℕ → ℕ → VCode ℕ → ℕ → ℕ → Maybe ℕ → Maybe (VFun ℕ)
cand2 fn b B c k (just n) = cand3 fn b c k n (jmpOf B)
cand2 fn b B c k nothing  = nothing

-- (a body that frees one name, allocates and calls nothing)
cand1 : VFun ℕ → ℕ → VCode ℕ → List (ℕ × ℕ) → Maybe (VFun ℕ)
cand1 fn b B ((c , k) ∷ []) = if badK B then nothing else cand2 fn b B c k (loadOf c B)
{-# CATCHALL #-}
cand1 fn b B fs             = nothing

orM : ∀ {A : Set} → Maybe A → Maybe A → Maybe A
orM (just a) m = just a
orM nothing  m = m

firstC : VFun ℕ → ℕ → List (VBlock ℕ) → Maybe (VFun ℕ)
firstC fn i []         = nothing
firstC fn i (bk ∷ bs)  = orM (cand1 fn i (VBlock.body bk) (freesK (VBlock.body bk))) (firstC fn (suc i) bs)

pickF : VFun ℕ → Maybe (VFun ℕ) → VFun ℕ
pickF fn (just fn′) = fn′
pickF fn nothing    = fn

-- ★ the pass: a function's first such loop rewritten
chainF : VFun ℕ → VFun ℕ
chainF fn = pickF fn (firstC fn 0 (VFun.blocks fn))
