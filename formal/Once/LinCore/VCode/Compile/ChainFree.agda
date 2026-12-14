-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Compile.ChainFree — plan 0.159, PROTOTYPE (unproved): A LOOP THAT FREES EACH CELL
-- OF A LIST AS IT WALKS IT FREES THE CHAIN ONCE, AT ITS EXIT (D633's splice, `vfreec`).
--
-- The shape (names are variables, so the loop's pointer `c` is one name in the entry, the header and the
-- body):
--
--   entry:  … brt c zero:X() else:B()          B:  … n := [c+link] … free c k … jmp H(… n …)
--   H(… c …):  brt c zero:X() else:B()
--
-- The cells the loop frees, in order, are linked already (each one's link the next one walked), so the
-- frees become `l := c` (the last cell walked), the entry keeps the first (`f := c`), and both exits to `X`
-- go through `brt f zero:X() else:W(f)`, a walk to the last cell, then `freec f l k; jmp X()`. Conditions: the body allocates nothing
-- and calls nothing (so no allocation could have reused a freed cell: the peak is unchanged), frees only
-- `c`, and the header and the body are entered only along the loop (so `f` and `l` are defined at the
-- splice). The heap's events change (k frees become one splice): with M-Reuse, the user's decision before
-- the proof.
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.VCode.Compile.ChainFree (fmt : TargetNum) where

open import Data.Nat using (ℕ; zero; suc; _≡ᵇ_; _+_)
open import Data.Bool using (Bool; true; false; not; _∧_; if_then_else_)
open import Data.List using (List; []; _∷_; _++_; length; map; concatMap)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (_×_; _,_)
open import Once.CCC.Machine.SMCore using (free-link)
open import Once.LinCore.VCode.Syntax fmt
open import Once.LinCore.VCode.Compile.Alloc fmt using (blockAt)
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

-- the final branch's zero target redirected to `g`; `pre` before it
redir : ℕ → List (VIns ℕ) → VCode ℕ → VCode ℕ
redir g pre (i ⨾ c)             = i ⨾ redir g pre c
redir g pre (brt t l₀ a₀ l₁ a₁) = preI pre (brt t g a₀ l₁ a₁)
redir g pre (jmp l as)          = jmp l as
redir g pre (ret xs)            = ret xs
redir g pre leave               = leave

-- the free of `c` dropped
unfree : ℕ → VCode ℕ → VCode ℕ
unfree c (vfree p k ⨾ r) = if p ≡ᵇ c then unfree c r else (vfree p k ⨾ unfree c r)
{-# CATCHALL #-}
unfree c (i ⨾ r)         = i ⨾ unfree c r
unfree c (jmp x as)          = jmp x as
unfree c (brt t l₀ a₀ l₁ a₁) = brt t l₀ a₀ l₁ a₁
unfree c (ret xs)            = ret xs
unfree c leave               = leave

updAt : ℕ → (VBlock ℕ → VBlock ℕ) → List (VBlock ℕ) → List (VBlock ℕ)
updAt i g []             = []
updAt zero    g (b ∷ bs) = g b ∷ bs
updAt (suc i) g (b ∷ bs) = b ∷ updAt i g bs

onBody : (VCode ℕ → VCode ℕ) → VBlock ℕ → VBlock ℕ
onBody g b = vblock (VBlock.params b) (g (VBlock.body b))

rewrite′ : VFun ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → VFun ℕ
rewrite′ fn b h c k x =
  -- (the last cell found at the exit by a walk along the links, `W`: a name for it carried round the loop
  -- would be live across the loop's SigOps, and every name there wants a kept register)
  let f = suc (Once.LinCore.VCode.Compile.Simplify.maxF fmt fn) ; p = suc f ; n = suc p ; l = suc n
      bs = VFun.blocks fn ; g = length bs ; w = suc g ; fb = suc w
      bs′ = updAt h (onBody (redir g [])) (updAt b (onBody (unfree c)) bs)
            ++ vblock [] (brt f x [] w (f ∷ []))
             ∷ vblock (p ∷ []) (vld n p free-link ⨾ brt n fb (p ∷ []) w (n ∷ []))
             ∷ vblock (l ∷ []) (vfreec f l k ⨾ jmp x []) ∷ []
  in vfun (VFun.name fn) (VFun.frame fn) (VFun.params fn) (redir g (vmov f c ∷ []) (VFun.entry fn)) bs′ (VFun.retw fn)

------------------------------------------------------------------------
-- the checks, one candidate body at a time
------------------------------------------------------------------------

-- (the entry's branch: on `c`, zero to `x` with no arguments, else to the body `b`)
entryOK : ℕ → ℕ → ℕ → Maybe Br → Bool
entryOK c x b (just (br t x′ [] b′ a₁)) = (t ≡ᵇ c) ∧ (x′ ≡ᵇ x) ∧ (b′ ≡ᵇ b)
{-# CATCHALL #-}
entryOK c x b m = false

-- (the header: its code that branch alone)
hdr : ℕ → ℕ → VFun ℕ → ℕ → ℕ → ℕ → ℕ → VCode ℕ → Maybe (VFun ℕ)
hdr b h fn c k n x (brt t x′ [] b′ a₁) =
  if (t ≡ᵇ c) ∧ (x′ ≡ᵇ x) ∧ (b′ ≡ᵇ b) ∧ entryOK c x b (brtOf (VFun.entry fn))
     ∧ (refsTo h (VFun.entry fn) (VFun.blocks fn) ≡ᵇ 1) ∧ (refsTo b (VFun.entry fn) (VFun.blocks fn) ≡ᵇ 2)
  then just (rewrite′ fn b h c k x) else nothing
{-# CATCHALL #-}
hdr b h fn c k n x hc = nothing

hdrX : ℕ → ℕ → VFun ℕ → ℕ → ℕ → ℕ → VCode ℕ → Maybe (VFun ℕ)
hdrX b h fn c k n (brt t x a₀ b′ a₁) = hdr b h fn c k n x (brt t x a₀ b′ a₁)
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
