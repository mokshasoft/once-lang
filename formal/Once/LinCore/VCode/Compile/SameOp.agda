-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Compile.SameOp — plan 0.159 C11 (unproved): A WORD COMPUTED TWICE IS COMPUTED ONCE.
--
--   r := op(a, b) ; … ; x := op(a, b)      ↦   r := op(a, b) ; … ; x := r
--
-- while none of `r`, `a`, `b` is defined again between, for an op with no effect; two literals of one value
-- are one operand. Per block. The case it is for: a fold whose step uses its answer as the node's payload too
-- (list-scan). The copy is read through where it can be (`Simplify.readAs`), so it is mostly dead.
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.VCode.Compile.SameOp (fmt : TargetNum) where

open import Data.Nat using (ℕ; _≡ᵇ_)
open import Data.Bool using (Bool; true; false; _∧_; not; if_then_else_)
open import Data.List using (List; []; _∷_; map; filterᵇ)
open import Data.Bool.ListAction using (any)
open import Data.Maybe using (Maybe; just; nothing)
import Data.Integer
import Data.String
import Once.Target.Symbol
open import Once.SigOp.Info using (effect; module SigOpInfo)
open import Once.LinCore.Core.FlatTypes using (int)
open import Once.LinCore.Core.Syntax fmt using (Sig; module Sig)
open import Once.LinCore.VCode.Syntax fmt
open import Once.LinCore.VCode.Compile.Alloc fmt using (defI; memN)
open import Once.LinCore.VCode.Compile.Sink fmt using (pureE)
open import Once.LinCore.VCode.Compile.Simplify fmt using (readAs)

-- an operand: a name, or the literal it holds
data Key : Set where
  nm lt : ℕ → Key

sameK : Key → Key → Bool
sameK (nm a) (nm b) = a ≡ᵇ b
sameK (lt a) (lt b) = a ≡ᵇ b
sameK (nm a) (lt b) = false
sameK (lt a) (nm b) = false

sameKs : List Key → List Key → Bool
sameKs []       []       = true
sameKs (a ∷ as) (b ∷ bs) = sameK a b ∧ sameKs as bs
sameKs []       (_ ∷ _)  = false
sameKs (_ ∷ _)  []       = false

-- what is known at a place: a name's literal, an op's answer
data Fact : Set where
  num : (d n : ℕ) → Fact
  ans : (r : ℕ) (op : Data.String.String) (as : List Key) → Fact

keyOf : List Fact → ℕ → Key
keyOf []               a = nm a
keyOf (num d n ∷ fs)   a = if d ≡ᵇ a then lt n else keyOf fs a
keyOf (ans r o as ∷ fs) a = keyOf fs a

find : List Fact → Data.String.String → List Key → Maybe ℕ
find []                o ks = nothing
find (num d n ∷ fs)    o ks = find fs o ks
find (ans r o′ as ∷ fs) o ks = if (o′ Data.String.== o) ∧ sameKs as ks then just r else find fs o ks

reads : List ℕ → Key → Bool
reads ds (nm a) = memN a ds
reads ds (lt n) = false

-- the facts an instruction's definitions leave
keepF : List ℕ → Fact → Bool
keepF ds (num d n)    = not (memN d ds)
keepF ds (ans r o as) = not (memN r ds) ∧ not (any (reads ds) as)

so : List Fact → VCode ℕ → VCode ℕ
so fs (vop s as (r ∷ []) ⨾ c) = step (pureE (effect (Sig.info s))) (map (keyOf fs) as)
  where
    name = Once.Target.Symbol.once-symbol-path (SigOpInfo.name (Sig.info s))

    -- (the answer is a fact unless the op writes one of its own operands)
    new : List Key → List Fact
    new ks = if any (reads (r ∷ [])) ks then filterᵇ (keepF (r ∷ [])) fs else ans r name ks ∷ filterᵇ (keepF (r ∷ [])) fs

    known : List Key → Maybe ℕ → VCode ℕ
    known ks (just q) = vmov r q ⨾ readAs r q (so (filterᵇ (keepF (r ∷ [])) fs) c)
    known ks nothing  = vop s as (r ∷ []) ⨾ so (new ks) c

    step : Bool → List Key → VCode ℕ
    step true  ks = known ks (find fs name ks)
    step false ks = vop s as (r ∷ []) ⨾ so (filterᵇ (keepF (r ∷ [])) fs) c
so fs (vlit {int} d (Data.Integer.+ n) ⨾ c) = vlit d (Data.Integer.+ n) ⨾ so (num d n ∷ filterᵇ (keepF (d ∷ [])) fs) c
{-# CATCHALL #-}
so fs (i ⨾ c)             = i ⨾ so (filterᵇ (keepF (defI i)) fs) c
so fs (jmp l xs)          = jmp l xs
so fs (brt t l₀ a₀ l₁ a₁) = brt t l₀ a₀ l₁ a₁
so fs (ret xs)            = ret xs
so fs leave               = leave

-- ★ the pass (per block)
sameOpF : VFun ℕ → VFun ℕ
sameOpF fn = vfun (VFun.name fn) (VFun.frame fn) (VFun.params fn) (so [] (VFun.entry fn))
                  (map (λ b → vblock (VBlock.params b) (so [] (VBlock.body b))) (VFun.blocks fn)) (VFun.retw fn)
