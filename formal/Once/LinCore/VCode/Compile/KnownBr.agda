-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Compile.KnownBr — plan 0.159 T3/M-Tag, PROTOTYPE (unproved): A TEST WHOSE ANSWER
-- THE PATH ALREADY KNOWS IS A JUMP.
--
-- A block whose every entering edge is the same arm of `brt t` starts knowing whether `t` is zero
-- (unless `t` is one of its parameters, rebound on entry); the fact holds until an instruction defines
-- `t`, and a `brt t` while it holds goes the known way (names are variables: nothing else changes `t`).
-- The case it is for: a call peeled (`PeelCall`) where the caller had tested the argument already.
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.VCode.Compile.KnownBr (fmt : TargetNum) where

open import Data.Nat using (ℕ; zero; suc; _≡ᵇ_)
open import Data.Bool using (Bool; true; false; _∧_; _∨_; not; if_then_else_)
open import Data.List using (List; []; _∷_; _++_; length; map; foldr)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (_×_; _,_)
open import Once.LinCore.VCode.Syntax fmt
open import Once.LinCore.VCode.Compile.Alloc fmt using (defI)

memN : ℕ → List ℕ → Bool
memN x []       = false
memN x (y ∷ ys) = (x ≡ᵇ y) ∨ memN x ys

-- an edge into block `l`: the fact it carries (the name, whether zero), if any
data Edge : Set where
  ed : ℕ → Maybe (ℕ × Bool) → Edge

edgesC : VCode ℕ → List Edge
edgesC (i ⨾ c)             = edgesC c
edgesC (jmp l xs)          = ed l nothing ∷ []
edgesC (brt t l₀ a₀ l₁ a₁) = if l₀ ≡ᵇ l₁ then ed l₀ nothing ∷ ed l₁ nothing ∷ []
                             else ed l₀ (just (t , true)) ∷ ed l₁ (just (t , false)) ∷ []
edgesC (ret xs)            = []
edgesC leave               = []

-- the fact block `l` starts with: the one its edges agree on
data Seen : Set where
  none : Seen
  one  : Maybe (ℕ × Bool) → Seen
  many : Seen

eqF : Maybe (ℕ × Bool) → Maybe (ℕ × Bool) → Bool
eqF (just (t , z)) (just (u , y)) = (t ≡ᵇ u) ∧ ((z ∧ y) ∨ (not z ∧ not y))
eqF (just f)       nothing        = false
eqF nothing        g              = false

-- edges that agree keep their fact (a join both of whose arms tested the same name the same way)
seeS : Seen → Maybe (ℕ × Bool) → Seen
seeS none    f = one f
seeS (one g) f = if eqF g f then one g else many
seeS many    f = many

seeE : ℕ → Seen → Edge → Seen
seeE l s (ed k f) = if k ≡ᵇ l then seeS s f else s

factOf : Seen → Maybe (ℕ × Bool)
factOf none    = nothing
factOf (one f) = f
factOf many    = nothing

-- a fact that survives the block's parameters
entryF : List ℕ → Maybe (ℕ × Bool) → Maybe (ℕ × Bool)
entryF ps (just (t , z)) = if memN t ps then nothing else just (t , z)
entryF ps nothing        = nothing

killF : VIns ℕ → Maybe (ℕ × Bool) → Maybe (ℕ × Bool)
killF i (just (t , z)) = if memN t (defI i) then nothing else just (t , z)
killF i nothing        = nothing

decide : Maybe (ℕ × Bool) → ℕ → ℕ → List ℕ → ℕ → List ℕ → VCode ℕ
decide (just (u , z)) t l₀ a₀ l₁ a₁ = if u ≡ᵇ t then (if z then jmp l₀ a₀ else jmp l₁ a₁) else brt t l₀ a₀ l₁ a₁
decide nothing        t l₀ a₀ l₁ a₁ = brt t l₀ a₀ l₁ a₁

kc : Maybe (ℕ × Bool) → VCode ℕ → VCode ℕ
kc f (i ⨾ c)             = i ⨾ kc (killF i f) c
kc f (jmp l xs)          = jmp l xs
kc f (brt t l₀ a₀ l₁ a₁) = decide f t l₀ a₀ l₁ a₁
kc f (ret xs)            = ret xs
kc f leave               = leave

kbs : List Edge → ℕ → List (VBlock ℕ) → List (VBlock ℕ)
kbs es l []                 = []
kbs es l (vblock ps c ∷ bs) =
  vblock ps (kc (entryF ps (factOf (foldr (λ e s → seeE l s e) none es))) c) ∷ kbs es (suc l) bs

-- ★ the pass
knownF : VFun ℕ → VFun ℕ
knownF fn =
  let es = edgesC (VFun.entry fn) ++ foldr (λ b xs → edgesC (VBlock.body b) ++ xs) [] (VFun.blocks fn)
  in vfun (VFun.name fn) (VFun.frame fn) (VFun.params fn) (VFun.entry fn) (kbs es 0 (VFun.blocks fn)) (VFun.retw fn)
