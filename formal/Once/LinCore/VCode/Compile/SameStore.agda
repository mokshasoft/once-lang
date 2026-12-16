-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Compile.SameStore — plan 0.159 M-Reuse's "unchanged store", PROTOTYPE (unproved):
-- A STORE OF THE WORD JUST LOADED FROM THE SAME SLOT IS DROPPED.
--
--   d := [p+k] ; … ; [p+k] := d      ↦   d := [p+k] ; …
--
-- while neither `d` nor `p` is defined again and nothing between writes the slot (no free, call, sigop or
-- allocation, and no store but to another slot of `p` itself: any of them may write it through another name;
-- a store itself is known too). The memory is unchanged by
-- the store. The case it is for: the cons-to-cons exchange storing the head back (list-expand's round).
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.VCode.Compile.SameStore (fmt : TargetNum) where

open import Data.Nat using (ℕ; _≡ᵇ_)
open import Data.Bool using (Bool; true; false; _∧_; _∨_; not; if_then_else_)
open import Data.List using (List; []; _∷_; map; filterᵇ)
open import Once.LinCore.VCode.Syntax fmt
open import Once.LinCore.VCode.Compile.Alloc fmt using (defI)

-- a slot's known word: `d` holds the word at `p`, offset `k`
data Fact : Set where
  fact : (d p k : ℕ) → Fact

memN : ℕ → List ℕ → Bool
memN x []       = false
memN x (y ∷ ys) = (x ≡ᵇ y) ∨ memN x ys

holds : List Fact → ℕ → ℕ → ℕ → Bool
holds []                  p k s = false
holds (fact d q j ∷ fs)   p k s = ((q ≡ᵇ p) ∧ ((j ≡ᵇ k) ∧ (d ≡ᵇ s))) ∨ holds fs p k s

-- the facts an instruction's definitions leave
keepF : List ℕ → Fact → Bool
keepF ds (fact d p k) = if memN d ds then false else (if memN p ds then false else true)

-- whether an instruction may write memory
writes : VIns ℕ → Bool
writes (vst p k s)        = true
writes (valloc d k)       = true
writes (vfree p k)        = true
writes (vfreec f l k)     = true
writes (vgive s k)        = true
writes (vbump d k)        = true
writes (vbumpt d k)       = true
writes (vop s as rs)      = true
writes (vcall g as rs)    = true
writes (vcallt g as rs)   = true
writes (vcallc c w as rs) = true
{-# CATCHALL #-}
writes i                  = false

after : VIns ℕ → List Fact → List Fact
after (vld d p k) fs = if d ≡ᵇ p then filterᵇ (keepF (d ∷ [])) fs else fact d p k ∷ filterᵇ (keepF (d ∷ [])) fs
{-# CATCHALL #-}
after i           fs = if writes i then [] else filterᵇ (keepF (defI i)) fs

-- the facts a store to `[p+k]` leaves: those at `p`'s other slots (another name may be the same cell)
besides : ℕ → ℕ → Fact → Bool
besides p k (fact d q j) = (q ≡ᵇ p) ∧ not (j ≡ᵇ k)

ss : List Fact → VCode ℕ → VCode ℕ
ss fs (vst p k s ⨾ c) = if holds fs p k s then ss fs c else vst p k s ⨾ ss (fact s p k ∷ filterᵇ (besides p k) fs) c
{-# CATCHALL #-}
ss fs (i ⨾ c)             = i ⨾ ss (after i fs) c
ss fs (jmp l xs)          = jmp l xs
ss fs (brt t l₀ a₀ l₁ a₁) = brt t l₀ a₀ l₁ a₁
ss fs (ret xs)            = ret xs
ss fs leave               = leave

-- ★ the pass (per block, facts from its entry)
sameF : VFun ℕ → VFun ℕ
sameF fn = vfun (VFun.name fn) (VFun.frame fn) (VFun.params fn) (ss [] (VFun.entry fn))
                (map (λ b → vblock (VBlock.params b) (ss [] (VBlock.body b))) (VFun.blocks fn)) (VFun.retw fn)
