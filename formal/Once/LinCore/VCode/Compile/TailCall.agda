-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Compile.TailCall — plan 0.159 tree T2, PROTOTYPE (unproved): A FUNCTION'S CALL OF
-- ITSELF WHOSE ANSWER IS ITS OWN IS A JUMP BACK TO ITS HEAD.
--
--   rs := call f(as) ; ret rs        ↦   jmp H(as)        (in f; H: the entry, its parameters f's)
--
-- (the continuation may reach the `ret` through jumps without arguments to blocks that are only that:
-- the shape the lowering leaves, `jmp B3(); B3: ret()`). Names are variables, so `H`'s parameters are
-- the function's own names: the entry becomes `jmp H(params)`. Nothing is live after a tail call, so
-- the frame is the callee's as it would be. A fold or a free on a tree recurses on its last child last
-- (D503's `Tail`, generalised): that recursion is a loop, no frame, no room check, no call.
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.VCode.Compile.TailCall (fmt : TargetNum) where

open import Data.Nat using (ℕ; zero; suc; _≡ᵇ_)
open import Data.Bool using (Bool; true; false; _∧_; if_then_else_)
open import Data.List using (List; []; _∷_; _++_; length; map)
open import Data.Maybe using (Maybe; just; nothing)
open import Once.Spec.Name using (CanonicalName)
open import Once.CCC.Label using (EntryId; e-fn; e-thunk)
open import Once.LinCore.VCode.Syntax fmt
open import Once.LinCore.VCode.Compile.Alloc fmt using (blockAt)
open import Once.LinCore.VCode.Compile.FreeFunctions fmt using (eqName)

eqL : List ℕ → List ℕ → Bool
eqL []       []       = true
eqL (x ∷ xs) (y ∷ ys) = (x ≡ᵇ y) ∧ eqL xs ys
eqL []       (y ∷ ys) = false
eqL (x ∷ xs) []       = false

-- the code returns `rs` and nothing else (through jumps that bind a block's parameters to themselves)
retsN : ℕ → List (VBlock ℕ) → List ℕ → VCode ℕ → Bool
retsB : ℕ → List (VBlock ℕ) → List ℕ → List ℕ → Maybe (VBlock ℕ) → Bool
retsN n       bs rs (ret xs)    = eqL xs rs
retsN (suc n) bs rs (jmp l xs)  = retsB n bs rs xs (blockAt bs l)
{-# CATCHALL #-}
retsN n       bs rs c           = false
retsB n bs rs xs (just (vblock ps c)) = eqL ps xs ∧ retsN n bs rs c
retsB n bs rs xs nothing              = false

-- the calls of `f` in tail position, jumps to `h`
tailK : EntryId → ℕ → List (VBlock ℕ) → VCode ℕ → VCode ℕ
tailK f h bs (vcall g as rs ⨾ c) =
  if eqName f (e-fn g) ∧ retsN 8 bs rs c then jmp h as else vcall g as rs ⨾ tailK f h bs c
{-# CATCHALL #-}
tailK f h bs (i ⨾ c)             = i ⨾ tailK f h bs c
tailK f h bs (jmp l as)          = jmp l as
tailK f h bs (brt t l₀ a₀ l₁ a₁) = brt t l₀ a₀ l₁ a₁
tailK f h bs (ret xs)            = ret xs
tailK f h bs leave               = leave

-- whether a code has a tail call of `f`
hasT : EntryId → List (VBlock ℕ) → VCode ℕ → Bool
hasT f bs (vcall g as rs ⨾ c) = if eqName f (e-fn g) ∧ retsN 8 bs rs c then true else hasT f bs c
{-# CATCHALL #-}
hasT f bs (i ⨾ c)             = hasT f bs c
hasT f bs (jmp l as)          = false
hasT f bs (brt t l₀ a₀ l₁ a₁) = false
hasT f bs (ret xs)            = false
hasT f bs leave               = false

anyT : EntryId → List (VBlock ℕ) → VCode ℕ → List (VBlock ℕ) → Bool
anyT f bs e []        = hasT f bs e
anyT f bs e (b ∷ bs′) = if hasT f bs (VBlock.body b) then true else anyT f bs e bs′

rewriteT : VFun ℕ → VFun ℕ
rewriteT fn =
  let f = VFun.name fn ; bs = VFun.blocks fn ; h = length bs
      bs′ = map (λ b → vblock (VBlock.params b) (tailK f h bs (VBlock.body b))) bs
            ++ vblock (VFun.params fn) (tailK f h bs (VFun.entry fn)) ∷ []
  in vfun f (VFun.frame fn) (VFun.params fn) (jmp h (VFun.params fn)) bs′ (VFun.retw fn)

-- ★ the pass (a function with no tail call of itself as it was)
tailF : VFun ℕ → VFun ℕ
tailF fn = if anyT (VFun.name fn) (VFun.blocks fn) (VFun.entry fn) (VFun.blocks fn) then rewriteT fn else fn
