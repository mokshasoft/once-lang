-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.CoreOpt.Silent — plan 0.159 C12 (the user, 2026-12-17), unproved: A TERM THE WORLD SEES NOTHING OF.
--
-- A silent term runs no SigOp of the world's and applies no closure it does not hold the code of: the calls it makes
-- are of the table's bodies and of folds, silent themselves. It is a value function, so a fold whose algebra is silent
-- may run it at the elements in any order (a forward loop); one whose algebra is not runs it last element first.
-- Closures it builds are values, whatever their bodies do. No loop (`liter`): it may not end.
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.CoreOpt.Silent (fmt : TargetNum) where

open import Data.Bool using (Bool; true; false; _∧_)
open import Data.Nat using (ℕ; zero; suc)
open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.CoreOpt.Normalise fmt using (pureSig; Found; found; findBody)

-- by the depth `d` of bodies under bodies
silentN : ℕ → ∀ {Γ E A B} → Defs Γ → Tm Γ E A B → Bool
silentB : ℕ → ∀ {Γ l σ} {ds : Defs Γ} {p : Γ ∋[ l ] σ} → Found ds p → Bool

silentN d ds (f ∘l g)      = silentN d ds f ∧ silentN d ds g
silentN d ds (f ⊗l g)      = silentN d ds f ∧ silentN d ds g
silentN d ds (lcase f g)   = silentN d ds f ∧ silentN d ds g
silentN d ds (bcaseE f g)  = silentN d ds f ∧ silentN d ds g
silentN d ds (lcata F w t) = silentN d ds t
silentN d ds (lend b)      = silentN d ds b
silentN d ds (blift f)     = silentN d ds f
silentN d ds (bfst f)      = silentN d ds f
silentN d ds (bsnd f)      = silentN d ds f
silentN d ds (bout f)      = silentN d ds f
silentN d ds (lapp p)      = silentB d (findBody ds p)
silentN d ds (bapp p)      = silentB d (findBody ds p)
silentN d ds (lop s)       = pureSig s
silentN d ds (liter f φ)   = false
silentN d ds lev           = false
silentN d ds levω          = false
silentN d ds bev           = false
silentN d ds lout          = false
{-# CATCHALL #-}
silentN d ds t             = true

silentB zero    q                        = false
silentB (suc d) (found {ds′ = ds′} (b1 b γ) q) = silentN d ds′ b
silentB (suc d) (found {ds′ = ds′} (bω b γ) q) = silentN d ds′ b

-- ★ (bodies under bodies to this depth; deeper, a call counts as not silent: the check stays small whatever the table)
silent : ∀ {Γ E A B} → Defs Γ → Tm Γ E A B → Bool
silent = silentN 8
